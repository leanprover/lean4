// Lean compiler output
// Module: Lean.Fmt.Formatters.Lean.Parser.Do
// Imports: import Lean.Fmt.Formatters.Lean.Parser.Term.Basic import Lean.Fmt.Formatters.Lean.Parser.Term public import Lean.Fmt.FmtM.Basic meta import Lean.Parser.Do import Lean.Fmt.FmtM.CommonFormatters import Init.Data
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtFullLetRecDecl(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtTermInstruction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_withPosition(lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_softSpacedAtomic(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
uint8_t l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(lean_object*);
lean_object* l_Lean_Fmt_Layouts_matchDeclaration(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Fmt_Layouts_letDecl(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_keywordSeparated(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSepFill(lean_object*, lean_object*, lean_object*, uint8_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_localSignature(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_nl;
lean_object* l_Lean_Fmt_TaggedDoc_stickyCombine(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepAfter(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_combine(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_aligned(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_unflattenable(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_flattened(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_oneOf(lean_object*);
lean_object* l_Lean_Fmt_Layouts_typeAscription(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_hardNested(lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_getLineInfos(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object*, lean_object*, uint8_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Fmt_fmtPatSignature(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtSeq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
extern lean_object* l_Lean_Fmt_TaggedDoc_hardNl;
lean_object* l_Lean_Fmt_Layouts_bracketed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtNamedArgumentTerm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_conditionalFmtAttribute;
lean_object* l_Lean_Fmt_Layouts_lines(lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_atomic(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtNestedAction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtNestedAction___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtNestedAction___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtNestedAction___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtNestedAction___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtNestedAction___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtNestedAction___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "nestedAction"};
static const lean_object* l_Lean_Fmt_fmtNestedAction___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtNestedAction___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtNestedAction___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtNestedAction___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtNestedAction___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__3_value),LEAN_SCALAR_PTR_LITERAL(115, 27, 24, 243, 204, 49, 153, 202)}};
static const lean_object* l_Lean_Fmt_fmtNestedAction___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNestedAction(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNestedAction___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "fmtNestedAction"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(8, 114, 29, 114, 151, 177, 3, 233)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doExpr"};
static const lean_object* l_Lean_Fmt_fmtDoExpr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoExpr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoExpr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoExpr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoExpr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoExpr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoExpr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoExpr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 168, 60, 255, 153, 218, 88, 77)}};
static const lean_object* l_Lean_Fmt_fmtDoExpr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoExpr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoExpr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtDoExpr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 247, 177, 9, 140, 183, 166, 228)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___boxed(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doSeqItem"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(10, 94, 50, 120, 46, 251, 13, 13)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoSeqItems___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l_Lean_Fmt_fmtDoSeqItems___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoSeqItems___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtDoSeqItems___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doNested"};
static const lean_object* l_Lean_Fmt_fmtDoSeqItems___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoSeqItems___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqItems___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqItems___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoSeqItems___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqItems___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoSeqItems___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqItems___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoSeqItems___closed__2_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoSeqItems___closed__1_value),LEAN_SCALAR_PTR_LITERAL(220, 154, 41, 109, 103, 76, 110, 63)}};
static const lean_object* l_Lean_Fmt_fmtDoSeqItems___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDoSeqItems___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqItems___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoSeqItems___closed__2_value)}};
static const lean_object* l_Lean_Fmt_fmtDoSeqItems___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDoSeqItems___closed__3_value;
static const lean_array_object l_Lean_Fmt_fmtDoSeqItems___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtDoSeqItems___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtDoSeqItems___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqItems(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqItems___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoSeqIndent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doSeqIndent"};
static const lean_object* l_Lean_Fmt_fmtDoSeqIndent___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoSeqIndent___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqIndent___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqIndent___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoSeqIndent___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqIndent___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoSeqIndent___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqIndent___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoSeqIndent___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoSeqIndent___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 115, 138, 230, 225, 195, 43, 46)}};
static const lean_object* l_Lean_Fmt_fmtDoSeqIndent___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoSeqIndent___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqIndent(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqIndent___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtDoSeqIndent"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(237, 155, 30, 171, 182, 191, 95, 232)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoSeqBracketed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "doSeqBracketed"};
static const lean_object* l_Lean_Fmt_fmtDoSeqBracketed___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoSeqBracketed___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqBracketed___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqBracketed___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoSeqBracketed___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqBracketed___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoSeqBracketed___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoSeqBracketed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoSeqBracketed___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoSeqBracketed___closed__0_value),LEAN_SCALAR_PTR_LITERAL(138, 57, 219, 150, 35, 125, 74, 168)}};
static const lean_object* l_Lean_Fmt_fmtDoSeqBracketed___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoSeqBracketed___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqBracketed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqBracketed___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtDoSeqBracketed"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(106, 197, 154, 89, 189, 66, 92, 22)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "do"};
static const lean_object* l_Lean_Fmt_fmtDo___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDo___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDo___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDo___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDo___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDo___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDo___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDo___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 206, 135, 90, 45, 65, 187, 80)}};
static const lean_object* l_Lean_Fmt_fmtDo___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDo___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDo(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDo___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "fmtDo"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 135, 192, 104, 200, 204, 175, 31)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTermReturn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "termReturn"};
static const lean_object* l_Lean_Fmt_fmtTermReturn___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermReturn___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermReturn___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermReturn___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermReturn___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermReturn___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermReturn___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermReturn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermReturn___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTermReturn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 245, 184, 22, 191, 152, 219, 48)}};
static const lean_object* l_Lean_Fmt_fmtTermReturn___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermReturn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermReturn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermReturn___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtTermReturn"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 42, 62, 184, 228, 127, 84, 52)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoBreak(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoBreak___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtAtomic___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doBreak"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(100, 48, 134, 252, 224, 171, 60, 39)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtDoBreak"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(87, 203, 229, 202, 84, 175, 95, 113)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__4 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoContinue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoContinue___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doContinue"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 212, 187, 103, 216, 35, 231, 189)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtDoContinue"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(20, 145, 109, 119, 249, 150, 12, 235)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoReturn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doReturn"};
static const lean_object* l_Lean_Fmt_fmtDoReturn___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoReturn___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoReturn___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReturn___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReturn___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReturn___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReturn___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReturn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReturn___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoReturn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(210, 201, 30, 244, 146, 7, 54, 39)}};
static const lean_object* l_Lean_Fmt_fmtDoReturn___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoReturn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReturn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReturn___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtDoReturn"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 224, 220, 55, 213, 148, 126, 236)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoDbgTrace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doDbgTrace"};
static const lean_object* l_Lean_Fmt_fmtDoDbgTrace___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoDbgTrace___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoDbgTrace___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoDbgTrace___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoDbgTrace___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoDbgTrace___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoDbgTrace___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoDbgTrace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoDbgTrace___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoDbgTrace___closed__0_value),LEAN_SCALAR_PTR_LITERAL(34, 125, 157, 23, 122, 81, 121, 195)}};
static const lean_object* l_Lean_Fmt_fmtDoDbgTrace___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoDbgTrace___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoDbgTrace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoDbgTrace___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtDoDbgTrace"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(189, 172, 87, 28, 181, 55, 43, 8)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoAssert___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doAssert"};
static const lean_object* l_Lean_Fmt_fmtDoAssert___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoAssert___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoAssert___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoAssert___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoAssert___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoAssert___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoAssert___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoAssert___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoAssert___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoAssert___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 15, 212, 125, 46, 208, 251, 33)}};
static const lean_object* l_Lean_Fmt_fmtDoAssert___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoAssert___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoAssert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoAssert___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtDoAssert"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(44, 208, 144, 119, 90, 99, 213, 61)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoDebugAssert___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "doDebugAssert"};
static const lean_object* l_Lean_Fmt_fmtDoDebugAssert___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoDebugAssert___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoDebugAssert___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoDebugAssert___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoDebugAssert___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoDebugAssert___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoDebugAssert___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoDebugAssert___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoDebugAssert___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoDebugAssert___closed__0_value),LEAN_SCALAR_PTR_LITERAL(219, 254, 62, 12, 192, 208, 196, 20)}};
static const lean_object* l_Lean_Fmt_fmtDoDebugAssert___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoDebugAssert___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoDebugAssert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoDebugAssert___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtDoDebugAssert"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 155, 46, 165, 195, 216, 60, 143)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoRepeat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doRepeat"};
static const lean_object* l_Lean_Fmt_fmtDoRepeat___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoRepeat___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoRepeat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoRepeat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoRepeat___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoRepeat___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoRepeat___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoRepeat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoRepeat___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoRepeat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 14, 140, 183, 155, 194, 124, 178)}};
static const lean_object* l_Lean_Fmt_fmtDoRepeat___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoRepeat___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoRepeat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoRepeat___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtDoRepeat"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 84, 58, 168, 6, 243, 89, 71)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "doLet"};
static const lean_object* l_Lean_Fmt_fmtDoLet___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoLet___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__0_value),LEAN_SCALAR_PTR_LITERAL(60, 171, 222, 145, 87, 124, 9, 205)}};
static const lean_object* l_Lean_Fmt_fmtDoLet___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoLet___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDoLet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letConfig"};
static const lean_object* l_Lean_Fmt_fmtDoLet___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDoLet___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__2_value),LEAN_SCALAR_PTR_LITERAL(5, 186, 227, 151, 19, 40, 136, 241)}};
static const lean_object* l_Lean_Fmt_fmtDoLet___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDoLet___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtDoLet___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letDecl"};
static const lean_object* l_Lean_Fmt_fmtDoLet___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtDoLet___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLet___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoLet___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 47, 121, 206, 37, 68, 134, 111)}};
static const lean_object* l_Lean_Fmt_fmtDoLet___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtDoLet___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLet(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLet___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtDoLet"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(98, 89, 87, 148, 85, 103, 106, 81)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoHave___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doHave"};
static const lean_object* l_Lean_Fmt_fmtDoHave___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoHave___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoHave___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoHave___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoHave___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoHave___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoHave___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoHave___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoHave___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoHave___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 74, 100, 51, 242, 214, 142, 115)}};
static const lean_object* l_Lean_Fmt_fmtDoHave___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoHave___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoHave(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoHave___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtDoHave"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 216, 67, 65, 49, 118, 155, 110)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___boxed(lean_object*);
static const lean_array_object l_Lean_Fmt_fmtDoLetElseLike___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtDoLetElseLike___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoLetElseLike___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetElseLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetElseLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtWithDoIdDecl_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtWithDoIdDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtWithDoIdDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doIdDecl"};
static const lean_object* l_Lean_Fmt_fmtWithDoIdDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtWithDoIdDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithDoIdDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithDoIdDecl___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithDoIdDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 95, 84, 160, 28, 70, 78, 179)}};
static const lean_object* l_Lean_Fmt_fmtWithDoIdDecl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__1_value;
static const lean_array_object l_Lean_Fmt_fmtWithDoIdDecl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtWithDoIdDecl___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtWithDoIdDecl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtWithDoIdDecl___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtWithDoIdDecl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtWithDoIdDecl___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtWithDoIdDecl___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l_Lean_Fmt_fmtWithDoIdDecl___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtWithDoIdDecl___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithDoIdDecl___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithDoIdDecl___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithDoIdDecl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__6_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__5_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l_Lean_Fmt_fmtWithDoIdDecl___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtWithDoIdDecl___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithDoIdDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithDoIdDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtWithDoPatDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doPatDecl"};
static const lean_object* l_Lean_Fmt_fmtWithDoPatDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtWithDoPatDecl___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtWithDoPatDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithDoPatDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithDoPatDecl___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithDoPatDecl___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithDoPatDecl___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtWithDoPatDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtWithDoPatDecl___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtWithDoPatDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 158, 71, 138, 110, 159, 158, 208)}};
static const lean_object* l_Lean_Fmt_fmtWithDoPatDecl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtWithDoPatDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithDoPatDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithDoPatDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoLetArrow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doLetArrow"};
static const lean_object* l_Lean_Fmt_fmtDoLetArrow___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoLetArrow___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLetArrow___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetArrow___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetArrow___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetArrow___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetArrow___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetArrow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetArrow___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoLetArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 105, 77, 168, 26, 188, 17, 34)}};
static const lean_object* l_Lean_Fmt_fmtDoLetArrow___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoLetArrow___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetArrow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetArrow___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtDoLetArrow"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(178, 21, 250, 27, 26, 62, 191, 218)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoLetElse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doLetElse"};
static const lean_object* l_Lean_Fmt_fmtDoLetElse___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoLetElse___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLetElse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetElse___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetElse___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetElse___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetElse___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetElse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetElse___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoLetElse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(175, 153, 29, 134, 242, 228, 141, 99)}};
static const lean_object* l_Lean_Fmt_fmtDoLetElse___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoLetElse___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetElse(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetElse___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtDoLetElse"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(230, 131, 181, 14, 168, 155, 213, 22)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoLetExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doLetExpr"};
static const lean_object* l_Lean_Fmt_fmtDoLetExpr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLetExpr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetExpr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetExpr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(68, 239, 85, 151, 235, 111, 29, 229)}};
static const lean_object* l_Lean_Fmt_fmtDoLetExpr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDoLetExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "matchExprPat"};
static const lean_object* l_Lean_Fmt_fmtDoLetExpr___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLetExpr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetExpr___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetExpr___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(34, 152, 68, 102, 242, 224, 57, 35)}};
static const lean_object* l_Lean_Fmt_fmtDoLetExpr___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDoLetExpr___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetExpr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtDoLetExpr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 123, 228, 42, 202, 45, 171, 171)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoLetMetaExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "doLetMetaExpr"};
static const lean_object* l_Lean_Fmt_fmtDoLetMetaExpr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoLetMetaExpr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLetMetaExpr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetMetaExpr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetMetaExpr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetMetaExpr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetMetaExpr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetMetaExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetMetaExpr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoLetMetaExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(231, 210, 172, 145, 91, 221, 30, 22)}};
static const lean_object* l_Lean_Fmt_fmtDoLetMetaExpr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoLetMetaExpr___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetMetaExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetMetaExpr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtDoLetMetaExpr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 81, 52, 63, 236, 77, 44, 49)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoLetRec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doLetRec"};
static const lean_object* l_Lean_Fmt_fmtDoLetRec___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLetRec___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetRec___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetRec___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetRec___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 47, 84, 182, 64, 225, 123, 219)}};
static const lean_object* l_Lean_Fmt_fmtDoLetRec___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDoLetRec___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l_Lean_Fmt_fmtDoLetRec___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLetRec___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__2_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l_Lean_Fmt_fmtDoLetRec___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtDoLetRec___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "letRecDecls"};
static const lean_object* l_Lean_Fmt_fmtDoLetRec___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoLetRec___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetRec___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetRec___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoLetRec___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 117, 148, 85, 88, 242, 214, 126)}};
static const lean_object* l_Lean_Fmt_fmtDoLetRec___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtDoLetRec___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetRec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetRec___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtDoLetRec"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 116, 23, 129, 16, 52, 118, 129)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "letIdDeclNoBinders"};
static const lean_object* l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 0, 127, 82, 201, 96, 42, 5)}};
static const lean_object* l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "letId"};
static const lean_object* l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__2_value),LEAN_SCALAR_PTR_LITERAL(67, 92, 92, 51, 38, 250, 60, 190)}};
static const lean_object* l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLetIdDeclNoBinders(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLetIdDeclNoBinders___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "fmtLetIdDeclNoBinders"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 97, 187, 226, 116, 81, 236, 96)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoReassign___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doReassign"};
static const lean_object* l_Lean_Fmt_fmtDoReassign___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoReassign___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReassign___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReassign___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReassign___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__0_value),LEAN_SCALAR_PTR_LITERAL(31, 163, 103, 78, 29, 183, 93, 39)}};
static const lean_object* l_Lean_Fmt_fmtDoReassign___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDoReassign___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "letPatDecl"};
static const lean_object* l_Lean_Fmt_fmtDoReassign___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoReassign___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReassign___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReassign___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReassign___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__2_value),LEAN_SCALAR_PTR_LITERAL(9, 25, 156, 50, 29, 105, 147, 239)}};
static const lean_object* l_Lean_Fmt_fmtDoReassign___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDoReassign___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReassign(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReassign___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtDoReassign"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 28, 78, 187, 108, 72, 124, 69)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoReassignArrow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "doReassignArrow"};
static const lean_object* l_Lean_Fmt_fmtDoReassignArrow___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoReassignArrow___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoReassignArrow___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReassignArrow___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReassignArrow___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReassignArrow___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReassignArrow___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoReassignArrow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoReassignArrow___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoReassignArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 63, 28, 32, 90, 193, 231, 114)}};
static const lean_object* l_Lean_Fmt_fmtDoReassignArrow___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoReassignArrow___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReassignArrow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReassignArrow___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtDoReassignArrow"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 21, 113, 248, 200, 198, 158, 225)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoIfProp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doIfProp"};
static const lean_object* l_Lean_Fmt_fmtDoIfProp___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoIfProp___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoIfProp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfProp___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfProp___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfProp___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfProp___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfProp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfProp___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoIfProp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(55, 147, 210, 58, 86, 191, 41, 151)}};
static const lean_object* l_Lean_Fmt_fmtDoIfProp___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoIfProp___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfProp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfProp___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtDoIfProp"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(35, 82, 107, 79, 2, 201, 163, 249)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfLetLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfLetLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoIfLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doIfLet"};
static const lean_object* l_Lean_Fmt_fmtDoIfLet___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 227, 73, 225, 0, 143, 195, 11)}};
static const lean_object* l_Lean_Fmt_fmtDoIfLet___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDoIfLet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doIfLetPure"};
static const lean_object* l_Lean_Fmt_fmtDoIfLet___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__2_value),LEAN_SCALAR_PTR_LITERAL(30, 29, 142, 71, 96, 53, 139, 191)}};
static const lean_object* l_Lean_Fmt_fmtDoIfLet___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtDoIfLet___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doIfLetBind"};
static const lean_object* l_Lean_Fmt_fmtDoIfLet___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIfLet___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__4_value),LEAN_SCALAR_PTR_LITERAL(251, 203, 116, 140, 48, 138, 26, 199)}};
static const lean_object* l_Lean_Fmt_fmtDoIfLet___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtDoIfLet___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfLet(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfLet___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtDoIfLet"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(158, 194, 245, 134, 216, 125, 173, 110)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtDoIf_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtDoIf_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoIf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "doIf"};
static const lean_object* l_Lean_Fmt_fmtDoIf___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoIf___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoIf___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIf___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIf___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIf___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIf___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoIf___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoIf___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoIf___closed__0_value),LEAN_SCALAR_PTR_LITERAL(133, 56, 102, 181, 14, 156, 21, 0)}};
static const lean_object* l_Lean_Fmt_fmtDoIf___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoIf___closed__1_value;
static const lean_array_object l_Lean_Fmt_fmtDoIf___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtDoIf___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDoIf___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIf(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIf___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "fmtDoIf"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 0, 59, 176, 76, 204, 177, 201)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtUnlessLike___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtUnlessLike___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtUnlessLike___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtUnlessLike___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtUnlessLike___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtUnlessLike___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnlessLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnlessLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoUnless___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doUnless"};
static const lean_object* l_Lean_Fmt_fmtDoUnless___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoUnless___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoUnless___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoUnless___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoUnless___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoUnless___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoUnless___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoUnless___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoUnless___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoUnless___closed__0_value),LEAN_SCALAR_PTR_LITERAL(231, 120, 137, 73, 40, 67, 249, 239)}};
static const lean_object* l_Lean_Fmt_fmtDoUnless___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoUnless___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoUnless(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoUnless___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtDoUnless"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(239, 55, 154, 81, 33, 77, 160, 247)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTermUnless___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "termUnless"};
static const lean_object* l_Lean_Fmt_fmtTermUnless___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermUnless___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermUnless___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermUnless___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermUnless___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermUnless___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermUnless___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermUnless___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermUnless___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTermUnless___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 93, 2, 77, 146, 4, 53, 233)}};
static const lean_object* l_Lean_Fmt_fmtTermUnless___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermUnless___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermUnless(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermUnless___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtTermUnless"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(134, 95, 37, 146, 231, 133, 153, 249)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoForDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doForDecl"};
static const lean_object* l_Lean_Fmt_fmtDoForDecl___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoForDecl___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoForDecl___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoForDecl___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoForDecl___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoForDecl___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoForDecl___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoForDecl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoForDecl___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoForDecl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(149, 147, 251, 147, 43, 72, 7, 132)}};
static const lean_object* l_Lean_Fmt_fmtDoForDecl___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoForDecl___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoForDecl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoForDecl___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtDoForDecl"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 51, 62, 92, 208, 62, 172, 202)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "doFor"};
static const lean_object* l_Lean_Fmt_fmtDoFor___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoFor___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoFor___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoFor___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoFor___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoFor___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoFor___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoFor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoFor___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoFor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 12, 178, 2, 144, 97, 71, 235)}};
static const lean_object* l_Lean_Fmt_fmtDoFor___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoFor___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDoFor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtDoFor___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDoFor___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoFor(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoFor___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtDoFor"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(151, 118, 183, 19, 73, 225, 153, 251)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTermFor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "termFor"};
static const lean_object* l_Lean_Fmt_fmtTermFor___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermFor___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermFor___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermFor___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermFor___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermFor___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermFor___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermFor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermFor___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTermFor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 224, 91, 133, 33, 161, 189, 246)}};
static const lean_object* l_Lean_Fmt_fmtTermFor___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermFor___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermFor(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermFor___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtTermFor"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(22, 69, 173, 237, 228, 156, 122, 143)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDependentParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "dependentParam"};
static const lean_object* l_Lean_Fmt_fmtDependentParam___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDependentParam___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDependentParam___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDependentParam___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDependentParam___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDependentParam___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDependentParam___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDependentParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDependentParam___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDependentParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 215, 202, 78, 135, 250, 138, 86)}};
static const lean_object* l_Lean_Fmt_fmtDependentParam___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDependentParam___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDependentParam(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDependentParam___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtDependentParam"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(128, 209, 143, 31, 108, 246, 101, 187)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoMatch___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doMatch"};
static const lean_object* l_Lean_Fmt_fmtDoMatch___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 50, 175, 23, 122, 111, 148, 60)}};
static const lean_object* l_Lean_Fmt_fmtDoMatch___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtDoMatch___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtDoMatch___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchAlts"};
static const lean_object* l_Lean_Fmt_fmtDoMatch___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__3_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__4_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__4_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__4_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__3_value),LEAN_SCALAR_PTR_LITERAL(193, 186, 26, 109, 82, 172, 197, 183)}};
static const lean_object* l_Lean_Fmt_fmtDoMatch___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtDoMatch___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "motive"};
static const lean_object* l_Lean_Fmt_fmtDoMatch___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__6_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__5_value),LEAN_SCALAR_PTR_LITERAL(81, 58, 182, 248, 224, 44, 170, 90)}};
static const lean_object* l_Lean_Fmt_fmtDoMatch___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtDoMatch___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "generalizingParam"};
static const lean_object* l_Lean_Fmt_fmtDoMatch___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__8_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__8_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatch___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__8_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__7_value),LEAN_SCALAR_PTR_LITERAL(147, 206, 52, 232, 193, 222, 34, 109)}};
static const lean_object* l_Lean_Fmt_fmtDoMatch___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtDoMatch___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoMatch(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoMatch___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtDoMatch"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 80, 24, 219, 247, 181, 16, 190)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoMatchExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doMatchExpr"};
static const lean_object* l_Lean_Fmt_fmtDoMatchExpr___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoMatchExpr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatchExpr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatchExpr___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatchExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 0, 49, 218, 206, 236, 229, 165)}};
static const lean_object* l_Lean_Fmt_fmtDoMatchExpr___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtDoMatchExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "matchExprAlts"};
static const lean_object* l_Lean_Fmt_fmtDoMatchExpr___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoMatchExpr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatchExpr___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatchExpr___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoMatchExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(88, 158, 245, 158, 91, 207, 89, 187)}};
static const lean_object* l_Lean_Fmt_fmtDoMatchExpr___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtDoMatchExpr___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoMatchExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoMatchExpr___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtDoMatchExpr"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(131, 47, 233, 236, 245, 206, 113, 39)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_doCatch_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_doCatch_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_doCatchMatch_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_doCatchMatch_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_hasNewline(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_hasNewline___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_nested, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0(uint8_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doCatch"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 196, 191, 146, 79, 230, 20, 8)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "doCatchMatch"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__3_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 106, 10, 98, 177, 11, 181, 30)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTryCatchFinally___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doFinally"};
static const lean_object* l_Lean_Fmt_fmtTryCatchFinally___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTryCatchFinally___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTryCatchFinally___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryCatchFinally___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryCatchFinally___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryCatchFinally___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryCatchFinally___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtTryCatchFinally___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTryCatchFinally___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTryCatchFinally___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 201, 209, 4, 148, 58, 33, 223)}};
static const lean_object* l_Lean_Fmt_fmtTryCatchFinally___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTryCatchFinally___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryCatchFinally(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryCatchFinally___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoTry_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoTry_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoTry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "doTry"};
static const lean_object* l_Lean_Fmt_fmtDoTry___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoTry___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoTry___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoTry___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoTry___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoTry___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoTry___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoTry___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoTry___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoTry___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 105, 89, 167, 131, 32, 5, 203)}};
static const lean_object* l_Lean_Fmt_fmtDoTry___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoTry___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoTry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoTry___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtDoTry"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(102, 228, 102, 169, 80, 155, 196, 122)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTermTry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "termTry"};
static const lean_object* l_Lean_Fmt_fmtTermTry___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermTry___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermTry___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermTry___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermTry___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermTry___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermTry___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermTry___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermTry___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtTermTry___closed__0_value),LEAN_SCALAR_PTR_LITERAL(126, 80, 182, 167, 150, 154, 214, 88)}};
static const lean_object* l_Lean_Fmt_fmtTermTry___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermTry___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermTry(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermTry___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtTermTry"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 161, 50, 131, 121, 77, 133, 164)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoForward___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doForward"};
static const lean_object* l_Lean_Fmt_fmtDoForward___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoForward___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoForward___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoForward___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoForward___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoForward___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoForward___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoForward___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoForward___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoForward___closed__0_value),LEAN_SCALAR_PTR_LITERAL(207, 164, 175, 48, 233, 61, 15, 76)}};
static const lean_object* l_Lean_Fmt_fmtDoForward___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoForward___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoForward(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoForward___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "fmtDoForward"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 197, 157, 228, 109, 143, 123, 83)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoWhile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doWhile"};
static const lean_object* l_Lean_Fmt_fmtDoWhile___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoWhile___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoWhile___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoWhile___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoWhile___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoWhile___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoWhile___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoWhile___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoWhile___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoWhile___closed__0_value),LEAN_SCALAR_PTR_LITERAL(45, 22, 162, 157, 218, 80, 50, 216)}};
static const lean_object* l_Lean_Fmt_fmtDoWhile___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoWhile___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoWhile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoWhile___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "fmtDoWhile"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 96, 182, 164, 160, 43, 77, 41)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtDoRepeatUntil___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "doRepeatUntil"};
static const lean_object* l_Lean_Fmt_fmtDoRepeatUntil___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtDoRepeatUntil___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtDoRepeatUntil___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoRepeatUntil___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoRepeatUntil___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoRepeatUntil___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoRepeatUntil___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtDoRepeatUntil___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtDoRepeatUntil___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtDoRepeatUntil___closed__0_value),LEAN_SCALAR_PTR_LITERAL(46, 11, 184, 16, 157, 182, 78, 231)}};
static const lean_object* l_Lean_Fmt_fmtDoRepeatUntil___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtDoRepeatUntil___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoRepeatUntil(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoRepeatUntil___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtDoRepeatUntil"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 178, 195, 30, 12, 36, 3, 251)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoNested(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoNested___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtDoNested"};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtNestedAction___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(145, 156, 111, 115, 40, 41, 166, 194)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNestedAction(lean_object* v_x_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_13_ = ((lean_object*)(l_Lean_Fmt_fmtNestedAction___closed__4));
lean_inc(v_x_10_);
v___x_14_ = l_Lean_Syntax_isOfKind(v_x_10_, v___x_13_);
if (v___x_14_ == 0)
{
lean_object* v___x_15_; lean_object* v___x_16_; 
lean_dec(v_x_10_);
v___x_15_ = l_Lean_Fmt_Error_partialFormatter;
v___x_16_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
lean_ctor_set(v___x_16_, 1, v_a_12_);
return v___x_16_;
}
else
{
lean_object* v___x_17_; lean_object* v_leftArrowTk_18_; lean_object* v___x_19_; 
v___x_17_ = lean_unsigned_to_nat(0u);
v_leftArrowTk_18_ = l_Lean_Syntax_getArg(v_x_10_, v___x_17_);
v___x_19_ = l_Lean_Fmt_fmt(v_leftArrowTk_18_, v_a_11_, v_a_12_);
if (lean_ptr_tag(v___x_19_) == 0)
{
lean_object* v_a_20_; lean_object* v_a_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v_a_20_ = lean_ctor_get(v___x_19_, 0);
lean_inc(v_a_20_);
v_a_21_ = lean_ctor_get(v___x_19_, 1);
lean_inc(v_a_21_);
lean_dec_ref_known(v___x_19_, 2);
v___x_22_ = lean_unsigned_to_nat(1u);
v___x_23_ = l_Lean_Syntax_getArg(v_x_10_, v___x_22_);
lean_dec(v_x_10_);
v___x_24_ = l_Lean_Fmt_fmt(v___x_23_, v_a_11_, v_a_21_);
if (lean_ptr_tag(v___x_24_) == 0)
{
lean_object* v_a_25_; lean_object* v_a_26_; lean_object* v___x_28_; uint8_t v_isShared_29_; uint8_t v_isSharedCheck_35_; 
v_a_25_ = lean_ctor_get(v___x_24_, 0);
v_a_26_ = lean_ctor_get(v___x_24_, 1);
v_isSharedCheck_35_ = !lean_is_exclusive(v___x_24_);
if (v_isSharedCheck_35_ == 0)
{
v___x_28_ = v___x_24_;
v_isShared_29_ = v_isSharedCheck_35_;
goto v_resetjp_27_;
}
else
{
lean_inc(v_a_26_);
lean_inc(v_a_25_);
lean_dec(v___x_24_);
v___x_28_ = lean_box(0);
v_isShared_29_ = v_isSharedCheck_35_;
goto v_resetjp_27_;
}
v_resetjp_27_:
{
uint8_t v___x_30_; lean_object* v___x_31_; lean_object* v___x_33_; 
v___x_30_ = 2;
v___x_31_ = l_Lean_Fmt_Layouts_prefixOperator(v_a_20_, v_a_25_, v___x_30_);
if (v_isShared_29_ == 0)
{
lean_ctor_set(v___x_28_, 0, v___x_31_);
v___x_33_ = v___x_28_;
goto v_reusejp_32_;
}
else
{
lean_object* v_reuseFailAlloc_34_; 
v_reuseFailAlloc_34_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_34_, 0, v___x_31_);
lean_ctor_set(v_reuseFailAlloc_34_, 1, v_a_26_);
v___x_33_ = v_reuseFailAlloc_34_;
goto v_reusejp_32_;
}
v_reusejp_32_:
{
return v___x_33_;
}
}
}
else
{
lean_dec(v_a_20_);
return v___x_24_;
}
}
else
{
lean_dec(v_x_10_);
return v___x_19_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtNestedAction___boxed(lean_object* v_x_36_, lean_object* v_a_37_, lean_object* v_a_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_Lean_Fmt_fmtNestedAction(v_x_36_, v_a_37_, v_a_38_);
lean_dec_ref(v_a_37_);
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1(){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_47_ = l_Lean_Fmt_fmtAttribute;
v___x_48_ = ((lean_object*)(l_Lean_Fmt_fmtNestedAction___closed__4));
v___x_49_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___closed__2));
v___x_50_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtNestedAction___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_47_, v___x_48_, v___x_49_, v___x_50_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___boxed(lean_object* v_a_53_){
_start:
{
lean_object* v_res_54_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1();
v_res_54_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_54_, 0, _res.v0);
}
return v_res_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoExpr(lean_object* v_x_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v___x_64_; uint8_t v___x_65_; 
v___x_64_ = ((lean_object*)(l_Lean_Fmt_fmtDoExpr___closed__1));
lean_inc(v_x_61_);
v___x_65_ = l_Lean_Syntax_isOfKind(v_x_61_, v___x_64_);
if (v___x_65_ == 0)
{
lean_object* v___x_66_; lean_object* v___x_67_; 
lean_dec(v_x_61_);
v___x_66_ = l_Lean_Fmt_Error_partialFormatter;
v___x_67_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set(v___x_67_, 1, v_a_63_);
return v___x_67_;
}
else
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_68_ = lean_unsigned_to_nat(0u);
v___x_69_ = l_Lean_Syntax_getArg(v_x_61_, v___x_68_);
lean_dec(v_x_61_);
v___x_70_ = l_Lean_Fmt_fmt(v___x_69_, v_a_62_, v_a_63_);
return v___x_70_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoExpr___boxed(lean_object* v_x_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l_Lean_Fmt_fmtDoExpr(v_x_71_, v_a_72_, v_a_73_);
lean_dec_ref(v_a_72_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1(){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_81_ = l_Lean_Fmt_fmtAttribute;
v___x_82_ = ((lean_object*)(l_Lean_Fmt_fmtDoExpr___closed__1));
v___x_83_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___closed__1));
v___x_84_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoExpr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_81_, v___x_82_, v___x_83_, v___x_84_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___boxed(lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1();
v_res_88_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_88_, 0, _res.v0);
}
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0(lean_object* v___x_92_, lean_object* v___x_93_, lean_object* v_x_94_, lean_object* v_semicolonTk_x3f_95_, lean_object* v___y_96_, lean_object* v___y_97_){
_start:
{
lean_object* v___y_99_; 
if (!lean_is_scalar(v_semicolonTk_x3f_95_))
{
lean_object* v_val_109_; 
v_val_109_ = lean_ctor_get(v_semicolonTk_x3f_95_, 0);
lean_inc(v_val_109_);
lean_dec_ref_known(v_semicolonTk_x3f_95_, 1);
v___y_99_ = v_val_109_;
goto v___jp_98_;
}
else
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_105_ = lean_mk_empty_array_with_capacity(v___x_93_);
v___x_106_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0___closed__1));
v___x_107_ = lean_box(2);
v___x_108_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_108_, 0, v___x_107_);
lean_ctor_set(v___x_108_, 1, v___x_106_);
lean_ctor_set(v___x_108_, 2, v___x_105_);
v___y_99_ = v___x_108_;
goto v___jp_98_;
}
v___jp_98_:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_100_ = lean_unsigned_to_nat(2u);
v___x_101_ = lean_mk_empty_array_with_capacity(v___x_100_);
v___x_102_ = lean_array_push(v___x_101_, v___x_92_);
v___x_103_ = lean_array_push(v___x_102_, v___y_99_);
v___x_104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_104_, 0, v___x_103_);
lean_ctor_set(v___x_104_, 1, v___y_97_);
return v___x_104_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0___boxed(lean_object* v___x_110_, lean_object* v___x_111_, lean_object* v_x_112_, lean_object* v_semicolonTk_x3f_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0(v___x_110_, v___x_111_, v_x_112_, v_semicolonTk_x3f_113_, v___y_114_, v___y_115_);
lean_dec_ref(v___y_114_);
lean_dec(v___x_111_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0(lean_object* v_as_123_, size_t v_i_124_, size_t v_stop_125_, lean_object* v_b_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v___y_130_; uint8_t v___x_137_; 
v___x_137_ = lean_usize_dec_eq(v_i_124_, v_stop_125_);
if (v___x_137_ == 0)
{
lean_object* v___x_138_; lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_138_ = lean_array_uget_borrowed(v_as_123_, v_i_124_);
v___x_139_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___closed__1));
lean_inc(v___x_138_);
v___x_140_ = l_Lean_Syntax_isOfKind(v___x_138_, v___x_139_);
if (v___x_140_ == 0)
{
lean_object* v___x_141_; lean_object* v___x_142_; 
lean_dec_ref(v_b_126_);
v___x_141_ = l_Lean_Fmt_Error_partialFormatter;
v___x_142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
lean_ctor_set(v___x_142_, 1, v___y_128_);
return v___x_142_;
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_143_ = lean_unsigned_to_nat(0u);
v___x_144_ = l_Lean_Syntax_getArg(v___x_138_, v___x_143_);
v___x_145_ = lean_unsigned_to_nat(1u);
v___x_146_ = l_Lean_Syntax_getArg(v___x_138_, v___x_145_);
v___x_147_ = l_Lean_Syntax_isNone(v___x_146_);
if (v___x_147_ == 0)
{
uint8_t v___x_148_; 
lean_inc(v___x_146_);
v___x_148_ = l_Lean_Syntax_matchesNull(v___x_146_, v___x_145_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; 
lean_dec(v___x_146_);
lean_dec(v___x_144_);
lean_dec_ref(v_b_126_);
v___x_149_ = l_Lean_Fmt_Error_partialFormatter;
v___x_150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
lean_ctor_set(v___x_150_, 1, v___y_128_);
return v___x_150_;
}
else
{
lean_object* v_semicolonTk_x3f_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v_semicolonTk_x3f_151_ = l_Lean_Syntax_getArg(v___x_146_, v___x_143_);
lean_dec(v___x_146_);
v___x_152_ = lean_box(0);
v___x_153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_153_, 0, v_semicolonTk_x3f_151_);
v___x_154_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0(v___x_144_, v___x_143_, v___x_152_, v___x_153_, v___y_127_, v___y_128_);
v___y_130_ = v___x_154_;
goto v___jp_129_;
}
}
else
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
lean_dec(v___x_146_);
v___x_155_ = lean_box(0);
v___x_156_ = lean_box(0);
v___x_157_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___lam__0(v___x_144_, v___x_143_, v___x_155_, v___x_156_, v___y_127_, v___y_128_);
v___y_130_ = v___x_157_;
goto v___jp_129_;
}
}
}
else
{
lean_object* v___x_158_; 
v___x_158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_158_, 0, v_b_126_);
lean_ctor_set(v___x_158_, 1, v___y_128_);
return v___x_158_;
}
v___jp_129_:
{
if (lean_ptr_tag(v___y_130_) == 0)
{
lean_object* v_a_131_; lean_object* v_a_132_; lean_object* v___x_133_; size_t v___x_134_; size_t v___x_135_; 
v_a_131_ = lean_ctor_get(v___y_130_, 0);
lean_inc(v_a_131_);
v_a_132_ = lean_ctor_get(v___y_130_, 1);
lean_inc(v_a_132_);
lean_dec_ref_known(v___y_130_, 2);
v___x_133_ = l_Array_append___redArg(v_b_126_, v_a_131_);
lean_dec(v_a_131_);
v___x_134_ = ((size_t)1ULL);
v___x_135_ = lean_usize_add(v_i_124_, v___x_134_);
v_i_124_ = v___x_135_;
v_b_126_ = v___x_133_;
v___y_128_ = v_a_132_;
goto _start;
}
else
{
lean_dec_ref(v_b_126_);
return v___y_130_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0___boxed(lean_object* v_as_159_, lean_object* v_i_160_, lean_object* v_stop_161_, lean_object* v_b_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
size_t v_i_boxed_165_; size_t v_stop_boxed_166_; lean_object* v_res_167_; 
v_i_boxed_165_ = lean_unbox_usize(v_i_160_);
lean_dec(v_i_160_);
v_stop_boxed_166_ = lean_unbox_usize(v_stop_161_);
lean_dec(v_stop_161_);
v_res_167_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0(v_as_159_, v_i_boxed_165_, v_stop_boxed_166_, v_b_162_, v___y_163_, v___y_164_);
lean_dec_ref(v___y_163_);
lean_dec_ref(v_as_159_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqItems(lean_object* v_items_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v_a_183_; lean_object* v_a_184_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; uint8_t v___x_191_; 
v___x_188_ = lean_unsigned_to_nat(0u);
v___x_189_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqItems___closed__4));
v___x_190_ = lean_array_get_size(v_items_179_);
v___x_191_ = lean_nat_dec_lt(v___x_188_, v___x_190_);
if (v___x_191_ == 0)
{
v_a_183_ = v___x_189_;
v_a_184_ = v_a_181_;
goto v___jp_182_;
}
else
{
size_t v___x_192_; size_t v___x_193_; lean_object* v___x_194_; 
v___x_192_ = ((size_t)0ULL);
v___x_193_ = lean_usize_of_nat(v___x_190_);
v___x_194_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtDoSeqItems_spec__0(v_items_179_, v___x_192_, v___x_193_, v___x_189_, v_a_180_, v_a_181_);
if (lean_ptr_tag(v___x_194_) == 0)
{
lean_object* v_a_195_; lean_object* v_a_196_; 
v_a_195_ = lean_ctor_get(v___x_194_, 0);
lean_inc(v_a_195_);
v_a_196_ = lean_ctor_get(v___x_194_, 1);
lean_inc(v_a_196_);
lean_dec_ref_known(v___x_194_, 2);
v_a_183_ = v_a_195_;
v_a_184_ = v_a_196_;
goto v___jp_182_;
}
else
{
lean_object* v_a_197_; lean_object* v_a_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_205_; 
v_a_197_ = lean_ctor_get(v___x_194_, 0);
v_a_198_ = lean_ctor_get(v___x_194_, 1);
v_isSharedCheck_205_ = !lean_is_exclusive(v___x_194_);
if (v_isSharedCheck_205_ == 0)
{
v___x_200_ = v___x_194_;
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_a_198_);
lean_inc(v_a_197_);
lean_dec(v___x_194_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_203_; 
if (v_isShared_201_ == 0)
{
v___x_203_ = v___x_200_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v_a_197_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v_a_198_);
v___x_203_ = v_reuseFailAlloc_204_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
return v___x_203_;
}
}
}
}
v___jp_182_:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_185_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqItems___closed__0));
v___x_186_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqItems___closed__3));
v___x_187_ = l_Lean_Fmt_fmtSeq___redArg(v___x_185_, v_a_183_, v___x_186_, v_a_180_, v_a_184_);
lean_dec_ref(v_a_183_);
return v___x_187_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqItems___boxed(lean_object* v_items_206_, lean_object* v_a_207_, lean_object* v_a_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l_Lean_Fmt_fmtDoSeqItems(v_items_206_, v_a_207_, v_a_208_);
lean_dec_ref(v_a_207_);
lean_dec_ref(v_items_206_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqIndent(lean_object* v_x_216_, lean_object* v_a_217_, lean_object* v_a_218_){
_start:
{
lean_object* v___x_219_; uint8_t v___x_220_; 
v___x_219_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqIndent___closed__1));
lean_inc(v_x_216_);
v___x_220_ = l_Lean_Syntax_isOfKind(v_x_216_, v___x_219_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; 
lean_dec(v_x_216_);
v___x_221_ = l_Lean_Fmt_Error_partialFormatter;
v___x_222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_222_, 0, v___x_221_);
lean_ctor_set(v___x_222_, 1, v_a_218_);
return v___x_222_;
}
else
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v_items_225_; lean_object* v___x_226_; 
v___x_223_ = lean_unsigned_to_nat(0u);
v___x_224_ = l_Lean_Syntax_getArg(v_x_216_, v___x_223_);
lean_dec(v_x_216_);
v_items_225_ = l_Lean_Syntax_getArgs(v___x_224_);
lean_dec(v___x_224_);
v___x_226_ = l_Lean_Fmt_fmtDoSeqItems(v_items_225_, v_a_217_, v_a_218_);
lean_dec_ref(v_items_225_);
return v___x_226_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqIndent___boxed(lean_object* v_x_227_, lean_object* v_a_228_, lean_object* v_a_229_){
_start:
{
lean_object* v_res_230_; 
v_res_230_ = l_Lean_Fmt_fmtDoSeqIndent(v_x_227_, v_a_228_, v_a_229_);
lean_dec_ref(v_a_228_);
return v_res_230_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1(){
_start:
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_237_ = l_Lean_Fmt_fmtAttribute;
v___x_238_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqIndent___closed__1));
v___x_239_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___closed__1));
v___x_240_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoSeqIndent___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_237_, v___x_238_, v___x_239_, v___x_240_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___boxed(lean_object* v_a_243_){
_start:
{
lean_object* v_res_244_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1();
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqBracketed(lean_object* v_x_251_, lean_object* v_a_252_, lean_object* v_a_253_){
_start:
{
lean_object* v___x_254_; uint8_t v___x_255_; 
v___x_254_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqBracketed___closed__1));
lean_inc(v_x_251_);
v___x_255_ = l_Lean_Syntax_isOfKind(v_x_251_, v___x_254_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; lean_object* v___x_257_; 
lean_dec(v_x_251_);
v___x_256_ = l_Lean_Fmt_Error_partialFormatter;
v___x_257_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_257_, 0, v___x_256_);
lean_ctor_set(v___x_257_, 1, v_a_253_);
return v___x_257_;
}
else
{
lean_object* v___x_258_; lean_object* v_lbTk_259_; lean_object* v___x_260_; 
v___x_258_ = lean_unsigned_to_nat(0u);
v_lbTk_259_ = l_Lean_Syntax_getArg(v_x_251_, v___x_258_);
v___x_260_ = l_Lean_Fmt_fmt(v_lbTk_259_, v_a_252_, v_a_253_);
if (lean_ptr_tag(v___x_260_) == 0)
{
lean_object* v_a_261_; lean_object* v_a_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v_items_265_; lean_object* v___x_266_; 
v_a_261_ = lean_ctor_get(v___x_260_, 0);
lean_inc(v_a_261_);
v_a_262_ = lean_ctor_get(v___x_260_, 1);
lean_inc(v_a_262_);
lean_dec_ref_known(v___x_260_, 2);
v___x_263_ = lean_unsigned_to_nat(1u);
v___x_264_ = l_Lean_Syntax_getArg(v_x_251_, v___x_263_);
v_items_265_ = l_Lean_Syntax_getArgs(v___x_264_);
lean_dec(v___x_264_);
v___x_266_ = l_Lean_Fmt_fmtDoSeqItems(v_items_265_, v_a_252_, v_a_262_);
lean_dec_ref(v_items_265_);
if (lean_ptr_tag(v___x_266_) == 0)
{
lean_object* v_a_267_; lean_object* v_a_268_; lean_object* v___x_269_; lean_object* v_rbTk_270_; lean_object* v___x_271_; 
v_a_267_ = lean_ctor_get(v___x_266_, 0);
lean_inc(v_a_267_);
v_a_268_ = lean_ctor_get(v___x_266_, 1);
lean_inc(v_a_268_);
lean_dec_ref_known(v___x_266_, 2);
v___x_269_ = lean_unsigned_to_nat(2u);
v_rbTk_270_ = l_Lean_Syntax_getArg(v_x_251_, v___x_269_);
lean_dec(v_x_251_);
v___x_271_ = l_Lean_Fmt_fmt(v_rbTk_270_, v_a_252_, v_a_268_);
if (lean_ptr_tag(v___x_271_) == 0)
{
lean_object* v_a_272_; lean_object* v_a_273_; lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_284_; 
v_a_272_ = lean_ctor_get(v___x_271_, 0);
v_a_273_ = lean_ctor_get(v___x_271_, 1);
v_isSharedCheck_284_ = !lean_is_exclusive(v___x_271_);
if (v_isSharedCheck_284_ == 0)
{
v___x_275_ = v___x_271_;
v_isShared_276_ = v_isSharedCheck_284_;
goto v_resetjp_274_;
}
else
{
lean_inc(v_a_273_);
lean_inc(v_a_272_);
lean_dec(v___x_271_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_284_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_277_; uint8_t v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_282_; 
v___x_277_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_278_ = 1;
v___x_279_ = lean_alloc_ctor(1, 1, 2);
lean_ctor_set(v___x_279_, 0, v___x_277_);
lean_ctor_set_uint8(v___x_279_, sizeof(void*)*1, v___x_255_);
lean_ctor_set_uint8(v___x_279_, sizeof(void*)*1 + 1, v___x_278_);
v___x_280_ = l_Lean_Fmt_Layouts_bracketed(v_a_261_, v_a_267_, v_a_272_, v___x_279_);
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 0, v___x_280_);
v___x_282_ = v___x_275_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v_a_273_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
else
{
lean_dec(v_a_267_);
lean_dec(v_a_261_);
return v___x_271_;
}
}
else
{
lean_dec(v_a_261_);
lean_dec(v_x_251_);
return v___x_266_;
}
}
else
{
lean_dec(v_x_251_);
return v___x_260_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoSeqBracketed___boxed(lean_object* v_x_285_, lean_object* v_a_286_, lean_object* v_a_287_){
_start:
{
lean_object* v_res_288_; 
v_res_288_ = l_Lean_Fmt_fmtDoSeqBracketed(v_x_285_, v_a_286_, v_a_287_);
lean_dec_ref(v_a_286_);
return v_res_288_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1(){
_start:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_295_ = l_Lean_Fmt_fmtAttribute;
v___x_296_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqBracketed___closed__1));
v___x_297_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___closed__1));
v___x_298_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoSeqBracketed___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_295_, v___x_296_, v___x_297_, v___x_298_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___boxed(lean_object* v_a_301_){
_start:
{
lean_object* v_res_302_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1();
v_res_302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_302_, 0, _res.v0);
}
return v_res_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDo(lean_object* v_x_309_, lean_object* v_a_310_, lean_object* v_a_311_){
_start:
{
lean_object* v___x_312_; uint8_t v___x_313_; 
v___x_312_ = ((lean_object*)(l_Lean_Fmt_fmtDo___closed__1));
lean_inc(v_x_309_);
v___x_313_ = l_Lean_Syntax_isOfKind(v_x_309_, v___x_312_);
if (v___x_313_ == 0)
{
lean_object* v___x_314_; lean_object* v___x_315_; 
lean_dec(v_x_309_);
v___x_314_ = l_Lean_Fmt_Error_partialFormatter;
v___x_315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_314_);
lean_ctor_set(v___x_315_, 1, v_a_311_);
return v___x_315_;
}
else
{
lean_object* v___x_316_; lean_object* v_doTk_317_; lean_object* v___x_318_; 
v___x_316_ = lean_unsigned_to_nat(0u);
v_doTk_317_ = l_Lean_Syntax_getArg(v_x_309_, v___x_316_);
v___x_318_ = l_Lean_Fmt_fmt(v_doTk_317_, v_a_310_, v_a_311_);
if (lean_ptr_tag(v___x_318_) == 0)
{
lean_object* v_a_319_; lean_object* v_a_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v_a_319_ = lean_ctor_get(v___x_318_, 0);
lean_inc(v_a_319_);
v_a_320_ = lean_ctor_get(v___x_318_, 1);
lean_inc(v_a_320_);
lean_dec_ref_known(v___x_318_, 2);
v___x_321_ = lean_unsigned_to_nat(1u);
v___x_322_ = l_Lean_Syntax_getArg(v_x_309_, v___x_321_);
lean_dec(v_x_309_);
v___x_323_ = l_Lean_Fmt_fmt(v___x_322_, v_a_310_, v_a_320_);
if (lean_ptr_tag(v___x_323_) == 0)
{
lean_object* v_a_324_; lean_object* v_a_325_; lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_334_; 
v_a_324_ = lean_ctor_get(v___x_323_, 0);
v_a_325_ = lean_ctor_get(v___x_323_, 1);
v_isSharedCheck_334_ = !lean_is_exclusive(v___x_323_);
if (v_isSharedCheck_334_ == 0)
{
v___x_327_ = v___x_323_;
v_isShared_328_ = v_isSharedCheck_334_;
goto v_resetjp_326_;
}
else
{
lean_inc(v_a_325_);
lean_inc(v_a_324_);
lean_dec(v___x_323_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_334_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
uint8_t v___x_329_; lean_object* v___x_330_; lean_object* v___x_332_; 
v___x_329_ = 0;
v___x_330_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_319_, v_a_324_, v___x_329_);
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 0, v___x_330_);
v___x_332_ = v___x_327_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v___x_330_);
lean_ctor_set(v_reuseFailAlloc_333_, 1, v_a_325_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
return v___x_332_;
}
}
}
else
{
lean_dec(v_a_319_);
return v___x_323_;
}
}
else
{
lean_dec(v_x_309_);
return v___x_318_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDo___boxed(lean_object* v_x_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
lean_object* v_res_338_; 
v_res_338_ = l_Lean_Fmt_fmtDo(v_x_335_, v_a_336_, v_a_337_);
lean_dec_ref(v_a_336_);
return v_res_338_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1(){
_start:
{
lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
v___x_345_ = l_Lean_Fmt_fmtAttribute;
v___x_346_ = ((lean_object*)(l_Lean_Fmt_fmtDo___closed__1));
v___x_347_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___closed__1));
v___x_348_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDo___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_345_, v___x_346_, v___x_347_, v___x_348_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___boxed(lean_object* v_a_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1();
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermReturn(lean_object* v_x_359_, lean_object* v_a_360_, lean_object* v_a_361_){
_start:
{
lean_object* v___x_362_; uint8_t v___x_363_; lean_object* v___y_365_; lean_object* v___y_366_; lean_object* v___y_367_; lean_object* v___y_368_; 
v___x_362_ = ((lean_object*)(l_Lean_Fmt_fmtTermReturn___closed__1));
lean_inc(v_x_359_);
v___x_363_ = l_Lean_Syntax_isOfKind(v_x_359_, v___x_362_);
if (v___x_363_ == 0)
{
lean_object* v___x_387_; lean_object* v___x_388_; 
lean_dec(v_x_359_);
v___x_387_ = l_Lean_Fmt_Error_partialFormatter;
v___x_388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
lean_ctor_set(v___x_388_, 1, v_a_361_);
return v___x_388_;
}
else
{
lean_object* v___x_389_; lean_object* v_returnTk_390_; lean_object* v_t_x3f_392_; lean_object* v___y_393_; lean_object* v___y_394_; lean_object* v___x_409_; lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_389_ = lean_unsigned_to_nat(0u);
v_returnTk_390_ = l_Lean_Syntax_getArg(v_x_359_, v___x_389_);
v___x_409_ = lean_unsigned_to_nat(1u);
v___x_410_ = l_Lean_Syntax_getArg(v_x_359_, v___x_409_);
lean_dec(v_x_359_);
v___x_411_ = l_Lean_Syntax_isNone(v___x_410_);
if (v___x_411_ == 0)
{
uint8_t v___x_412_; 
lean_inc(v___x_410_);
v___x_412_ = l_Lean_Syntax_matchesNull(v___x_410_, v___x_409_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; lean_object* v___x_414_; 
lean_dec(v___x_410_);
lean_dec(v_returnTk_390_);
v___x_413_ = l_Lean_Fmt_Error_partialFormatter;
v___x_414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
lean_ctor_set(v___x_414_, 1, v_a_361_);
return v___x_414_;
}
else
{
lean_object* v_t_x3f_415_; lean_object* v___x_416_; 
v_t_x3f_415_ = l_Lean_Syntax_getArg(v___x_410_, v___x_389_);
lean_dec(v___x_410_);
v___x_416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_416_, 0, v_t_x3f_415_);
v_t_x3f_392_ = v___x_416_;
v___y_393_ = v_a_360_;
v___y_394_ = v_a_361_;
goto v___jp_391_;
}
}
else
{
lean_object* v___x_417_; 
lean_dec(v___x_410_);
v___x_417_ = lean_box(0);
v_t_x3f_392_ = v___x_417_;
v___y_393_ = v_a_360_;
v___y_394_ = v_a_361_;
goto v___jp_391_;
}
v___jp_391_:
{
lean_object* v___x_395_; 
v___x_395_ = l_Lean_Fmt_fmt(v_returnTk_390_, v___y_393_, v___y_394_);
if (lean_ptr_tag(v___x_395_) == 0)
{
if (!lean_is_scalar(v_t_x3f_392_))
{
lean_object* v_a_399_; lean_object* v_a_400_; lean_object* v_val_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_408_; 
v_a_399_ = lean_ctor_get(v___x_395_, 0);
lean_inc(v_a_399_);
v_a_400_ = lean_ctor_get(v___x_395_, 1);
lean_inc(v_a_400_);
lean_dec_ref_known(v___x_395_, 2);
v_val_401_ = lean_ctor_get(v_t_x3f_392_, 0);
v_isSharedCheck_408_ = !lean_is_exclusive(v_t_x3f_392_);
if (v_isSharedCheck_408_ == 0)
{
v___x_403_ = v_t_x3f_392_;
v_isShared_404_ = v_isSharedCheck_408_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_val_401_);
lean_dec(v_t_x3f_392_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_408_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v___x_406_; 
if (v_isShared_404_ == 0)
{
v___x_406_ = v___x_403_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_val_401_);
v___x_406_ = v_reuseFailAlloc_407_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
v___y_365_ = v_a_400_;
v___y_366_ = v___y_393_;
v___y_367_ = v_a_399_;
v___y_368_ = v___x_406_;
goto v___jp_364_;
}
}
}
else
{
lean_object* v_a_396_; lean_object* v_a_397_; lean_object* v___x_398_; 
v_a_396_ = lean_ctor_get(v___x_395_, 0);
lean_inc(v_a_396_);
v_a_397_ = lean_ctor_get(v___x_395_, 1);
lean_inc(v_a_397_);
lean_dec_ref_known(v___x_395_, 2);
v___x_398_ = lean_box(0);
v___y_365_ = v_a_397_;
v___y_366_ = v___y_393_;
v___y_367_ = v_a_396_;
v___y_368_ = v___x_398_;
goto v___jp_364_;
}
}
else
{
lean_dec(v_t_x3f_392_);
return v___x_395_;
}
}
}
v___jp_364_:
{
lean_object* v___x_369_; 
v___x_369_ = l_Lean_Fmt_fmt_x3f(v___y_368_, v___y_366_, v___y_365_);
if (lean_ptr_tag(v___x_369_) == 0)
{
lean_object* v_a_370_; lean_object* v_a_371_; lean_object* v___x_373_; uint8_t v_isShared_374_; uint8_t v_isSharedCheck_386_; 
v_a_370_ = lean_ctor_get(v___x_369_, 0);
v_a_371_ = lean_ctor_get(v___x_369_, 1);
v_isSharedCheck_386_ = !lean_is_exclusive(v___x_369_);
if (v_isSharedCheck_386_ == 0)
{
v___x_373_ = v___x_369_;
v_isShared_374_ = v_isSharedCheck_386_;
goto v_resetjp_372_;
}
else
{
lean_inc(v_a_371_);
lean_inc(v_a_370_);
lean_dec(v___x_369_);
v___x_373_ = lean_box(0);
v_isShared_374_ = v_isSharedCheck_386_;
goto v_resetjp_372_;
}
v_resetjp_372_:
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_384_; 
v___x_375_ = lean_unsigned_to_nat(2u);
v___x_376_ = lean_mk_empty_array_with_capacity(v___x_375_);
v___x_377_ = lean_array_push(v___x_376_, v___y_367_);
v___x_378_ = lean_array_push(v___x_377_, v_a_370_);
v___x_379_ = 0;
v___x_380_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_380_, 0, v___x_363_);
lean_ctor_set_uint8(v___x_380_, 1, v___x_379_);
lean_ctor_set_uint8(v___x_380_, 2, v___x_379_);
lean_ctor_set_uint8(v___x_380_, 3, v___x_379_);
v___x_381_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_378_, v___x_380_);
v___x_382_ = l_Lean_Fmt_TaggedDoc_withPosition(v___x_381_);
if (v_isShared_374_ == 0)
{
lean_ctor_set(v___x_373_, 0, v___x_382_);
v___x_384_ = v___x_373_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_382_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v_a_371_);
v___x_384_ = v_reuseFailAlloc_385_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
return v___x_384_;
}
}
}
else
{
lean_dec_ref(v___y_367_);
return v___x_369_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermReturn___boxed(lean_object* v_x_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lean_Fmt_fmtTermReturn(v_x_418_, v_a_419_, v_a_420_);
lean_dec_ref(v_a_419_);
return v_res_421_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1(){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_428_ = l_Lean_Fmt_fmtAttribute;
v___x_429_ = ((lean_object*)(l_Lean_Fmt_fmtTermReturn___closed__1));
v___x_430_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___closed__1));
v___x_431_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermReturn___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_428_, v___x_429_, v___x_430_, v___x_431_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___boxed(lean_object* v_a_434_){
_start:
{
lean_object* v_res_435_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1();
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoBreak(lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_){
_start:
{
lean_object* v___x_439_; 
v___x_439_ = l_Lean_Fmt_fmtAtomic(v_a_436_, v_a_437_, v_a_438_);
return v___x_439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoBreak___boxed(lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_){
_start:
{
lean_object* v_res_443_; 
v_res_443_ = l_Lean_Fmt_fmtDoBreak(v_a_440_, v_a_441_, v_a_442_);
lean_dec_ref(v_a_441_);
return v_res_443_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1(){
_start:
{
lean_object* v___f_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v___f_457_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__0));
v___x_458_ = l_Lean_Fmt_fmtAttribute;
v___x_459_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__2));
v___x_460_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__4));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_458_, v___x_459_, v___x_460_, v___f_457_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___boxed(lean_object* v_a_463_){
_start:
{
lean_object* v_res_464_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1();
v_res_464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_464_, 0, _res.v0);
}
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoContinue(lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v___x_468_; 
v___x_468_ = l_Lean_Fmt_fmtAtomic(v_a_465_, v_a_466_, v_a_467_);
return v___x_468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoContinue___boxed(lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_){
_start:
{
lean_object* v_res_472_; 
v_res_472_ = l_Lean_Fmt_fmtDoContinue(v_a_469_, v_a_470_, v_a_471_);
lean_dec_ref(v_a_470_);
return v_res_472_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1(){
_start:
{
lean_object* v___f_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
v___f_485_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___closed__0));
v___x_486_ = l_Lean_Fmt_fmtAttribute;
v___x_487_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__1));
v___x_488_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___closed__3));
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_486_, v___x_487_, v___x_488_, v___f_485_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___boxed(lean_object* v_a_491_){
_start:
{
lean_object* v_res_492_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1();
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReturn(lean_object* v_x_499_, lean_object* v_a_500_, lean_object* v_a_501_){
_start:
{
lean_object* v___x_502_; uint8_t v___x_503_; lean_object* v___y_505_; lean_object* v___y_506_; lean_object* v___y_507_; lean_object* v___y_508_; 
v___x_502_ = ((lean_object*)(l_Lean_Fmt_fmtDoReturn___closed__1));
lean_inc(v_x_499_);
v___x_503_ = l_Lean_Syntax_isOfKind(v_x_499_, v___x_502_);
if (v___x_503_ == 0)
{
lean_object* v___x_527_; lean_object* v___x_528_; 
lean_dec(v_x_499_);
v___x_527_ = l_Lean_Fmt_Error_partialFormatter;
v___x_528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_528_, 0, v___x_527_);
lean_ctor_set(v___x_528_, 1, v_a_501_);
return v___x_528_;
}
else
{
lean_object* v___x_529_; lean_object* v_returnTk_530_; lean_object* v_e_x3f_532_; lean_object* v___y_533_; lean_object* v___y_534_; lean_object* v___x_549_; lean_object* v___x_550_; uint8_t v___x_551_; 
v___x_529_ = lean_unsigned_to_nat(0u);
v_returnTk_530_ = l_Lean_Syntax_getArg(v_x_499_, v___x_529_);
v___x_549_ = lean_unsigned_to_nat(1u);
v___x_550_ = l_Lean_Syntax_getArg(v_x_499_, v___x_549_);
lean_dec(v_x_499_);
v___x_551_ = l_Lean_Syntax_isNone(v___x_550_);
if (v___x_551_ == 0)
{
uint8_t v___x_552_; 
lean_inc(v___x_550_);
v___x_552_ = l_Lean_Syntax_matchesNull(v___x_550_, v___x_549_);
if (v___x_552_ == 0)
{
lean_object* v___x_553_; lean_object* v___x_554_; 
lean_dec(v___x_550_);
lean_dec(v_returnTk_530_);
v___x_553_ = l_Lean_Fmt_Error_partialFormatter;
v___x_554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
lean_ctor_set(v___x_554_, 1, v_a_501_);
return v___x_554_;
}
else
{
lean_object* v_e_x3f_555_; lean_object* v___x_556_; 
v_e_x3f_555_ = l_Lean_Syntax_getArg(v___x_550_, v___x_529_);
lean_dec(v___x_550_);
v___x_556_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_556_, 0, v_e_x3f_555_);
v_e_x3f_532_ = v___x_556_;
v___y_533_ = v_a_500_;
v___y_534_ = v_a_501_;
goto v___jp_531_;
}
}
else
{
lean_object* v___x_557_; 
lean_dec(v___x_550_);
v___x_557_ = lean_box(0);
v_e_x3f_532_ = v___x_557_;
v___y_533_ = v_a_500_;
v___y_534_ = v_a_501_;
goto v___jp_531_;
}
v___jp_531_:
{
lean_object* v___x_535_; 
v___x_535_ = l_Lean_Fmt_fmt(v_returnTk_530_, v___y_533_, v___y_534_);
if (lean_ptr_tag(v___x_535_) == 0)
{
if (!lean_is_scalar(v_e_x3f_532_))
{
lean_object* v_a_539_; lean_object* v_a_540_; lean_object* v_val_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_548_; 
v_a_539_ = lean_ctor_get(v___x_535_, 0);
lean_inc(v_a_539_);
v_a_540_ = lean_ctor_get(v___x_535_, 1);
lean_inc(v_a_540_);
lean_dec_ref_known(v___x_535_, 2);
v_val_541_ = lean_ctor_get(v_e_x3f_532_, 0);
v_isSharedCheck_548_ = !lean_is_exclusive(v_e_x3f_532_);
if (v_isSharedCheck_548_ == 0)
{
v___x_543_ = v_e_x3f_532_;
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_val_541_);
lean_dec(v_e_x3f_532_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_548_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_546_; 
if (v_isShared_544_ == 0)
{
v___x_546_ = v___x_543_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_547_; 
v_reuseFailAlloc_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_547_, 0, v_val_541_);
v___x_546_ = v_reuseFailAlloc_547_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
v___y_505_ = v_a_540_;
v___y_506_ = v___y_533_;
v___y_507_ = v_a_539_;
v___y_508_ = v___x_546_;
goto v___jp_504_;
}
}
}
else
{
lean_object* v_a_536_; lean_object* v_a_537_; lean_object* v___x_538_; 
v_a_536_ = lean_ctor_get(v___x_535_, 0);
lean_inc(v_a_536_);
v_a_537_ = lean_ctor_get(v___x_535_, 1);
lean_inc(v_a_537_);
lean_dec_ref_known(v___x_535_, 2);
v___x_538_ = lean_box(0);
v___y_505_ = v_a_537_;
v___y_506_ = v___y_533_;
v___y_507_ = v_a_536_;
v___y_508_ = v___x_538_;
goto v___jp_504_;
}
}
else
{
lean_dec(v_e_x3f_532_);
return v___x_535_;
}
}
}
v___jp_504_:
{
lean_object* v___x_509_; 
v___x_509_ = l_Lean_Fmt_fmt_x3f(v___y_508_, v___y_506_, v___y_505_);
if (lean_ptr_tag(v___x_509_) == 0)
{
lean_object* v_a_510_; lean_object* v_a_511_; lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_526_; 
v_a_510_ = lean_ctor_get(v___x_509_, 0);
v_a_511_ = lean_ctor_get(v___x_509_, 1);
v_isSharedCheck_526_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_526_ == 0)
{
v___x_513_ = v___x_509_;
v_isShared_514_ = v_isSharedCheck_526_;
goto v_resetjp_512_;
}
else
{
lean_inc(v_a_511_);
lean_inc(v_a_510_);
lean_dec(v___x_509_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_526_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; uint8_t v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_524_; 
v___x_515_ = lean_unsigned_to_nat(2u);
v___x_516_ = lean_mk_empty_array_with_capacity(v___x_515_);
v___x_517_ = lean_array_push(v___x_516_, v___y_507_);
v___x_518_ = lean_array_push(v___x_517_, v_a_510_);
v___x_519_ = 0;
v___x_520_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_520_, 0, v___x_503_);
lean_ctor_set_uint8(v___x_520_, 1, v___x_519_);
lean_ctor_set_uint8(v___x_520_, 2, v___x_519_);
lean_ctor_set_uint8(v___x_520_, 3, v___x_519_);
v___x_521_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_518_, v___x_520_);
v___x_522_ = l_Lean_Fmt_TaggedDoc_withPosition(v___x_521_);
if (v_isShared_514_ == 0)
{
lean_ctor_set(v___x_513_, 0, v___x_522_);
v___x_524_ = v___x_513_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v___x_522_);
lean_ctor_set(v_reuseFailAlloc_525_, 1, v_a_511_);
v___x_524_ = v_reuseFailAlloc_525_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
return v___x_524_;
}
}
}
else
{
lean_dec_ref(v___y_507_);
return v___x_509_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReturn___boxed(lean_object* v_x_558_, lean_object* v_a_559_, lean_object* v_a_560_){
_start:
{
lean_object* v_res_561_; 
v_res_561_ = l_Lean_Fmt_fmtDoReturn(v_x_558_, v_a_559_, v_a_560_);
lean_dec_ref(v_a_559_);
return v_res_561_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1(){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_568_ = l_Lean_Fmt_fmtAttribute;
v___x_569_ = ((lean_object*)(l_Lean_Fmt_fmtDoReturn___closed__1));
v___x_570_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___closed__1));
v___x_571_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoReturn___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_568_, v___x_569_, v___x_570_, v___x_571_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___boxed(lean_object* v_a_574_){
_start:
{
lean_object* v_res_575_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1();
v_res_575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_575_, 0, _res.v0);
}
return v_res_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoDbgTrace(lean_object* v_x_582_, lean_object* v_a_583_, lean_object* v_a_584_){
_start:
{
lean_object* v___x_585_; uint8_t v___x_586_; 
v___x_585_ = ((lean_object*)(l_Lean_Fmt_fmtDoDbgTrace___closed__1));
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
lean_object* v___x_589_; lean_object* v_dbgTraceTk_590_; lean_object* v___x_591_; 
v___x_589_ = lean_unsigned_to_nat(0u);
v_dbgTraceTk_590_ = l_Lean_Syntax_getArg(v_x_582_, v___x_589_);
v___x_591_ = l_Lean_Fmt_fmt(v_dbgTraceTk_590_, v_a_583_, v_a_584_);
if (lean_ptr_tag(v___x_591_) == 0)
{
lean_object* v_a_592_; lean_object* v_a_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
v_a_592_ = lean_ctor_get(v___x_591_, 0);
lean_inc(v_a_592_);
v_a_593_ = lean_ctor_get(v___x_591_, 1);
lean_inc(v_a_593_);
lean_dec_ref_known(v___x_591_, 2);
v___x_594_ = lean_unsigned_to_nat(1u);
v___x_595_ = l_Lean_Syntax_getArg(v_x_582_, v___x_594_);
lean_dec(v_x_582_);
v___x_596_ = l_Lean_Fmt_fmt(v___x_595_, v_a_583_, v_a_593_);
if (lean_ptr_tag(v___x_596_) == 0)
{
lean_object* v_a_597_; lean_object* v_a_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_612_; 
v_a_597_ = lean_ctor_get(v___x_596_, 0);
v_a_598_ = lean_ctor_get(v___x_596_, 1);
v_isSharedCheck_612_ = !lean_is_exclusive(v___x_596_);
if (v_isSharedCheck_612_ == 0)
{
v___x_600_ = v___x_596_;
v_isShared_601_ = v_isSharedCheck_612_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_a_598_);
lean_inc(v_a_597_);
lean_dec(v___x_596_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_612_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; uint8_t v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_610_; 
v___x_602_ = lean_unsigned_to_nat(2u);
v___x_603_ = lean_mk_empty_array_with_capacity(v___x_602_);
v___x_604_ = lean_array_push(v___x_603_, v_a_592_);
v___x_605_ = lean_array_push(v___x_604_, v_a_597_);
v___x_606_ = 0;
v___x_607_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_607_, 0, v___x_586_);
lean_ctor_set_uint8(v___x_607_, 1, v___x_606_);
lean_ctor_set_uint8(v___x_607_, 2, v___x_606_);
lean_ctor_set_uint8(v___x_607_, 3, v___x_606_);
v___x_608_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_605_, v___x_607_);
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 0, v___x_608_);
v___x_610_ = v___x_600_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_a_598_);
v___x_610_ = v_reuseFailAlloc_611_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
return v___x_610_;
}
}
}
else
{
lean_dec(v_a_592_);
return v___x_596_;
}
}
else
{
lean_dec(v_x_582_);
return v___x_591_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoDbgTrace___boxed(lean_object* v_x_613_, lean_object* v_a_614_, lean_object* v_a_615_){
_start:
{
lean_object* v_res_616_; 
v_res_616_ = l_Lean_Fmt_fmtDoDbgTrace(v_x_613_, v_a_614_, v_a_615_);
lean_dec_ref(v_a_614_);
return v_res_616_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1(){
_start:
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_623_ = l_Lean_Fmt_fmtAttribute;
v___x_624_ = ((lean_object*)(l_Lean_Fmt_fmtDoDbgTrace___closed__1));
v___x_625_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___closed__1));
v___x_626_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoDbgTrace___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_623_, v___x_624_, v___x_625_, v___x_626_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___boxed(lean_object* v_a_629_){
_start:
{
lean_object* v_res_630_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1();
v_res_630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_630_, 0, _res.v0);
}
return v_res_630_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoAssert(lean_object* v_x_637_, lean_object* v_a_638_, lean_object* v_a_639_){
_start:
{
lean_object* v___x_640_; uint8_t v___x_641_; 
v___x_640_ = ((lean_object*)(l_Lean_Fmt_fmtDoAssert___closed__1));
lean_inc(v_x_637_);
v___x_641_ = l_Lean_Syntax_isOfKind(v_x_637_, v___x_640_);
if (v___x_641_ == 0)
{
lean_object* v___x_642_; lean_object* v___x_643_; 
lean_dec(v_x_637_);
v___x_642_ = l_Lean_Fmt_Error_partialFormatter;
v___x_643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_643_, 0, v___x_642_);
lean_ctor_set(v___x_643_, 1, v_a_639_);
return v___x_643_;
}
else
{
lean_object* v___x_644_; lean_object* v_assertTk_645_; lean_object* v___x_646_; 
v___x_644_ = lean_unsigned_to_nat(0u);
v_assertTk_645_ = l_Lean_Syntax_getArg(v_x_637_, v___x_644_);
v___x_646_ = l_Lean_Fmt_fmt(v_assertTk_645_, v_a_638_, v_a_639_);
if (lean_ptr_tag(v___x_646_) == 0)
{
lean_object* v_a_647_; lean_object* v_a_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v_a_647_ = lean_ctor_get(v___x_646_, 0);
lean_inc(v_a_647_);
v_a_648_ = lean_ctor_get(v___x_646_, 1);
lean_inc(v_a_648_);
lean_dec_ref_known(v___x_646_, 2);
v___x_649_ = lean_unsigned_to_nat(1u);
v___x_650_ = l_Lean_Syntax_getArg(v_x_637_, v___x_649_);
lean_dec(v_x_637_);
v___x_651_ = l_Lean_Fmt_fmt(v___x_650_, v_a_638_, v_a_648_);
if (lean_ptr_tag(v___x_651_) == 0)
{
lean_object* v_a_652_; lean_object* v_a_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_667_; 
v_a_652_ = lean_ctor_get(v___x_651_, 0);
v_a_653_ = lean_ctor_get(v___x_651_, 1);
v_isSharedCheck_667_ = !lean_is_exclusive(v___x_651_);
if (v_isSharedCheck_667_ == 0)
{
v___x_655_ = v___x_651_;
v_isShared_656_ = v_isSharedCheck_667_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_a_653_);
lean_inc(v_a_652_);
lean_dec(v___x_651_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_667_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; uint8_t v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_665_; 
v___x_657_ = lean_unsigned_to_nat(2u);
v___x_658_ = lean_mk_empty_array_with_capacity(v___x_657_);
v___x_659_ = lean_array_push(v___x_658_, v_a_647_);
v___x_660_ = lean_array_push(v___x_659_, v_a_652_);
v___x_661_ = 0;
v___x_662_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_662_, 0, v___x_641_);
lean_ctor_set_uint8(v___x_662_, 1, v___x_661_);
lean_ctor_set_uint8(v___x_662_, 2, v___x_661_);
lean_ctor_set_uint8(v___x_662_, 3, v___x_661_);
v___x_663_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_660_, v___x_662_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 0, v___x_663_);
v___x_665_ = v___x_655_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v___x_663_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v_a_653_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
return v___x_665_;
}
}
}
else
{
lean_dec(v_a_647_);
return v___x_651_;
}
}
else
{
lean_dec(v_x_637_);
return v___x_646_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoAssert___boxed(lean_object* v_x_668_, lean_object* v_a_669_, lean_object* v_a_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l_Lean_Fmt_fmtDoAssert(v_x_668_, v_a_669_, v_a_670_);
lean_dec_ref(v_a_669_);
return v_res_671_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1(){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_678_ = l_Lean_Fmt_fmtAttribute;
v___x_679_ = ((lean_object*)(l_Lean_Fmt_fmtDoAssert___closed__1));
v___x_680_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___closed__1));
v___x_681_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoAssert___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_678_, v___x_679_, v___x_680_, v___x_681_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___boxed(lean_object* v_a_684_){
_start:
{
lean_object* v_res_685_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1();
v_res_685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_685_, 0, _res.v0);
}
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoDebugAssert(lean_object* v_x_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v___x_695_; uint8_t v___x_696_; 
v___x_695_ = ((lean_object*)(l_Lean_Fmt_fmtDoDebugAssert___closed__1));
lean_inc(v_x_692_);
v___x_696_ = l_Lean_Syntax_isOfKind(v_x_692_, v___x_695_);
if (v___x_696_ == 0)
{
lean_object* v___x_697_; lean_object* v___x_698_; 
lean_dec(v_x_692_);
v___x_697_ = l_Lean_Fmt_Error_partialFormatter;
v___x_698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_698_, 0, v___x_697_);
lean_ctor_set(v___x_698_, 1, v_a_694_);
return v___x_698_;
}
else
{
lean_object* v___x_699_; lean_object* v_debugAssertTk_700_; lean_object* v___x_701_; 
v___x_699_ = lean_unsigned_to_nat(0u);
v_debugAssertTk_700_ = l_Lean_Syntax_getArg(v_x_692_, v___x_699_);
v___x_701_ = l_Lean_Fmt_fmt(v_debugAssertTk_700_, v_a_693_, v_a_694_);
if (lean_ptr_tag(v___x_701_) == 0)
{
lean_object* v_a_702_; lean_object* v_a_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; 
v_a_702_ = lean_ctor_get(v___x_701_, 0);
lean_inc(v_a_702_);
v_a_703_ = lean_ctor_get(v___x_701_, 1);
lean_inc(v_a_703_);
lean_dec_ref_known(v___x_701_, 2);
v___x_704_ = lean_unsigned_to_nat(1u);
v___x_705_ = l_Lean_Syntax_getArg(v_x_692_, v___x_704_);
lean_dec(v_x_692_);
v___x_706_ = l_Lean_Fmt_fmt(v___x_705_, v_a_693_, v_a_703_);
if (lean_ptr_tag(v___x_706_) == 0)
{
lean_object* v_a_707_; lean_object* v_a_708_; lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_722_; 
v_a_707_ = lean_ctor_get(v___x_706_, 0);
v_a_708_ = lean_ctor_get(v___x_706_, 1);
v_isSharedCheck_722_ = !lean_is_exclusive(v___x_706_);
if (v_isSharedCheck_722_ == 0)
{
v___x_710_ = v___x_706_;
v_isShared_711_ = v_isSharedCheck_722_;
goto v_resetjp_709_;
}
else
{
lean_inc(v_a_708_);
lean_inc(v_a_707_);
lean_dec(v___x_706_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_722_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; uint8_t v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_720_; 
v___x_712_ = lean_unsigned_to_nat(2u);
v___x_713_ = lean_mk_empty_array_with_capacity(v___x_712_);
v___x_714_ = lean_array_push(v___x_713_, v_a_702_);
v___x_715_ = lean_array_push(v___x_714_, v_a_707_);
v___x_716_ = 0;
v___x_717_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_717_, 0, v___x_696_);
lean_ctor_set_uint8(v___x_717_, 1, v___x_716_);
lean_ctor_set_uint8(v___x_717_, 2, v___x_716_);
lean_ctor_set_uint8(v___x_717_, 3, v___x_716_);
v___x_718_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_715_, v___x_717_);
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_718_);
v___x_720_ = v___x_710_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_721_, 1, v_a_708_);
v___x_720_ = v_reuseFailAlloc_721_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
return v___x_720_;
}
}
}
else
{
lean_dec(v_a_702_);
return v___x_706_;
}
}
else
{
lean_dec(v_x_692_);
return v___x_701_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoDebugAssert___boxed(lean_object* v_x_723_, lean_object* v_a_724_, lean_object* v_a_725_){
_start:
{
lean_object* v_res_726_; 
v_res_726_ = l_Lean_Fmt_fmtDoDebugAssert(v_x_723_, v_a_724_, v_a_725_);
lean_dec_ref(v_a_724_);
return v_res_726_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1(){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_733_ = l_Lean_Fmt_fmtAttribute;
v___x_734_ = ((lean_object*)(l_Lean_Fmt_fmtDoDebugAssert___closed__1));
v___x_735_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___closed__1));
v___x_736_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoDebugAssert___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_733_, v___x_734_, v___x_735_, v___x_736_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___boxed(lean_object* v_a_739_){
_start:
{
lean_object* v_res_740_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1();
v_res_740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_740_, 0, _res.v0);
}
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoRepeat(lean_object* v_x_747_, lean_object* v_a_748_, lean_object* v_a_749_){
_start:
{
lean_object* v___x_750_; uint8_t v___x_751_; 
v___x_750_ = ((lean_object*)(l_Lean_Fmt_fmtDoRepeat___closed__1));
lean_inc(v_x_747_);
v___x_751_ = l_Lean_Syntax_isOfKind(v_x_747_, v___x_750_);
if (v___x_751_ == 0)
{
lean_object* v___x_752_; lean_object* v___x_753_; 
lean_dec(v_x_747_);
v___x_752_ = l_Lean_Fmt_Error_partialFormatter;
v___x_753_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_753_, 0, v___x_752_);
lean_ctor_set(v___x_753_, 1, v_a_749_);
return v___x_753_;
}
else
{
lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; uint8_t v___x_757_; 
v___x_754_ = lean_unsigned_to_nat(0u);
v___x_755_ = lean_unsigned_to_nat(1u);
v___x_756_ = l_Lean_Syntax_getArg(v_x_747_, v___x_755_);
v___x_757_ = l_Lean_Syntax_matchesNull(v___x_756_, v___x_754_);
if (v___x_757_ == 0)
{
lean_object* v___x_758_; lean_object* v___x_759_; 
lean_dec(v_x_747_);
v___x_758_ = l_Lean_Fmt_Error_partialFormatter;
v___x_759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_759_, 0, v___x_758_);
lean_ctor_set(v___x_759_, 1, v_a_749_);
return v___x_759_;
}
else
{
lean_object* v___x_760_; lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_760_ = lean_unsigned_to_nat(2u);
v___x_761_ = l_Lean_Syntax_getArg(v_x_747_, v___x_760_);
v___x_762_ = l_Lean_Syntax_matchesNull(v___x_761_, v___x_754_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; lean_object* v___x_764_; 
lean_dec(v_x_747_);
v___x_763_ = l_Lean_Fmt_Error_partialFormatter;
v___x_764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_764_, 0, v___x_763_);
lean_ctor_set(v___x_764_, 1, v_a_749_);
return v___x_764_;
}
else
{
lean_object* v_repeatTk_765_; lean_object* v___x_766_; 
v_repeatTk_765_ = l_Lean_Syntax_getArg(v_x_747_, v___x_754_);
v___x_766_ = l_Lean_Fmt_fmt(v_repeatTk_765_, v_a_748_, v_a_749_);
if (lean_ptr_tag(v___x_766_) == 0)
{
lean_object* v_a_767_; lean_object* v_a_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
v_a_767_ = lean_ctor_get(v___x_766_, 0);
lean_inc(v_a_767_);
v_a_768_ = lean_ctor_get(v___x_766_, 1);
lean_inc(v_a_768_);
lean_dec_ref_known(v___x_766_, 2);
v___x_769_ = lean_unsigned_to_nat(3u);
v___x_770_ = l_Lean_Syntax_getArg(v_x_747_, v___x_769_);
lean_dec(v_x_747_);
v___x_771_ = l_Lean_Fmt_fmt(v___x_770_, v_a_748_, v_a_768_);
if (lean_ptr_tag(v___x_771_) == 0)
{
lean_object* v_a_772_; lean_object* v_a_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_782_; 
v_a_772_ = lean_ctor_get(v___x_771_, 0);
v_a_773_ = lean_ctor_get(v___x_771_, 1);
v_isSharedCheck_782_ = !lean_is_exclusive(v___x_771_);
if (v_isSharedCheck_782_ == 0)
{
v___x_775_ = v___x_771_;
v_isShared_776_ = v_isSharedCheck_782_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_a_773_);
lean_inc(v_a_772_);
lean_dec(v___x_771_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_782_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
uint8_t v___x_777_; lean_object* v___x_778_; lean_object* v___x_780_; 
v___x_777_ = 1;
v___x_778_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_767_, v_a_772_, v___x_777_);
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 0, v___x_778_);
v___x_780_ = v___x_775_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v___x_778_);
lean_ctor_set(v_reuseFailAlloc_781_, 1, v_a_773_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
}
}
}
else
{
lean_dec(v_a_767_);
return v___x_771_;
}
}
else
{
lean_dec(v_x_747_);
return v___x_766_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoRepeat___boxed(lean_object* v_x_783_, lean_object* v_a_784_, lean_object* v_a_785_){
_start:
{
lean_object* v_res_786_; 
v_res_786_ = l_Lean_Fmt_fmtDoRepeat(v_x_783_, v_a_784_, v_a_785_);
lean_dec_ref(v_a_784_);
return v_res_786_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1(){
_start:
{
lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_793_ = l_Lean_Fmt_fmtAttribute;
v___x_794_ = ((lean_object*)(l_Lean_Fmt_fmtDoRepeat___closed__1));
v___x_795_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___closed__1));
v___x_796_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoRepeat___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_793_, v___x_794_, v___x_795_, v___x_796_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___boxed(lean_object* v_a_799_){
_start:
{
lean_object* v_res_800_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1();
v_res_800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_800_, 0, _res.v0);
}
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLet(lean_object* v_x_819_, lean_object* v_a_820_, lean_object* v_a_821_){
_start:
{
lean_object* v___x_822_; uint8_t v___x_823_; 
v___x_822_ = ((lean_object*)(l_Lean_Fmt_fmtDoLet___closed__1));
lean_inc(v_x_819_);
v___x_823_ = l_Lean_Syntax_isOfKind(v_x_819_, v___x_822_);
if (v___x_823_ == 0)
{
lean_object* v___x_824_; lean_object* v___x_825_; 
lean_dec(v_x_819_);
v___x_824_ = l_Lean_Fmt_Error_partialFormatter;
v___x_825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_824_);
lean_ctor_set(v___x_825_, 1, v_a_821_);
return v___x_825_;
}
else
{
lean_object* v___x_826_; lean_object* v_letTk_827_; lean_object* v_mutTk_x3f_829_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___x_869_; lean_object* v___x_870_; uint8_t v___x_871_; 
v___x_826_ = lean_unsigned_to_nat(0u);
v_letTk_827_ = l_Lean_Syntax_getArg(v_x_819_, v___x_826_);
v___x_869_ = lean_unsigned_to_nat(1u);
v___x_870_ = l_Lean_Syntax_getArg(v_x_819_, v___x_869_);
v___x_871_ = l_Lean_Syntax_isNone(v___x_870_);
if (v___x_871_ == 0)
{
uint8_t v___x_872_; 
lean_inc(v___x_870_);
v___x_872_ = l_Lean_Syntax_matchesNull(v___x_870_, v___x_869_);
if (v___x_872_ == 0)
{
lean_object* v___x_873_; lean_object* v___x_874_; 
lean_dec(v___x_870_);
lean_dec(v_letTk_827_);
lean_dec(v_x_819_);
v___x_873_ = l_Lean_Fmt_Error_partialFormatter;
v___x_874_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_874_, 0, v___x_873_);
lean_ctor_set(v___x_874_, 1, v_a_821_);
return v___x_874_;
}
else
{
lean_object* v_mutTk_x3f_875_; lean_object* v___x_876_; 
v_mutTk_x3f_875_ = l_Lean_Syntax_getArg(v___x_870_, v___x_826_);
lean_dec(v___x_870_);
v___x_876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_876_, 0, v_mutTk_x3f_875_);
v_mutTk_x3f_829_ = v___x_876_;
v___y_830_ = v_a_820_;
v___y_831_ = v_a_821_;
goto v___jp_828_;
}
}
else
{
lean_object* v___x_877_; 
lean_dec(v___x_870_);
v___x_877_ = lean_box(0);
v_mutTk_x3f_829_ = v___x_877_;
v___y_830_ = v_a_820_;
v___y_831_ = v_a_821_;
goto v___jp_828_;
}
v___jp_828_:
{
lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_832_ = lean_unsigned_to_nat(2u);
v___x_833_ = l_Lean_Syntax_getArg(v_x_819_, v___x_832_);
v___x_834_ = ((lean_object*)(l_Lean_Fmt_fmtDoLet___closed__3));
lean_inc(v___x_833_);
v___x_835_ = l_Lean_Syntax_isOfKind(v___x_833_, v___x_834_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; lean_object* v___x_837_; 
lean_dec(v___x_833_);
lean_dec(v_mutTk_x3f_829_);
lean_dec(v_letTk_827_);
lean_dec(v_x_819_);
v___x_836_ = l_Lean_Fmt_Error_partialFormatter;
v___x_837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_836_);
lean_ctor_set(v___x_837_, 1, v___y_831_);
return v___x_837_;
}
else
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; uint8_t v___x_841_; 
v___x_838_ = lean_unsigned_to_nat(3u);
v___x_839_ = l_Lean_Syntax_getArg(v_x_819_, v___x_838_);
lean_dec(v_x_819_);
v___x_840_ = ((lean_object*)(l_Lean_Fmt_fmtDoLet___closed__5));
lean_inc(v___x_839_);
v___x_841_ = l_Lean_Syntax_isOfKind(v___x_839_, v___x_840_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; lean_object* v___x_843_; 
lean_dec(v___x_839_);
lean_dec(v___x_833_);
lean_dec(v_mutTk_x3f_829_);
lean_dec(v_letTk_827_);
v___x_842_ = l_Lean_Fmt_Error_partialFormatter;
v___x_843_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_843_, 0, v___x_842_);
lean_ctor_set(v___x_843_, 1, v___y_831_);
return v___x_843_;
}
else
{
lean_object* v___x_844_; 
v___x_844_ = l_Lean_Fmt_fmt(v_letTk_827_, v___y_830_, v___y_831_);
if (lean_ptr_tag(v___x_844_) == 0)
{
lean_object* v_a_845_; lean_object* v_a_846_; lean_object* v___x_847_; 
v_a_845_ = lean_ctor_get(v___x_844_, 0);
lean_inc(v_a_845_);
v_a_846_ = lean_ctor_get(v___x_844_, 1);
lean_inc(v_a_846_);
lean_dec_ref_known(v___x_844_, 2);
v___x_847_ = l_Lean_Fmt_fmt_x3f(v_mutTk_x3f_829_, v___y_830_, v_a_846_);
if (lean_ptr_tag(v___x_847_) == 0)
{
lean_object* v_a_848_; lean_object* v_a_849_; lean_object* v___x_850_; 
v_a_848_ = lean_ctor_get(v___x_847_, 0);
lean_inc(v_a_848_);
v_a_849_ = lean_ctor_get(v___x_847_, 1);
lean_inc(v_a_849_);
lean_dec_ref_known(v___x_847_, 2);
v___x_850_ = l_Lean_Fmt_fmt(v___x_833_, v___y_830_, v_a_849_);
if (lean_ptr_tag(v___x_850_) == 0)
{
lean_object* v_a_851_; lean_object* v_a_852_; lean_object* v___x_853_; 
v_a_851_ = lean_ctor_get(v___x_850_, 0);
lean_inc(v_a_851_);
v_a_852_ = lean_ctor_get(v___x_850_, 1);
lean_inc(v_a_852_);
lean_dec_ref_known(v___x_850_, 2);
v___x_853_ = l_Lean_Fmt_fmt(v___x_839_, v___y_830_, v_a_852_);
if (lean_ptr_tag(v___x_853_) == 0)
{
lean_object* v_a_854_; lean_object* v_a_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_868_; 
v_a_854_ = lean_ctor_get(v___x_853_, 0);
v_a_855_ = lean_ctor_get(v___x_853_, 1);
v_isSharedCheck_868_ = !lean_is_exclusive(v___x_853_);
if (v_isSharedCheck_868_ == 0)
{
v___x_857_ = v___x_853_;
v_isShared_858_ = v_isSharedCheck_868_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_a_855_);
lean_inc(v_a_854_);
lean_dec(v___x_853_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_868_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; uint8_t v___x_863_; lean_object* v___x_864_; lean_object* v___x_866_; 
v___x_859_ = lean_mk_empty_array_with_capacity(v___x_832_);
v___x_860_ = lean_array_push(v___x_859_, v_a_845_);
v___x_861_ = lean_array_push(v___x_860_, v_a_848_);
v___x_862_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_861_);
lean_dec_ref(v___x_861_);
v___x_863_ = 0;
v___x_864_ = l_Lean_Fmt_Layouts_letDecl(v___x_862_, v_a_851_, v_a_854_, v___x_863_);
if (v_isShared_858_ == 0)
{
lean_ctor_set(v___x_857_, 0, v___x_864_);
v___x_866_ = v___x_857_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_867_; 
v_reuseFailAlloc_867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_867_, 0, v___x_864_);
lean_ctor_set(v_reuseFailAlloc_867_, 1, v_a_855_);
v___x_866_ = v_reuseFailAlloc_867_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
return v___x_866_;
}
}
}
else
{
lean_dec(v_a_851_);
lean_dec(v_a_848_);
lean_dec(v_a_845_);
return v___x_853_;
}
}
else
{
lean_dec(v_a_848_);
lean_dec(v_a_845_);
lean_dec(v___x_839_);
return v___x_850_;
}
}
else
{
lean_dec(v_a_845_);
lean_dec(v___x_839_);
lean_dec(v___x_833_);
return v___x_847_;
}
}
else
{
lean_dec(v___x_839_);
lean_dec(v___x_833_);
lean_dec(v_mutTk_x3f_829_);
return v___x_844_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLet___boxed(lean_object* v_x_878_, lean_object* v_a_879_, lean_object* v_a_880_){
_start:
{
lean_object* v_res_881_; 
v_res_881_ = l_Lean_Fmt_fmtDoLet(v_x_878_, v_a_879_, v_a_880_);
lean_dec_ref(v_a_879_);
return v_res_881_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1(){
_start:
{
lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_888_ = l_Lean_Fmt_fmtAttribute;
v___x_889_ = ((lean_object*)(l_Lean_Fmt_fmtDoLet___closed__1));
v___x_890_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___closed__1));
v___x_891_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoLet___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_888_, v___x_889_, v___x_890_, v___x_891_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___boxed(lean_object* v_a_894_){
_start:
{
lean_object* v_res_895_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1();
v_res_895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_895_, 0, _res.v0);
}
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoHave(lean_object* v_x_902_, lean_object* v_a_903_, lean_object* v_a_904_){
_start:
{
lean_object* v___x_905_; uint8_t v___x_906_; 
v___x_905_ = ((lean_object*)(l_Lean_Fmt_fmtDoHave___closed__1));
lean_inc(v_x_902_);
v___x_906_ = l_Lean_Syntax_isOfKind(v_x_902_, v___x_905_);
if (v___x_906_ == 0)
{
lean_object* v___x_907_; lean_object* v___x_908_; 
lean_dec(v_x_902_);
v___x_907_ = l_Lean_Fmt_Error_partialFormatter;
v___x_908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_907_);
lean_ctor_set(v___x_908_, 1, v_a_904_);
return v___x_908_;
}
else
{
lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; uint8_t v___x_912_; 
v___x_909_ = lean_unsigned_to_nat(1u);
v___x_910_ = l_Lean_Syntax_getArg(v_x_902_, v___x_909_);
v___x_911_ = ((lean_object*)(l_Lean_Fmt_fmtDoLet___closed__3));
lean_inc(v___x_910_);
v___x_912_ = l_Lean_Syntax_isOfKind(v___x_910_, v___x_911_);
if (v___x_912_ == 0)
{
lean_object* v___x_913_; lean_object* v___x_914_; 
lean_dec(v___x_910_);
lean_dec(v_x_902_);
v___x_913_ = l_Lean_Fmt_Error_partialFormatter;
v___x_914_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_913_);
lean_ctor_set(v___x_914_, 1, v_a_904_);
return v___x_914_;
}
else
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; uint8_t v___x_918_; 
v___x_915_ = lean_unsigned_to_nat(2u);
v___x_916_ = l_Lean_Syntax_getArg(v_x_902_, v___x_915_);
v___x_917_ = ((lean_object*)(l_Lean_Fmt_fmtDoLet___closed__5));
lean_inc(v___x_916_);
v___x_918_ = l_Lean_Syntax_isOfKind(v___x_916_, v___x_917_);
if (v___x_918_ == 0)
{
lean_object* v___x_919_; lean_object* v___x_920_; 
lean_dec(v___x_916_);
lean_dec(v___x_910_);
lean_dec(v_x_902_);
v___x_919_ = l_Lean_Fmt_Error_partialFormatter;
v___x_920_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_920_, 0, v___x_919_);
lean_ctor_set(v___x_920_, 1, v_a_904_);
return v___x_920_;
}
else
{
lean_object* v___x_921_; lean_object* v_haveTk_922_; lean_object* v___x_923_; 
v___x_921_ = lean_unsigned_to_nat(0u);
v_haveTk_922_ = l_Lean_Syntax_getArg(v_x_902_, v___x_921_);
lean_dec(v_x_902_);
v___x_923_ = l_Lean_Fmt_fmt(v_haveTk_922_, v_a_903_, v_a_904_);
if (lean_ptr_tag(v___x_923_) == 0)
{
lean_object* v_a_924_; lean_object* v_a_925_; lean_object* v___x_926_; 
v_a_924_ = lean_ctor_get(v___x_923_, 0);
lean_inc(v_a_924_);
v_a_925_ = lean_ctor_get(v___x_923_, 1);
lean_inc(v_a_925_);
lean_dec_ref_known(v___x_923_, 2);
v___x_926_ = l_Lean_Fmt_fmt(v___x_910_, v_a_903_, v_a_925_);
if (lean_ptr_tag(v___x_926_) == 0)
{
lean_object* v_a_927_; lean_object* v_a_928_; lean_object* v___x_929_; 
v_a_927_ = lean_ctor_get(v___x_926_, 0);
lean_inc(v_a_927_);
v_a_928_ = lean_ctor_get(v___x_926_, 1);
lean_inc(v_a_928_);
lean_dec_ref_known(v___x_926_, 2);
v___x_929_ = l_Lean_Fmt_fmt(v___x_916_, v_a_903_, v_a_928_);
if (lean_ptr_tag(v___x_929_) == 0)
{
lean_object* v_a_930_; lean_object* v_a_931_; lean_object* v___x_933_; uint8_t v_isShared_934_; uint8_t v_isSharedCheck_940_; 
v_a_930_ = lean_ctor_get(v___x_929_, 0);
v_a_931_ = lean_ctor_get(v___x_929_, 1);
v_isSharedCheck_940_ = !lean_is_exclusive(v___x_929_);
if (v_isSharedCheck_940_ == 0)
{
v___x_933_ = v___x_929_;
v_isShared_934_ = v_isSharedCheck_940_;
goto v_resetjp_932_;
}
else
{
lean_inc(v_a_931_);
lean_inc(v_a_930_);
lean_dec(v___x_929_);
v___x_933_ = lean_box(0);
v_isShared_934_ = v_isSharedCheck_940_;
goto v_resetjp_932_;
}
v_resetjp_932_:
{
uint8_t v___x_935_; lean_object* v___x_936_; lean_object* v___x_938_; 
v___x_935_ = 0;
v___x_936_ = l_Lean_Fmt_Layouts_letDecl(v_a_924_, v_a_927_, v_a_930_, v___x_935_);
if (v_isShared_934_ == 0)
{
lean_ctor_set(v___x_933_, 0, v___x_936_);
v___x_938_ = v___x_933_;
goto v_reusejp_937_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v___x_936_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v_a_931_);
v___x_938_ = v_reuseFailAlloc_939_;
goto v_reusejp_937_;
}
v_reusejp_937_:
{
return v___x_938_;
}
}
}
else
{
lean_dec(v_a_927_);
lean_dec(v_a_924_);
return v___x_929_;
}
}
else
{
lean_dec(v_a_924_);
lean_dec(v___x_916_);
return v___x_926_;
}
}
else
{
lean_dec(v___x_916_);
lean_dec(v___x_910_);
return v___x_923_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoHave___boxed(lean_object* v_x_941_, lean_object* v_a_942_, lean_object* v_a_943_){
_start:
{
lean_object* v_res_944_; 
v_res_944_ = l_Lean_Fmt_fmtDoHave(v_x_941_, v_a_942_, v_a_943_);
lean_dec_ref(v_a_942_);
return v_res_944_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1(){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_951_ = l_Lean_Fmt_fmtAttribute;
v___x_952_ = ((lean_object*)(l_Lean_Fmt_fmtDoHave___closed__1));
v___x_953_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___closed__1));
v___x_954_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoHave___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_951_, v___x_952_, v___x_953_, v___x_954_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___boxed(lean_object* v_a_957_){
_start:
{
lean_object* v_res_958_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1();
v_res_958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_958_, 0, _res.v0);
}
return v_res_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetElseLike(lean_object* v_decl_961_, lean_object* v_declComponents_962_, lean_object* v_pipeTk_x3f_963_, lean_object* v_elseSeq_x3f_964_, lean_object* v_body_x3f_965_, lean_object* v_a_966_, lean_object* v_a_967_){
_start:
{
lean_object* v___y_969_; lean_object* v___y_970_; lean_object* v___y_971_; lean_object* v___y_978_; lean_object* v___y_979_; lean_object* v___y_996_; 
if (!lean_is_scalar(v_pipeTk_x3f_963_))
{
lean_object* v_val_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; 
v_val_1004_ = lean_ctor_get(v_pipeTk_x3f_963_, 0);
v___x_1005_ = lean_unsigned_to_nat(1u);
v___x_1006_ = lean_mk_empty_array_with_capacity(v___x_1005_);
lean_inc(v_val_1004_);
v___x_1007_ = lean_array_push(v___x_1006_, v_val_1004_);
v___y_996_ = v___x_1007_;
goto v___jp_995_;
}
else
{
lean_object* v___x_1003_; 
v___x_1003_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElseLike___closed__0));
v___y_996_ = v___x_1003_;
goto v___jp_995_;
}
v___jp_968_:
{
if (lean_obj_tag(v_body_x3f_965_) == 1)
{
lean_object* v_val_972_; lean_object* v___x_973_; lean_object* v___x_974_; 
v_val_972_ = lean_ctor_get(v_body_x3f_965_, 0);
lean_inc(v_val_972_);
lean_dec_ref_known(v_body_x3f_965_, 1);
v___x_973_ = lean_box(0);
v___x_974_ = l_Lean_Fmt_fmtTermInstruction(v___y_971_, v___y_970_, v___x_973_, v_val_972_, v_a_966_, v___y_969_);
return v___x_974_;
}
else
{
lean_object* v___x_975_; lean_object* v___x_976_; 
lean_dec_ref(v___y_970_);
lean_dec(v_body_x3f_965_);
v___x_975_ = l_Lean_Fmt_TaggedDoc_withPosition(v___y_971_);
v___x_976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_975_);
lean_ctor_set(v___x_976_, 1, v___y_969_);
return v___x_976_;
}
}
v___jp_977_:
{
lean_object* v___x_980_; 
v___x_980_ = l_Lean_Fmt_fmt_x3f(v_pipeTk_x3f_963_, v_a_966_, v_a_967_);
if (lean_ptr_tag(v___x_980_) == 0)
{
lean_object* v_a_981_; lean_object* v_a_982_; lean_object* v___x_983_; 
v_a_981_ = lean_ctor_get(v___x_980_, 0);
lean_inc(v_a_981_);
v_a_982_ = lean_ctor_get(v___x_980_, 1);
lean_inc(v_a_982_);
lean_dec_ref_known(v___x_980_, 2);
v___x_983_ = l_Lean_Fmt_fmt_x3f(v_elseSeq_x3f_964_, v_a_966_, v_a_982_);
if (lean_ptr_tag(v___x_983_) == 0)
{
lean_object* v_a_984_; lean_object* v_a_985_; lean_object* v_instructionComponents_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; uint8_t v___x_993_; 
v_a_984_ = lean_ctor_get(v___x_983_, 0);
lean_inc(v_a_984_);
v_a_985_ = lean_ctor_get(v___x_983_, 1);
lean_inc(v_a_985_);
lean_dec_ref_known(v___x_983_, 2);
v_instructionComponents_986_ = l_Array_append___redArg(v___y_978_, v___y_979_);
lean_dec_ref(v___y_979_);
v___x_987_ = lean_unsigned_to_nat(2u);
v___x_988_ = lean_mk_empty_array_with_capacity(v___x_987_);
v___x_989_ = lean_array_push(v___x_988_, v_a_981_);
v___x_990_ = lean_array_push(v___x_989_, v_a_984_);
v___x_991_ = l_Lean_Fmt_Layouts_softSpacedAtomic(v___x_990_);
lean_dec_ref(v___x_990_);
v___x_992_ = l_Lean_Fmt_TaggedDoc_nested(v___x_991_);
v___x_993_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_992_);
if (v___x_993_ == 0)
{
lean_object* v___x_994_; 
v___x_994_ = l_Lean_Fmt_Layouts_matchDeclaration(v_decl_961_, v___x_992_);
v___y_969_ = v_a_985_;
v___y_970_ = v_instructionComponents_986_;
v___y_971_ = v___x_994_;
goto v___jp_968_;
}
else
{
lean_dec_ref(v___x_992_);
v___y_969_ = v_a_985_;
v___y_970_ = v_instructionComponents_986_;
v___y_971_ = v_decl_961_;
goto v___jp_968_;
}
}
else
{
lean_dec(v_a_981_);
lean_dec_ref(v___y_979_);
lean_dec_ref(v___y_978_);
lean_dec(v_body_x3f_965_);
lean_dec_ref(v_decl_961_);
return v___x_983_;
}
}
else
{
lean_dec_ref(v___y_979_);
lean_dec_ref(v___y_978_);
lean_dec(v_body_x3f_965_);
lean_dec(v_elseSeq_x3f_964_);
lean_dec_ref(v_decl_961_);
return v___x_980_;
}
}
v___jp_995_:
{
lean_object* v___x_997_; 
v___x_997_ = l_Array_append___redArg(v_declComponents_962_, v___y_996_);
lean_dec_ref(v___y_996_);
if (!lean_is_scalar(v_elseSeq_x3f_964_))
{
lean_object* v_val_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v_val_999_ = lean_ctor_get(v_elseSeq_x3f_964_, 0);
v___x_1000_ = lean_unsigned_to_nat(1u);
v___x_1001_ = lean_mk_empty_array_with_capacity(v___x_1000_);
lean_inc(v_val_999_);
v___x_1002_ = lean_array_push(v___x_1001_, v_val_999_);
v___y_978_ = v___x_997_;
v___y_979_ = v___x_1002_;
goto v___jp_977_;
}
else
{
lean_object* v___x_998_; 
v___x_998_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElseLike___closed__0));
v___y_978_ = v___x_997_;
v___y_979_ = v___x_998_;
goto v___jp_977_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetElseLike___boxed(lean_object* v_decl_1008_, lean_object* v_declComponents_1009_, lean_object* v_pipeTk_x3f_1010_, lean_object* v_elseSeq_x3f_1011_, lean_object* v_body_x3f_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_){
_start:
{
lean_object* v_res_1015_; 
v_res_1015_ = l_Lean_Fmt_fmtDoLetElseLike(v_decl_1008_, v_declComponents_1009_, v_pipeTk_x3f_1010_, v_elseSeq_x3f_1011_, v_body_x3f_1012_, v_a_1013_, v_a_1014_);
lean_dec_ref(v_a_1013_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtWithDoIdDecl_spec__0(size_t v_sz_1016_, size_t v_i_1017_, lean_object* v_bs_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_){
_start:
{
uint8_t v___x_1021_; 
v___x_1021_ = lean_usize_dec_lt(v_i_1017_, v_sz_1016_);
if (v___x_1021_ == 0)
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1022_, 0, v_bs_1018_);
lean_ctor_set(v___x_1022_, 1, v___y_1020_);
return v___x_1022_;
}
else
{
lean_object* v_v_1023_; lean_object* v___x_1024_; 
v_v_1023_ = lean_array_uget_borrowed(v_bs_1018_, v_i_1017_);
lean_inc(v_v_1023_);
v___x_1024_ = l_Lean_Fmt_fmt(v_v_1023_, v___y_1019_, v___y_1020_);
if (lean_ptr_tag(v___x_1024_) == 0)
{
lean_object* v_a_1025_; lean_object* v_a_1026_; lean_object* v___x_1027_; lean_object* v_bs_x27_1028_; size_t v___x_1029_; size_t v___x_1030_; lean_object* v___x_1031_; 
v_a_1025_ = lean_ctor_get(v___x_1024_, 0);
lean_inc(v_a_1025_);
v_a_1026_ = lean_ctor_get(v___x_1024_, 1);
lean_inc(v_a_1026_);
lean_dec_ref_known(v___x_1024_, 2);
v___x_1027_ = lean_unsigned_to_nat(0u);
v_bs_x27_1028_ = lean_array_uset(v_bs_1018_, v_i_1017_, v___x_1027_);
v___x_1029_ = ((size_t)1ULL);
v___x_1030_ = lean_usize_add(v_i_1017_, v___x_1029_);
v___x_1031_ = lean_array_uset(v_bs_x27_1028_, v_i_1017_, v_a_1025_);
v_i_1017_ = v___x_1030_;
v_bs_1018_ = v___x_1031_;
v___y_1020_ = v_a_1026_;
goto _start;
}
else
{
lean_object* v_a_1033_; lean_object* v_a_1034_; lean_object* v___x_1036_; uint8_t v_isShared_1037_; uint8_t v_isSharedCheck_1041_; 
lean_dec_ref(v_bs_1018_);
v_a_1033_ = lean_ctor_get(v___x_1024_, 0);
v_a_1034_ = lean_ctor_get(v___x_1024_, 1);
v_isSharedCheck_1041_ = !lean_is_exclusive(v___x_1024_);
if (v_isSharedCheck_1041_ == 0)
{
v___x_1036_ = v___x_1024_;
v_isShared_1037_ = v_isSharedCheck_1041_;
goto v_resetjp_1035_;
}
else
{
lean_inc(v_a_1034_);
lean_inc(v_a_1033_);
lean_dec(v___x_1024_);
v___x_1036_ = lean_box(0);
v_isShared_1037_ = v_isSharedCheck_1041_;
goto v_resetjp_1035_;
}
v_resetjp_1035_:
{
lean_object* v___x_1039_; 
if (v_isShared_1037_ == 0)
{
v___x_1039_ = v___x_1036_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_a_1033_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v_a_1034_);
v___x_1039_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
return v___x_1039_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtWithDoIdDecl_spec__0___boxed(lean_object* v_sz_1042_, lean_object* v_i_1043_, lean_object* v_bs_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
size_t v_sz_boxed_1047_; size_t v_i_boxed_1048_; lean_object* v_res_1049_; 
v_sz_boxed_1047_ = lean_unbox_usize(v_sz_1042_);
lean_dec(v_sz_1042_);
v_i_boxed_1048_ = lean_unbox_usize(v_i_1043_);
lean_dec(v_i_1043_);
v_res_1049_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtWithDoIdDecl_spec__0(v_sz_boxed_1047_, v_i_boxed_1048_, v_bs_1044_, v___y_1045_, v___y_1046_);
lean_dec_ref(v___y_1045_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithDoIdDecl(lean_object* v_kws_1067_, lean_object* v_cfg_x3f_1068_, lean_object* v_idDecl_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_){
_start:
{
lean_object* v___x_1072_; uint8_t v___x_1073_; 
v___x_1072_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__1));
lean_inc(v_idDecl_1069_);
v___x_1073_ = l_Lean_Syntax_isOfKind(v_idDecl_1069_, v___x_1072_);
if (v___x_1073_ == 0)
{
lean_object* v___x_1074_; lean_object* v___x_1075_; 
lean_dec(v_idDecl_1069_);
lean_dec(v_cfg_x3f_1068_);
lean_dec_ref(v_kws_1067_);
v___x_1074_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1075_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1074_);
lean_ctor_set(v___x_1075_, 1, v_a_1071_);
return v___x_1075_;
}
else
{
lean_object* v___x_1076_; lean_object* v___y_1078_; lean_object* v___y_1079_; lean_object* v___y_1080_; lean_object* v___y_1081_; lean_object* v___y_1082_; lean_object* v___y_1083_; lean_object* v___y_1084_; lean_object* v___y_1085_; lean_object* v___y_1086_; lean_object* v___x_1112_; lean_object* v___y_1114_; lean_object* v___y_1115_; lean_object* v___y_1116_; lean_object* v___y_1117_; lean_object* v___y_1118_; lean_object* v___y_1119_; lean_object* v___y_1120_; lean_object* v___y_1121_; lean_object* v_typeAscriptionTk_x3f_1143_; lean_object* v_type_x3f_1144_; lean_object* v___y_1145_; lean_object* v___y_1146_; lean_object* v___x_1174_; uint8_t v___x_1175_; 
v___x_1076_ = lean_unsigned_to_nat(0u);
v___x_1112_ = l_Lean_Syntax_getArg(v_idDecl_1069_, v___x_1076_);
v___x_1174_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__4));
lean_inc(v___x_1112_);
v___x_1175_ = l_Lean_Syntax_isOfKind(v___x_1112_, v___x_1174_);
if (v___x_1175_ == 0)
{
lean_object* v___x_1176_; lean_object* v___x_1177_; 
lean_dec(v___x_1112_);
lean_dec(v_idDecl_1069_);
lean_dec(v_cfg_x3f_1068_);
lean_dec_ref(v_kws_1067_);
v___x_1176_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1176_);
lean_ctor_set(v___x_1177_, 1, v_a_1071_);
return v___x_1177_;
}
else
{
lean_object* v___x_1178_; lean_object* v___x_1179_; uint8_t v___x_1180_; 
v___x_1178_ = lean_unsigned_to_nat(1u);
v___x_1179_ = l_Lean_Syntax_getArg(v_idDecl_1069_, v___x_1178_);
v___x_1180_ = l_Lean_Syntax_isNone(v___x_1179_);
if (v___x_1180_ == 0)
{
uint8_t v___x_1181_; 
lean_inc(v___x_1179_);
v___x_1181_ = l_Lean_Syntax_matchesNull(v___x_1179_, v___x_1178_);
if (v___x_1181_ == 0)
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
lean_dec(v___x_1179_);
lean_dec(v___x_1112_);
lean_dec(v_idDecl_1069_);
lean_dec(v_cfg_x3f_1068_);
lean_dec_ref(v_kws_1067_);
v___x_1182_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
lean_ctor_set(v___x_1183_, 1, v_a_1071_);
return v___x_1183_;
}
else
{
lean_object* v___x_1184_; lean_object* v___x_1185_; uint8_t v___x_1186_; 
v___x_1184_ = l_Lean_Syntax_getArg(v___x_1179_, v___x_1076_);
lean_dec(v___x_1179_);
v___x_1185_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__6));
lean_inc(v___x_1184_);
v___x_1186_ = l_Lean_Syntax_isOfKind(v___x_1184_, v___x_1185_);
if (v___x_1186_ == 0)
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
lean_dec(v___x_1184_);
lean_dec(v___x_1112_);
lean_dec(v_idDecl_1069_);
lean_dec(v_cfg_x3f_1068_);
lean_dec_ref(v_kws_1067_);
v___x_1187_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1188_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
lean_ctor_set(v___x_1188_, 1, v_a_1071_);
return v___x_1188_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_1189_; lean_object* v_type_x3f_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; 
v_typeAscriptionTk_x3f_1189_ = l_Lean_Syntax_getArg(v___x_1184_, v___x_1076_);
v_type_x3f_1190_ = l_Lean_Syntax_getArg(v___x_1184_, v___x_1178_);
lean_dec(v___x_1184_);
v___x_1191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1191_, 0, v_typeAscriptionTk_x3f_1189_);
v___x_1192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1192_, 0, v_type_x3f_1190_);
v_typeAscriptionTk_x3f_1143_ = v___x_1191_;
v_type_x3f_1144_ = v___x_1192_;
v___y_1145_ = v_a_1070_;
v___y_1146_ = v_a_1071_;
goto v___jp_1142_;
}
}
}
else
{
lean_object* v___x_1193_; 
lean_dec(v___x_1179_);
v___x_1193_ = lean_box(0);
v_typeAscriptionTk_x3f_1143_ = v___x_1193_;
v_type_x3f_1144_ = v___x_1193_;
v___y_1145_ = v_a_1070_;
v___y_1146_ = v_a_1071_;
goto v___jp_1142_;
}
}
v___jp_1077_:
{
lean_object* v___x_1087_; 
v___x_1087_ = l_Lean_Fmt_fmt_x3f(v___y_1086_, v___y_1080_, v___y_1084_);
if (lean_ptr_tag(v___x_1087_) == 0)
{
lean_object* v_a_1088_; lean_object* v_a_1089_; lean_object* v___x_1090_; 
v_a_1088_ = lean_ctor_get(v___x_1087_, 0);
lean_inc(v_a_1088_);
v_a_1089_ = lean_ctor_get(v___x_1087_, 1);
lean_inc(v_a_1089_);
lean_dec_ref_known(v___x_1087_, 2);
v___x_1090_ = l_Lean_Fmt_fmt(v___y_1083_, v___y_1080_, v_a_1089_);
if (lean_ptr_tag(v___x_1090_) == 0)
{
lean_object* v_a_1091_; lean_object* v_a_1092_; lean_object* v___x_1093_; 
v_a_1091_ = lean_ctor_get(v___x_1090_, 0);
lean_inc(v_a_1091_);
v_a_1092_ = lean_ctor_get(v___x_1090_, 1);
lean_inc(v_a_1092_);
lean_dec_ref_known(v___x_1090_, 2);
v___x_1093_ = l_Lean_Fmt_fmt(v___y_1081_, v___y_1080_, v_a_1092_);
if (lean_ptr_tag(v___x_1093_) == 0)
{
lean_object* v_a_1094_; lean_object* v_a_1095_; lean_object* v___x_1097_; uint8_t v_isShared_1098_; uint8_t v_isSharedCheck_1111_; 
v_a_1094_ = lean_ctor_get(v___x_1093_, 0);
v_a_1095_ = lean_ctor_get(v___x_1093_, 1);
v_isSharedCheck_1111_ = !lean_is_exclusive(v___x_1093_);
if (v_isSharedCheck_1111_ == 0)
{
v___x_1097_ = v___x_1093_;
v_isShared_1098_ = v_isSharedCheck_1111_;
goto v_resetjp_1096_;
}
else
{
lean_inc(v_a_1095_);
lean_inc(v_a_1094_);
lean_dec(v___x_1093_);
v___x_1097_ = lean_box(0);
v_isShared_1098_ = v_isSharedCheck_1111_;
goto v_resetjp_1096_;
}
v_resetjp_1096_:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1109_; 
v___x_1099_ = l_Lean_Fmt_Layouts_spacedAtomic(v___y_1082_);
lean_dec_ref(v___y_1082_);
v___x_1100_ = lean_unsigned_to_nat(1u);
v___x_1101_ = lean_mk_empty_array_with_capacity(v___x_1100_);
v___x_1102_ = lean_array_push(v___x_1101_, v___y_1079_);
v___x_1103_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__2));
v___x_1104_ = l_Lean_Fmt_Layouts_localSignature(v___x_1102_, v___x_1103_, v___y_1085_, v_a_1088_);
lean_dec_ref(v___x_1102_);
v___x_1105_ = 0;
v___x_1106_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_1104_, v_a_1091_, v_a_1094_, v___x_1105_);
v___x_1107_ = l_Lean_Fmt_Layouts_letDecl(v___x_1099_, v___y_1078_, v___x_1106_, v___x_1105_);
if (v_isShared_1098_ == 0)
{
lean_ctor_set(v___x_1097_, 0, v___x_1107_);
v___x_1109_ = v___x_1097_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v___x_1107_);
lean_ctor_set(v_reuseFailAlloc_1110_, 1, v_a_1095_);
v___x_1109_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
return v___x_1109_;
}
}
}
else
{
lean_dec(v_a_1091_);
lean_dec(v_a_1088_);
lean_dec_ref(v___y_1085_);
lean_dec_ref(v___y_1082_);
lean_dec_ref(v___y_1079_);
lean_dec_ref(v___y_1078_);
return v___x_1093_;
}
}
else
{
lean_dec(v_a_1088_);
lean_dec_ref(v___y_1085_);
lean_dec_ref(v___y_1082_);
lean_dec(v___y_1081_);
lean_dec_ref(v___y_1079_);
lean_dec_ref(v___y_1078_);
return v___x_1090_;
}
}
else
{
lean_dec_ref(v___y_1085_);
lean_dec(v___y_1083_);
lean_dec_ref(v___y_1082_);
lean_dec(v___y_1081_);
lean_dec_ref(v___y_1079_);
lean_dec_ref(v___y_1078_);
return v___x_1087_;
}
}
v___jp_1113_:
{
lean_object* v___x_1122_; 
v___x_1122_ = l_Lean_Fmt_fmt_x3f(v___y_1121_, v___y_1114_, v___y_1116_);
if (lean_ptr_tag(v___x_1122_) == 0)
{
lean_object* v_a_1123_; lean_object* v_a_1124_; lean_object* v___x_1125_; 
v_a_1123_ = lean_ctor_get(v___x_1122_, 0);
lean_inc(v_a_1123_);
v_a_1124_ = lean_ctor_get(v___x_1122_, 1);
lean_inc(v_a_1124_);
lean_dec_ref_known(v___x_1122_, 2);
v___x_1125_ = l_Lean_Fmt_fmt(v___x_1112_, v___y_1114_, v_a_1124_);
if (lean_ptr_tag(v___x_1125_) == 0)
{
lean_object* v_a_1126_; lean_object* v_a_1127_; lean_object* v___x_1128_; 
v_a_1126_ = lean_ctor_get(v___x_1125_, 0);
lean_inc(v_a_1126_);
v_a_1127_ = lean_ctor_get(v___x_1125_, 1);
lean_inc(v_a_1127_);
lean_dec_ref_known(v___x_1125_, 2);
v___x_1128_ = l_Lean_Fmt_fmt_x3f(v___y_1117_, v___y_1114_, v_a_1127_);
if (lean_ptr_tag(v___x_1128_) == 0)
{
if (!lean_is_scalar(v___y_1120_))
{
lean_object* v_a_1132_; lean_object* v_a_1133_; lean_object* v_val_1134_; lean_object* v___x_1136_; uint8_t v_isShared_1137_; uint8_t v_isSharedCheck_1141_; 
v_a_1132_ = lean_ctor_get(v___x_1128_, 0);
lean_inc(v_a_1132_);
v_a_1133_ = lean_ctor_get(v___x_1128_, 1);
lean_inc(v_a_1133_);
lean_dec_ref_known(v___x_1128_, 2);
v_val_1134_ = lean_ctor_get(v___y_1120_, 0);
v_isSharedCheck_1141_ = !lean_is_exclusive(v___y_1120_);
if (v_isSharedCheck_1141_ == 0)
{
v___x_1136_ = v___y_1120_;
v_isShared_1137_ = v_isSharedCheck_1141_;
goto v_resetjp_1135_;
}
else
{
lean_inc(v_val_1134_);
lean_dec(v___y_1120_);
v___x_1136_ = lean_box(0);
v_isShared_1137_ = v_isSharedCheck_1141_;
goto v_resetjp_1135_;
}
v_resetjp_1135_:
{
lean_object* v___x_1139_; 
if (v_isShared_1137_ == 0)
{
v___x_1139_ = v___x_1136_;
goto v_reusejp_1138_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v_val_1134_);
v___x_1139_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1138_;
}
v_reusejp_1138_:
{
v___y_1078_ = v_a_1123_;
v___y_1079_ = v_a_1126_;
v___y_1080_ = v___y_1114_;
v___y_1081_ = v___y_1115_;
v___y_1082_ = v___y_1118_;
v___y_1083_ = v___y_1119_;
v___y_1084_ = v_a_1133_;
v___y_1085_ = v_a_1132_;
v___y_1086_ = v___x_1139_;
goto v___jp_1077_;
}
}
}
else
{
lean_object* v_a_1129_; lean_object* v_a_1130_; lean_object* v___x_1131_; 
v_a_1129_ = lean_ctor_get(v___x_1128_, 0);
lean_inc(v_a_1129_);
v_a_1130_ = lean_ctor_get(v___x_1128_, 1);
lean_inc(v_a_1130_);
lean_dec_ref_known(v___x_1128_, 2);
v___x_1131_ = lean_box(0);
v___y_1078_ = v_a_1123_;
v___y_1079_ = v_a_1126_;
v___y_1080_ = v___y_1114_;
v___y_1081_ = v___y_1115_;
v___y_1082_ = v___y_1118_;
v___y_1083_ = v___y_1119_;
v___y_1084_ = v_a_1130_;
v___y_1085_ = v_a_1129_;
v___y_1086_ = v___x_1131_;
goto v___jp_1077_;
}
}
else
{
lean_dec(v_a_1126_);
lean_dec(v_a_1123_);
lean_dec(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
lean_dec(v___y_1115_);
return v___x_1128_;
}
}
else
{
lean_dec(v_a_1123_);
lean_dec(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
lean_dec(v___y_1117_);
lean_dec(v___y_1115_);
return v___x_1125_;
}
}
else
{
lean_dec(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
lean_dec(v___y_1117_);
lean_dec(v___y_1115_);
lean_dec(v___x_1112_);
return v___x_1122_;
}
}
v___jp_1142_:
{
size_t v_sz_1147_; size_t v___x_1148_; lean_object* v___x_1149_; 
v_sz_1147_ = lean_array_size(v_kws_1067_);
v___x_1148_ = ((size_t)0ULL);
v___x_1149_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtWithDoIdDecl_spec__0(v_sz_1147_, v___x_1148_, v_kws_1067_, v___y_1145_, v___y_1146_);
if (lean_ptr_tag(v___x_1149_) == 0)
{
lean_object* v_a_1150_; lean_object* v_a_1151_; lean_object* v___x_1152_; lean_object* v_leftArrowTk_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v_a_1150_ = lean_ctor_get(v___x_1149_, 0);
lean_inc(v_a_1150_);
v_a_1151_ = lean_ctor_get(v___x_1149_, 1);
lean_inc(v_a_1151_);
lean_dec_ref_known(v___x_1149_, 2);
v___x_1152_ = lean_unsigned_to_nat(2u);
v_leftArrowTk_1153_ = l_Lean_Syntax_getArg(v_idDecl_1069_, v___x_1152_);
v___x_1154_ = lean_unsigned_to_nat(3u);
v___x_1155_ = l_Lean_Syntax_getArg(v_idDecl_1069_, v___x_1154_);
lean_dec(v_idDecl_1069_);
if (!lean_is_scalar(v_cfg_x3f_1068_))
{
lean_object* v_val_1157_; lean_object* v___x_1159_; uint8_t v_isShared_1160_; uint8_t v_isSharedCheck_1164_; 
v_val_1157_ = lean_ctor_get(v_cfg_x3f_1068_, 0);
v_isSharedCheck_1164_ = !lean_is_exclusive(v_cfg_x3f_1068_);
if (v_isSharedCheck_1164_ == 0)
{
v___x_1159_ = v_cfg_x3f_1068_;
v_isShared_1160_ = v_isSharedCheck_1164_;
goto v_resetjp_1158_;
}
else
{
lean_inc(v_val_1157_);
lean_dec(v_cfg_x3f_1068_);
v___x_1159_ = lean_box(0);
v_isShared_1160_ = v_isSharedCheck_1164_;
goto v_resetjp_1158_;
}
v_resetjp_1158_:
{
lean_object* v___x_1162_; 
if (v_isShared_1160_ == 0)
{
v___x_1162_ = v___x_1159_;
goto v_reusejp_1161_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v_val_1157_);
v___x_1162_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1161_;
}
v_reusejp_1161_:
{
v___y_1114_ = v___y_1145_;
v___y_1115_ = v___x_1155_;
v___y_1116_ = v_a_1151_;
v___y_1117_ = v_typeAscriptionTk_x3f_1143_;
v___y_1118_ = v_a_1150_;
v___y_1119_ = v_leftArrowTk_1153_;
v___y_1120_ = v_type_x3f_1144_;
v___y_1121_ = v___x_1162_;
goto v___jp_1113_;
}
}
}
else
{
lean_object* v___x_1156_; 
v___x_1156_ = lean_box(0);
v___y_1114_ = v___y_1145_;
v___y_1115_ = v___x_1155_;
v___y_1116_ = v_a_1151_;
v___y_1117_ = v_typeAscriptionTk_x3f_1143_;
v___y_1118_ = v_a_1150_;
v___y_1119_ = v_leftArrowTk_1153_;
v___y_1120_ = v_type_x3f_1144_;
v___y_1121_ = v___x_1156_;
goto v___jp_1113_;
}
}
else
{
lean_object* v_a_1165_; lean_object* v_a_1166_; lean_object* v___x_1168_; uint8_t v_isShared_1169_; uint8_t v_isSharedCheck_1173_; 
lean_dec(v_type_x3f_1144_);
lean_dec(v_typeAscriptionTk_x3f_1143_);
lean_dec(v___x_1112_);
lean_dec(v_idDecl_1069_);
lean_dec(v_cfg_x3f_1068_);
v_a_1165_ = lean_ctor_get(v___x_1149_, 0);
v_a_1166_ = lean_ctor_get(v___x_1149_, 1);
v_isSharedCheck_1173_ = !lean_is_exclusive(v___x_1149_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_1168_ = v___x_1149_;
v_isShared_1169_ = v_isSharedCheck_1173_;
goto v_resetjp_1167_;
}
else
{
lean_inc(v_a_1166_);
lean_inc(v_a_1165_);
lean_dec(v___x_1149_);
v___x_1168_ = lean_box(0);
v_isShared_1169_ = v_isSharedCheck_1173_;
goto v_resetjp_1167_;
}
v_resetjp_1167_:
{
lean_object* v___x_1171_; 
if (v_isShared_1169_ == 0)
{
v___x_1171_ = v___x_1168_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v_a_1165_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v_a_1166_);
v___x_1171_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
return v___x_1171_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithDoIdDecl___boxed(lean_object* v_kws_1194_, lean_object* v_cfg_x3f_1195_, lean_object* v_idDecl_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_){
_start:
{
lean_object* v_res_1199_; 
v_res_1199_ = l_Lean_Fmt_fmtWithDoIdDecl(v_kws_1194_, v_cfg_x3f_1195_, v_idDecl_1196_, v_a_1197_, v_a_1198_);
lean_dec_ref(v_a_1197_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithDoPatDecl(lean_object* v_kws_1206_, lean_object* v_cfg_x3f_1207_, lean_object* v_patDecl_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_){
_start:
{
lean_object* v___y_1212_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1215_; lean_object* v___y_1216_; lean_object* v___y_1217_; lean_object* v___y_1221_; lean_object* v___y_1222_; lean_object* v___y_1223_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v___y_1226_; lean_object* v___y_1227_; lean_object* v___x_1238_; uint8_t v___x_1239_; 
v___x_1238_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoPatDecl___closed__1));
lean_inc(v_patDecl_1208_);
v___x_1239_ = l_Lean_Syntax_isOfKind(v_patDecl_1208_, v___x_1238_);
if (v___x_1239_ == 0)
{
lean_object* v___x_1240_; lean_object* v___x_1241_; 
lean_dec(v_patDecl_1208_);
lean_dec(v_cfg_x3f_1207_);
lean_dec_ref(v_kws_1206_);
v___x_1240_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1241_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1241_, 0, v___x_1240_);
lean_ctor_set(v___x_1241_, 1, v_a_1210_);
return v___x_1241_;
}
else
{
lean_object* v___x_1242_; lean_object* v_pat_1243_; lean_object* v___y_1245_; lean_object* v___y_1246_; lean_object* v___y_1247_; lean_object* v___y_1248_; lean_object* v___y_1249_; lean_object* v___y_1250_; lean_object* v___y_1251_; lean_object* v___y_1252_; lean_object* v___y_1253_; lean_object* v___y_1254_; lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___y_1287_; lean_object* v___y_1288_; lean_object* v___y_1289_; lean_object* v___y_1290_; lean_object* v___y_1291_; lean_object* v___y_1292_; lean_object* v___y_1293_; lean_object* v___y_1294_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; lean_object* v___y_1327_; lean_object* v___y_1328_; lean_object* v___y_1329_; lean_object* v___y_1330_; lean_object* v___y_1331_; lean_object* v___y_1332_; lean_object* v___y_1333_; lean_object* v___y_1334_; lean_object* v___y_1335_; lean_object* v___y_1336_; lean_object* v___x_1341_; lean_object* v___y_1343_; lean_object* v___y_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; lean_object* v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1362_; lean_object* v___y_1363_; lean_object* v___y_1364_; lean_object* v___y_1365_; lean_object* v___y_1366_; lean_object* v_pipeTk_x3f_1367_; lean_object* v_elseSeq_x3f_1368_; lean_object* v_body_x3f_1369_; lean_object* v___y_1370_; lean_object* v___y_1371_; lean_object* v___y_1377_; lean_object* v___y_1378_; lean_object* v___y_1379_; lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; lean_object* v_body_x3f_1384_; lean_object* v___y_1385_; lean_object* v___y_1386_; lean_object* v_typeAscriptionTk_x3f_1391_; lean_object* v_type_x3f_1392_; lean_object* v___y_1393_; lean_object* v___y_1394_; lean_object* v___x_1423_; uint8_t v___x_1424_; 
v___x_1242_ = lean_unsigned_to_nat(0u);
v_pat_1243_ = l_Lean_Syntax_getArg(v_patDecl_1208_, v___x_1242_);
v___x_1341_ = lean_unsigned_to_nat(1u);
v___x_1423_ = l_Lean_Syntax_getArg(v_patDecl_1208_, v___x_1341_);
v___x_1424_ = l_Lean_Syntax_isNone(v___x_1423_);
if (v___x_1424_ == 0)
{
uint8_t v___x_1425_; 
lean_inc(v___x_1423_);
v___x_1425_ = l_Lean_Syntax_matchesNull(v___x_1423_, v___x_1341_);
if (v___x_1425_ == 0)
{
lean_object* v___x_1426_; lean_object* v___x_1427_; 
lean_dec(v___x_1423_);
lean_dec(v_pat_1243_);
lean_dec(v_patDecl_1208_);
lean_dec(v_cfg_x3f_1207_);
lean_dec_ref(v_kws_1206_);
v___x_1426_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1427_, 0, v___x_1426_);
lean_ctor_set(v___x_1427_, 1, v_a_1210_);
return v___x_1427_;
}
else
{
lean_object* v___x_1428_; lean_object* v___x_1429_; uint8_t v___x_1430_; 
v___x_1428_ = l_Lean_Syntax_getArg(v___x_1423_, v___x_1242_);
lean_dec(v___x_1423_);
v___x_1429_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__6));
lean_inc(v___x_1428_);
v___x_1430_ = l_Lean_Syntax_isOfKind(v___x_1428_, v___x_1429_);
if (v___x_1430_ == 0)
{
lean_object* v___x_1431_; lean_object* v___x_1432_; 
lean_dec(v___x_1428_);
lean_dec(v_pat_1243_);
lean_dec(v_patDecl_1208_);
lean_dec(v_cfg_x3f_1207_);
lean_dec_ref(v_kws_1206_);
v___x_1431_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1432_, 0, v___x_1431_);
lean_ctor_set(v___x_1432_, 1, v_a_1210_);
return v___x_1432_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_1433_; lean_object* v_type_x3f_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
v_typeAscriptionTk_x3f_1433_ = l_Lean_Syntax_getArg(v___x_1428_, v___x_1242_);
v_type_x3f_1434_ = l_Lean_Syntax_getArg(v___x_1428_, v___x_1341_);
lean_dec(v___x_1428_);
v___x_1435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1435_, 0, v_typeAscriptionTk_x3f_1433_);
v___x_1436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1436_, 0, v_type_x3f_1434_);
v_typeAscriptionTk_x3f_1391_ = v___x_1435_;
v_type_x3f_1392_ = v___x_1436_;
v___y_1393_ = v_a_1209_;
v___y_1394_ = v_a_1210_;
goto v___jp_1390_;
}
}
}
else
{
lean_object* v___x_1437_; 
lean_dec(v___x_1423_);
v___x_1437_ = lean_box(0);
v_typeAscriptionTk_x3f_1391_ = v___x_1437_;
v_type_x3f_1392_ = v___x_1437_;
v___y_1393_ = v_a_1209_;
v___y_1394_ = v_a_1210_;
goto v___jp_1390_;
}
v___jp_1244_:
{
lean_object* v___x_1257_; 
v___x_1257_ = l_Lean_Fmt_fmt_x3f(v___y_1256_, v___y_1253_, v___y_1249_);
if (lean_ptr_tag(v___x_1257_) == 0)
{
lean_object* v_a_1258_; lean_object* v_a_1259_; lean_object* v___x_1260_; 
v_a_1258_ = lean_ctor_get(v___x_1257_, 0);
lean_inc(v_a_1258_);
v_a_1259_ = lean_ctor_get(v___x_1257_, 1);
lean_inc(v_a_1259_);
lean_dec_ref_known(v___x_1257_, 2);
v___x_1260_ = l_Lean_Fmt_fmtPatSignature(v_pat_1243_, v___y_1248_, v___y_1254_, v___y_1253_, v_a_1259_);
if (lean_ptr_tag(v___x_1260_) == 0)
{
lean_object* v_a_1261_; lean_object* v_a_1262_; lean_object* v___x_1263_; 
v_a_1261_ = lean_ctor_get(v___x_1260_, 0);
lean_inc(v_a_1261_);
v_a_1262_ = lean_ctor_get(v___x_1260_, 1);
lean_inc(v_a_1262_);
lean_dec_ref_known(v___x_1260_, 2);
v___x_1263_ = l_Lean_Fmt_fmt(v___y_1247_, v___y_1253_, v_a_1262_);
if (lean_ptr_tag(v___x_1263_) == 0)
{
lean_object* v_a_1264_; lean_object* v_a_1265_; lean_object* v___x_1266_; 
v_a_1264_ = lean_ctor_get(v___x_1263_, 0);
lean_inc(v_a_1264_);
v_a_1265_ = lean_ctor_get(v___x_1263_, 1);
lean_inc(v_a_1265_);
lean_dec_ref_known(v___x_1263_, 2);
v___x_1266_ = l_Lean_Fmt_fmt(v___y_1252_, v___y_1253_, v_a_1265_);
if (lean_ptr_tag(v___x_1266_) == 0)
{
lean_object* v_a_1267_; lean_object* v_a_1268_; lean_object* v___x_1269_; uint8_t v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; 
v_a_1267_ = lean_ctor_get(v___x_1266_, 0);
lean_inc(v_a_1267_);
v_a_1268_ = lean_ctor_get(v___x_1266_, 1);
lean_inc(v_a_1268_);
lean_dec_ref_known(v___x_1266_, 2);
v___x_1269_ = l_Lean_Fmt_Layouts_spacedAtomic(v___y_1255_);
lean_dec_ref(v___y_1255_);
v___x_1270_ = 0;
v___x_1271_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1261_, v_a_1264_, v_a_1267_, v___x_1270_);
v___x_1272_ = l_Lean_Fmt_Layouts_letDecl(v___x_1269_, v_a_1258_, v___x_1271_, v___x_1270_);
if (!lean_is_scalar(v___y_1245_))
{
lean_object* v_val_1274_; lean_object* v___x_1276_; uint8_t v_isShared_1277_; uint8_t v_isSharedCheck_1281_; 
v_val_1274_ = lean_ctor_get(v___y_1245_, 0);
v_isSharedCheck_1281_ = !lean_is_exclusive(v___y_1245_);
if (v_isSharedCheck_1281_ == 0)
{
v___x_1276_ = v___y_1245_;
v_isShared_1277_ = v_isSharedCheck_1281_;
goto v_resetjp_1275_;
}
else
{
lean_inc(v_val_1274_);
lean_dec(v___y_1245_);
v___x_1276_ = lean_box(0);
v_isShared_1277_ = v_isSharedCheck_1281_;
goto v_resetjp_1275_;
}
v_resetjp_1275_:
{
lean_object* v___x_1279_; 
if (v_isShared_1277_ == 0)
{
v___x_1279_ = v___x_1276_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v_val_1274_);
v___x_1279_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
v___y_1221_ = v_a_1268_;
v___y_1222_ = v___y_1246_;
v___y_1223_ = v___y_1250_;
v___y_1224_ = v___y_1251_;
v___y_1225_ = v___x_1272_;
v___y_1226_ = v___y_1253_;
v___y_1227_ = v___x_1279_;
goto v___jp_1220_;
}
}
}
else
{
lean_object* v___x_1273_; 
v___x_1273_ = lean_box(0);
v___y_1221_ = v_a_1268_;
v___y_1222_ = v___y_1246_;
v___y_1223_ = v___y_1250_;
v___y_1224_ = v___y_1251_;
v___y_1225_ = v___x_1272_;
v___y_1226_ = v___y_1253_;
v___y_1227_ = v___x_1273_;
goto v___jp_1220_;
}
}
else
{
lean_dec(v_a_1264_);
lean_dec(v_a_1261_);
lean_dec(v_a_1258_);
lean_dec_ref(v___y_1255_);
lean_dec(v___y_1251_);
lean_dec(v___y_1250_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
return v___x_1266_;
}
}
else
{
lean_dec(v_a_1261_);
lean_dec(v_a_1258_);
lean_dec_ref(v___y_1255_);
lean_dec(v___y_1252_);
lean_dec(v___y_1251_);
lean_dec(v___y_1250_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
return v___x_1263_;
}
}
else
{
lean_dec(v_a_1258_);
lean_dec_ref(v___y_1255_);
lean_dec(v___y_1252_);
lean_dec(v___y_1251_);
lean_dec(v___y_1250_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
return v___x_1260_;
}
}
else
{
lean_dec_ref(v___y_1255_);
lean_dec(v___y_1254_);
lean_dec(v___y_1252_);
lean_dec(v___y_1251_);
lean_dec(v___y_1250_);
lean_dec(v___y_1248_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
lean_dec(v_pat_1243_);
return v___x_1257_;
}
}
v___jp_1282_:
{
size_t v_sz_1295_; size_t v___x_1296_; lean_object* v___x_1297_; 
v_sz_1295_ = lean_array_size(v_kws_1206_);
v___x_1296_ = ((size_t)0ULL);
v___x_1297_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtWithDoIdDecl_spec__0(v_sz_1295_, v___x_1296_, v_kws_1206_, v___y_1290_, v___y_1293_);
if (lean_ptr_tag(v___x_1297_) == 0)
{
lean_object* v_a_1298_; lean_object* v_a_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v_declComponents_1304_; 
v_a_1298_ = lean_ctor_get(v___x_1297_, 0);
lean_inc(v_a_1298_);
v_a_1299_ = lean_ctor_get(v___x_1297_, 1);
lean_inc(v_a_1299_);
lean_dec_ref_known(v___x_1297_, 2);
v___x_1300_ = l_Array_append___redArg(v___y_1292_, v___y_1294_);
lean_dec_ref(v___y_1294_);
v___x_1301_ = lean_mk_empty_array_with_capacity(v___y_1288_);
lean_inc(v___y_1285_);
v___x_1302_ = lean_array_push(v___x_1301_, v___y_1285_);
lean_inc(v___y_1289_);
v___x_1303_ = lean_array_push(v___x_1302_, v___y_1289_);
v_declComponents_1304_ = l_Array_append___redArg(v___x_1300_, v___x_1303_);
lean_dec_ref(v___x_1303_);
if (!lean_is_scalar(v_cfg_x3f_1207_))
{
lean_object* v_val_1306_; lean_object* v___x_1308_; uint8_t v_isShared_1309_; uint8_t v_isSharedCheck_1313_; 
v_val_1306_ = lean_ctor_get(v_cfg_x3f_1207_, 0);
v_isSharedCheck_1313_ = !lean_is_exclusive(v_cfg_x3f_1207_);
if (v_isSharedCheck_1313_ == 0)
{
v___x_1308_ = v_cfg_x3f_1207_;
v_isShared_1309_ = v_isSharedCheck_1313_;
goto v_resetjp_1307_;
}
else
{
lean_inc(v_val_1306_);
lean_dec(v_cfg_x3f_1207_);
v___x_1308_ = lean_box(0);
v_isShared_1309_ = v_isSharedCheck_1313_;
goto v_resetjp_1307_;
}
v_resetjp_1307_:
{
lean_object* v___x_1311_; 
if (v_isShared_1309_ == 0)
{
v___x_1311_ = v___x_1308_;
goto v_reusejp_1310_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v_val_1306_);
v___x_1311_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1310_;
}
v_reusejp_1310_:
{
v___y_1245_ = v___y_1283_;
v___y_1246_ = v_declComponents_1304_;
v___y_1247_ = v___y_1285_;
v___y_1248_ = v___y_1284_;
v___y_1249_ = v_a_1299_;
v___y_1250_ = v___y_1286_;
v___y_1251_ = v___y_1287_;
v___y_1252_ = v___y_1289_;
v___y_1253_ = v___y_1290_;
v___y_1254_ = v___y_1291_;
v___y_1255_ = v_a_1298_;
v___y_1256_ = v___x_1311_;
goto v___jp_1244_;
}
}
}
else
{
lean_object* v___x_1305_; 
v___x_1305_ = lean_box(0);
v___y_1245_ = v___y_1283_;
v___y_1246_ = v_declComponents_1304_;
v___y_1247_ = v___y_1285_;
v___y_1248_ = v___y_1284_;
v___y_1249_ = v_a_1299_;
v___y_1250_ = v___y_1286_;
v___y_1251_ = v___y_1287_;
v___y_1252_ = v___y_1289_;
v___y_1253_ = v___y_1290_;
v___y_1254_ = v___y_1291_;
v___y_1255_ = v_a_1298_;
v___y_1256_ = v___x_1305_;
goto v___jp_1244_;
}
}
else
{
lean_object* v_a_1314_; lean_object* v_a_1315_; lean_object* v___x_1317_; uint8_t v_isShared_1318_; uint8_t v_isSharedCheck_1322_; 
lean_dec_ref(v___y_1294_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec(v___y_1289_);
lean_dec(v___y_1287_);
lean_dec(v___y_1286_);
lean_dec(v___y_1285_);
lean_dec(v___y_1284_);
lean_dec(v___y_1283_);
lean_dec(v_pat_1243_);
lean_dec(v_cfg_x3f_1207_);
v_a_1314_ = lean_ctor_get(v___x_1297_, 0);
v_a_1315_ = lean_ctor_get(v___x_1297_, 1);
v_isSharedCheck_1322_ = !lean_is_exclusive(v___x_1297_);
if (v_isSharedCheck_1322_ == 0)
{
v___x_1317_ = v___x_1297_;
v_isShared_1318_ = v_isSharedCheck_1322_;
goto v_resetjp_1316_;
}
else
{
lean_inc(v_a_1315_);
lean_inc(v_a_1314_);
lean_dec(v___x_1297_);
v___x_1317_ = lean_box(0);
v_isShared_1318_ = v_isSharedCheck_1322_;
goto v_resetjp_1316_;
}
v_resetjp_1316_:
{
lean_object* v___x_1320_; 
if (v_isShared_1318_ == 0)
{
v___x_1320_ = v___x_1317_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v_a_1314_);
lean_ctor_set(v_reuseFailAlloc_1321_, 1, v_a_1315_);
v___x_1320_ = v_reuseFailAlloc_1321_;
goto v_reusejp_1319_;
}
v_reusejp_1319_:
{
return v___x_1320_;
}
}
}
}
v___jp_1323_:
{
lean_object* v___x_1337_; 
v___x_1337_ = l_Array_append___redArg(v___y_1329_, v___y_1336_);
lean_dec_ref(v___y_1336_);
if (!lean_is_scalar(v___y_1334_))
{
lean_object* v_val_1339_; lean_object* v___x_1340_; 
v_val_1339_ = lean_ctor_get(v___y_1334_, 0);
lean_inc(v_val_1339_);
v___x_1340_ = lean_array_push(v___y_1328_, v_val_1339_);
v___y_1283_ = v___y_1324_;
v___y_1284_ = v___y_1326_;
v___y_1285_ = v___y_1325_;
v___y_1286_ = v___y_1327_;
v___y_1287_ = v___y_1331_;
v___y_1288_ = v___y_1330_;
v___y_1289_ = v___y_1333_;
v___y_1290_ = v___y_1332_;
v___y_1291_ = v___y_1334_;
v___y_1292_ = v___x_1337_;
v___y_1293_ = v___y_1335_;
v___y_1294_ = v___x_1340_;
goto v___jp_1282_;
}
else
{
lean_object* v___x_1338_; 
lean_dec_ref(v___y_1328_);
v___x_1338_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElseLike___closed__0));
v___y_1283_ = v___y_1324_;
v___y_1284_ = v___y_1326_;
v___y_1285_ = v___y_1325_;
v___y_1286_ = v___y_1327_;
v___y_1287_ = v___y_1331_;
v___y_1288_ = v___y_1330_;
v___y_1289_ = v___y_1333_;
v___y_1290_ = v___y_1332_;
v___y_1291_ = v___y_1334_;
v___y_1292_ = v___x_1337_;
v___y_1293_ = v___y_1335_;
v___y_1294_ = v___x_1338_;
goto v___jp_1282_;
}
}
v___jp_1342_:
{
lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
lean_inc_ref(v_kws_1206_);
v___x_1354_ = l_Array_append___redArg(v_kws_1206_, v___y_1353_);
lean_dec_ref(v___y_1353_);
v___x_1355_ = lean_mk_empty_array_with_capacity(v___x_1341_);
lean_inc(v_pat_1243_);
lean_inc_ref(v___x_1355_);
v___x_1356_ = lean_array_push(v___x_1355_, v_pat_1243_);
v___x_1357_ = l_Array_append___redArg(v___x_1354_, v___x_1356_);
lean_dec_ref(v___x_1356_);
if (!lean_is_scalar(v___y_1344_))
{
lean_object* v_val_1359_; lean_object* v___x_1360_; 
v_val_1359_ = lean_ctor_get(v___y_1344_, 0);
lean_inc(v_val_1359_);
lean_inc_ref(v___x_1355_);
v___x_1360_ = lean_array_push(v___x_1355_, v_val_1359_);
v___y_1324_ = v___y_1343_;
v___y_1325_ = v___y_1345_;
v___y_1326_ = v___y_1344_;
v___y_1327_ = v___y_1346_;
v___y_1328_ = v___x_1355_;
v___y_1329_ = v___x_1357_;
v___y_1330_ = v___y_1348_;
v___y_1331_ = v___y_1347_;
v___y_1332_ = v___y_1350_;
v___y_1333_ = v___y_1349_;
v___y_1334_ = v___y_1351_;
v___y_1335_ = v___y_1352_;
v___y_1336_ = v___x_1360_;
goto v___jp_1323_;
}
else
{
lean_object* v___x_1358_; 
v___x_1358_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElseLike___closed__0));
v___y_1324_ = v___y_1343_;
v___y_1325_ = v___y_1345_;
v___y_1326_ = v___y_1344_;
v___y_1327_ = v___y_1346_;
v___y_1328_ = v___x_1355_;
v___y_1329_ = v___x_1357_;
v___y_1330_ = v___y_1348_;
v___y_1331_ = v___y_1347_;
v___y_1332_ = v___y_1350_;
v___y_1333_ = v___y_1349_;
v___y_1334_ = v___y_1351_;
v___y_1335_ = v___y_1352_;
v___y_1336_ = v___x_1358_;
goto v___jp_1323_;
}
}
v___jp_1361_:
{
if (!lean_is_scalar(v_cfg_x3f_1207_))
{
lean_object* v_val_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; 
v_val_1373_ = lean_ctor_get(v_cfg_x3f_1207_, 0);
v___x_1374_ = lean_mk_empty_array_with_capacity(v___x_1341_);
lean_inc(v_val_1373_);
v___x_1375_ = lean_array_push(v___x_1374_, v_val_1373_);
v___y_1343_ = v_elseSeq_x3f_1368_;
v___y_1344_ = v___y_1363_;
v___y_1345_ = v___y_1362_;
v___y_1346_ = v_pipeTk_x3f_1367_;
v___y_1347_ = v_body_x3f_1369_;
v___y_1348_ = v___y_1364_;
v___y_1349_ = v___y_1365_;
v___y_1350_ = v___y_1370_;
v___y_1351_ = v___y_1366_;
v___y_1352_ = v___y_1371_;
v___y_1353_ = v___x_1375_;
goto v___jp_1342_;
}
else
{
lean_object* v___x_1372_; 
v___x_1372_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElseLike___closed__0));
v___y_1343_ = v_elseSeq_x3f_1368_;
v___y_1344_ = v___y_1363_;
v___y_1345_ = v___y_1362_;
v___y_1346_ = v_pipeTk_x3f_1367_;
v___y_1347_ = v_body_x3f_1369_;
v___y_1348_ = v___y_1364_;
v___y_1349_ = v___y_1365_;
v___y_1350_ = v___y_1370_;
v___y_1351_ = v___y_1366_;
v___y_1352_ = v___y_1371_;
v___y_1353_ = v___x_1372_;
goto v___jp_1342_;
}
}
v___jp_1376_:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; 
v___x_1387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1387_, 0, v___y_1380_);
v___x_1388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1388_, 0, v___y_1379_);
v___x_1389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1389_, 0, v_body_x3f_1384_);
v___y_1362_ = v___y_1378_;
v___y_1363_ = v___y_1377_;
v___y_1364_ = v___y_1381_;
v___y_1365_ = v___y_1382_;
v___y_1366_ = v___y_1383_;
v_pipeTk_x3f_1367_ = v___x_1387_;
v_elseSeq_x3f_1368_ = v___x_1388_;
v_body_x3f_1369_ = v___x_1389_;
v___y_1370_ = v___y_1385_;
v___y_1371_ = v___y_1386_;
goto v___jp_1361_;
}
v___jp_1390_:
{
lean_object* v___x_1395_; lean_object* v_leftArrowTk_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; uint8_t v___x_1401_; 
v___x_1395_ = lean_unsigned_to_nat(2u);
v_leftArrowTk_1396_ = l_Lean_Syntax_getArg(v_patDecl_1208_, v___x_1395_);
v___x_1397_ = lean_unsigned_to_nat(3u);
v___x_1398_ = l_Lean_Syntax_getArg(v_patDecl_1208_, v___x_1397_);
v___x_1399_ = lean_unsigned_to_nat(4u);
v___x_1400_ = l_Lean_Syntax_getArg(v_patDecl_1208_, v___x_1399_);
lean_dec(v_patDecl_1208_);
v___x_1401_ = l_Lean_Syntax_isNone(v___x_1400_);
if (v___x_1401_ == 0)
{
uint8_t v___x_1402_; 
lean_inc(v___x_1400_);
v___x_1402_ = l_Lean_Syntax_matchesNull(v___x_1400_, v___x_1397_);
if (v___x_1402_ == 0)
{
lean_object* v___x_1403_; lean_object* v___x_1404_; 
lean_dec(v___x_1400_);
lean_dec(v___x_1398_);
lean_dec(v_leftArrowTk_1396_);
lean_dec(v_type_x3f_1392_);
lean_dec(v_typeAscriptionTk_x3f_1391_);
lean_dec(v_pat_1243_);
lean_dec(v_cfg_x3f_1207_);
lean_dec_ref(v_kws_1206_);
v___x_1403_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1403_);
lean_ctor_set(v___x_1404_, 1, v___y_1394_);
return v___x_1404_;
}
else
{
lean_object* v_elseSeq_x3f_1405_; lean_object* v___x_1406_; uint8_t v___x_1407_; 
v_elseSeq_x3f_1405_ = l_Lean_Syntax_getArg(v___x_1400_, v___x_1341_);
v___x_1406_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqIndent___closed__1));
lean_inc(v_elseSeq_x3f_1405_);
v___x_1407_ = l_Lean_Syntax_isOfKind(v_elseSeq_x3f_1405_, v___x_1406_);
if (v___x_1407_ == 0)
{
lean_object* v___x_1408_; lean_object* v___x_1409_; 
lean_dec(v_elseSeq_x3f_1405_);
lean_dec(v___x_1400_);
lean_dec(v___x_1398_);
lean_dec(v_leftArrowTk_1396_);
lean_dec(v_type_x3f_1392_);
lean_dec(v_typeAscriptionTk_x3f_1391_);
lean_dec(v_pat_1243_);
lean_dec(v_cfg_x3f_1207_);
lean_dec_ref(v_kws_1206_);
v___x_1408_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1409_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1409_, 0, v___x_1408_);
lean_ctor_set(v___x_1409_, 1, v___y_1394_);
return v___x_1409_;
}
else
{
lean_object* v_pipeTk_x3f_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
v_pipeTk_x3f_1410_ = l_Lean_Syntax_getArg(v___x_1400_, v___x_1242_);
v___x_1411_ = l_Lean_Syntax_getArg(v___x_1400_, v___x_1395_);
lean_dec(v___x_1400_);
v___x_1412_ = l_Lean_Syntax_isNone(v___x_1411_);
if (v___x_1412_ == 0)
{
uint8_t v___x_1413_; 
lean_inc(v___x_1411_);
v___x_1413_ = l_Lean_Syntax_matchesNull(v___x_1411_, v___x_1341_);
if (v___x_1413_ == 0)
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
lean_dec(v___x_1411_);
lean_dec(v_pipeTk_x3f_1410_);
lean_dec(v_elseSeq_x3f_1405_);
lean_dec(v___x_1398_);
lean_dec(v_leftArrowTk_1396_);
lean_dec(v_type_x3f_1392_);
lean_dec(v_typeAscriptionTk_x3f_1391_);
lean_dec(v_pat_1243_);
lean_dec(v_cfg_x3f_1207_);
lean_dec_ref(v_kws_1206_);
v___x_1414_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1415_, 0, v___x_1414_);
lean_ctor_set(v___x_1415_, 1, v___y_1394_);
return v___x_1415_;
}
else
{
lean_object* v_body_x3f_1416_; uint8_t v___x_1417_; 
v_body_x3f_1416_ = l_Lean_Syntax_getArg(v___x_1411_, v___x_1242_);
lean_dec(v___x_1411_);
lean_inc(v_body_x3f_1416_);
v___x_1417_ = l_Lean_Syntax_isOfKind(v_body_x3f_1416_, v___x_1406_);
if (v___x_1417_ == 0)
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
lean_dec(v_body_x3f_1416_);
lean_dec(v_pipeTk_x3f_1410_);
lean_dec(v_elseSeq_x3f_1405_);
lean_dec(v___x_1398_);
lean_dec(v_leftArrowTk_1396_);
lean_dec(v_type_x3f_1392_);
lean_dec(v_typeAscriptionTk_x3f_1391_);
lean_dec(v_pat_1243_);
lean_dec(v_cfg_x3f_1207_);
lean_dec_ref(v_kws_1206_);
v___x_1418_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1419_, 0, v___x_1418_);
lean_ctor_set(v___x_1419_, 1, v___y_1394_);
return v___x_1419_;
}
else
{
lean_object* v___x_1420_; 
v___x_1420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1420_, 0, v_body_x3f_1416_);
v___y_1377_ = v_typeAscriptionTk_x3f_1391_;
v___y_1378_ = v_leftArrowTk_1396_;
v___y_1379_ = v_elseSeq_x3f_1405_;
v___y_1380_ = v_pipeTk_x3f_1410_;
v___y_1381_ = v___x_1395_;
v___y_1382_ = v___x_1398_;
v___y_1383_ = v_type_x3f_1392_;
v_body_x3f_1384_ = v___x_1420_;
v___y_1385_ = v___y_1393_;
v___y_1386_ = v___y_1394_;
goto v___jp_1376_;
}
}
}
else
{
lean_object* v___x_1421_; 
lean_dec(v___x_1411_);
v___x_1421_ = lean_box(0);
v___y_1377_ = v_typeAscriptionTk_x3f_1391_;
v___y_1378_ = v_leftArrowTk_1396_;
v___y_1379_ = v_elseSeq_x3f_1405_;
v___y_1380_ = v_pipeTk_x3f_1410_;
v___y_1381_ = v___x_1395_;
v___y_1382_ = v___x_1398_;
v___y_1383_ = v_type_x3f_1392_;
v_body_x3f_1384_ = v___x_1421_;
v___y_1385_ = v___y_1393_;
v___y_1386_ = v___y_1394_;
goto v___jp_1376_;
}
}
}
}
else
{
lean_object* v___x_1422_; 
lean_dec(v___x_1400_);
v___x_1422_ = lean_box(0);
v___y_1362_ = v_leftArrowTk_1396_;
v___y_1363_ = v_typeAscriptionTk_x3f_1391_;
v___y_1364_ = v___x_1395_;
v___y_1365_ = v___x_1398_;
v___y_1366_ = v_type_x3f_1392_;
v_pipeTk_x3f_1367_ = v___x_1422_;
v_elseSeq_x3f_1368_ = v___x_1422_;
v_body_x3f_1369_ = v___x_1422_;
v___y_1370_ = v___y_1393_;
v___y_1371_ = v___y_1394_;
goto v___jp_1361_;
}
}
}
v___jp_1211_:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1218_ = lean_box(0);
v___x_1219_ = l_Lean_Fmt_fmtDoLetElseLike(v___y_1216_, v___y_1213_, v___y_1214_, v___y_1217_, v___x_1218_, v___y_1215_, v___y_1212_);
return v___x_1219_;
}
v___jp_1220_:
{
if (!lean_is_scalar(v___y_1224_))
{
lean_object* v_val_1228_; 
v_val_1228_ = lean_ctor_get(v___y_1224_, 0);
lean_inc(v_val_1228_);
lean_dec_ref_known(v___y_1224_, 1);
if (!lean_is_scalar(v_val_1228_))
{
lean_object* v_val_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1237_; 
v_val_1229_ = lean_ctor_get(v_val_1228_, 0);
v_isSharedCheck_1237_ = !lean_is_exclusive(v_val_1228_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1231_ = v_val_1228_;
v_isShared_1232_ = v_isSharedCheck_1237_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_val_1229_);
lean_dec(v_val_1228_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1237_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v___x_1234_; 
if (v_isShared_1232_ == 0)
{
v___x_1234_ = v___x_1231_;
goto v_reusejp_1233_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v_val_1229_);
v___x_1234_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1233_;
}
v_reusejp_1233_:
{
lean_object* v___x_1235_; 
v___x_1235_ = l_Lean_Fmt_fmtDoLetElseLike(v___y_1225_, v___y_1222_, v___y_1223_, v___y_1227_, v___x_1234_, v___y_1226_, v___y_1221_);
return v___x_1235_;
}
}
}
else
{
v___y_1212_ = v___y_1221_;
v___y_1213_ = v___y_1222_;
v___y_1214_ = v___y_1223_;
v___y_1215_ = v___y_1226_;
v___y_1216_ = v___y_1225_;
v___y_1217_ = v___y_1227_;
goto v___jp_1211_;
}
}
else
{
v___y_1212_ = v___y_1221_;
v___y_1213_ = v___y_1222_;
v___y_1214_ = v___y_1223_;
v___y_1215_ = v___y_1226_;
v___y_1216_ = v___y_1225_;
v___y_1217_ = v___y_1227_;
goto v___jp_1211_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithDoPatDecl___boxed(lean_object* v_kws_1438_, lean_object* v_cfg_x3f_1439_, lean_object* v_patDecl_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_){
_start:
{
lean_object* v_res_1443_; 
v_res_1443_ = l_Lean_Fmt_fmtWithDoPatDecl(v_kws_1438_, v_cfg_x3f_1439_, v_patDecl_1440_, v_a_1441_, v_a_1442_);
lean_dec_ref(v_a_1441_);
return v_res_1443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetArrow(lean_object* v_x_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_){
_start:
{
lean_object* v___y_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___y_1457_; lean_object* v___y_1458_; lean_object* v___y_1459_; lean_object* v___y_1464_; lean_object* v___y_1465_; lean_object* v___y_1466_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v___x_1473_; uint8_t v___x_1474_; 
v___x_1473_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetArrow___closed__1));
lean_inc(v_x_1450_);
v___x_1474_ = l_Lean_Syntax_isOfKind(v_x_1450_, v___x_1473_);
if (v___x_1474_ == 0)
{
lean_object* v___x_1475_; lean_object* v___x_1476_; 
lean_dec(v_x_1450_);
v___x_1475_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1476_, 0, v___x_1475_);
lean_ctor_set(v___x_1476_, 1, v_a_1452_);
return v___x_1476_;
}
else
{
lean_object* v___x_1477_; lean_object* v_letTk_1478_; lean_object* v_mutTk_x3f_1480_; lean_object* v___y_1481_; lean_object* v___y_1482_; lean_object* v___x_1509_; lean_object* v___x_1510_; uint8_t v___x_1511_; 
v___x_1477_ = lean_unsigned_to_nat(0u);
v_letTk_1478_ = l_Lean_Syntax_getArg(v_x_1450_, v___x_1477_);
v___x_1509_ = lean_unsigned_to_nat(1u);
v___x_1510_ = l_Lean_Syntax_getArg(v_x_1450_, v___x_1509_);
v___x_1511_ = l_Lean_Syntax_isNone(v___x_1510_);
if (v___x_1511_ == 0)
{
uint8_t v___x_1512_; 
lean_inc(v___x_1510_);
v___x_1512_ = l_Lean_Syntax_matchesNull(v___x_1510_, v___x_1509_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; lean_object* v___x_1514_; 
lean_dec(v___x_1510_);
lean_dec(v_letTk_1478_);
lean_dec(v_x_1450_);
v___x_1513_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1514_, 0, v___x_1513_);
lean_ctor_set(v___x_1514_, 1, v_a_1452_);
return v___x_1514_;
}
else
{
lean_object* v_mutTk_x3f_1515_; lean_object* v___x_1516_; 
v_mutTk_x3f_1515_ = l_Lean_Syntax_getArg(v___x_1510_, v___x_1477_);
lean_dec(v___x_1510_);
v___x_1516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1516_, 0, v_mutTk_x3f_1515_);
v_mutTk_x3f_1480_ = v___x_1516_;
v___y_1481_ = v_a_1451_;
v___y_1482_ = v_a_1452_;
goto v___jp_1479_;
}
}
else
{
lean_object* v___x_1517_; 
lean_dec(v___x_1510_);
v___x_1517_ = lean_box(0);
v_mutTk_x3f_1480_ = v___x_1517_;
v___y_1481_ = v_a_1451_;
v___y_1482_ = v_a_1452_;
goto v___jp_1479_;
}
v___jp_1479_:
{
lean_object* v___x_1483_; lean_object* v_cfg_1484_; lean_object* v___x_1485_; uint8_t v___x_1486_; 
v___x_1483_ = lean_unsigned_to_nat(2u);
v_cfg_1484_ = l_Lean_Syntax_getArg(v_x_1450_, v___x_1483_);
v___x_1485_ = ((lean_object*)(l_Lean_Fmt_fmtDoLet___closed__3));
lean_inc(v_cfg_1484_);
v___x_1486_ = l_Lean_Syntax_isOfKind(v_cfg_1484_, v___x_1485_);
if (v___x_1486_ == 0)
{
lean_object* v___x_1487_; lean_object* v___x_1488_; 
lean_dec(v_cfg_1484_);
lean_dec(v_mutTk_x3f_1480_);
lean_dec(v_letTk_1478_);
lean_dec(v_x_1450_);
v___x_1487_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1488_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1488_, 0, v___x_1487_);
lean_ctor_set(v___x_1488_, 1, v___y_1482_);
return v___x_1488_;
}
else
{
lean_object* v___x_1489_; lean_object* v_decl_1490_; lean_object* v___x_1491_; uint8_t v___x_1492_; 
v___x_1489_ = lean_unsigned_to_nat(3u);
v_decl_1490_ = l_Lean_Syntax_getArg(v_x_1450_, v___x_1489_);
lean_dec(v_x_1450_);
v___x_1491_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__1));
lean_inc(v_decl_1490_);
v___x_1492_ = l_Lean_Syntax_isOfKind(v_decl_1490_, v___x_1491_);
if (v___x_1492_ == 0)
{
lean_object* v___x_1493_; uint8_t v___x_1494_; 
v___x_1493_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoPatDecl___closed__1));
lean_inc(v_decl_1490_);
v___x_1494_ = l_Lean_Syntax_isOfKind(v_decl_1490_, v___x_1493_);
if (v___x_1494_ == 0)
{
lean_object* v___x_1495_; lean_object* v___x_1496_; 
lean_dec(v_decl_1490_);
lean_dec(v_cfg_1484_);
lean_dec(v_mutTk_x3f_1480_);
lean_dec(v_letTk_1478_);
v___x_1495_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1496_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1495_);
lean_ctor_set(v___x_1496_, 1, v___y_1482_);
return v___x_1496_;
}
else
{
lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; 
v___x_1497_ = lean_unsigned_to_nat(1u);
v___x_1498_ = lean_mk_empty_array_with_capacity(v___x_1497_);
lean_inc_ref(v___x_1498_);
v___x_1499_ = lean_array_push(v___x_1498_, v_letTk_1478_);
if (!lean_is_scalar(v_mutTk_x3f_1480_))
{
lean_object* v_val_1501_; lean_object* v___x_1502_; 
v_val_1501_ = lean_ctor_get(v_mutTk_x3f_1480_, 0);
lean_inc(v_val_1501_);
lean_dec_ref_known(v_mutTk_x3f_1480_, 1);
v___x_1502_ = lean_array_push(v___x_1498_, v_val_1501_);
v___y_1454_ = v_decl_1490_;
v___y_1455_ = v_cfg_1484_;
v___y_1456_ = v___y_1482_;
v___y_1457_ = v___x_1499_;
v___y_1458_ = v___y_1481_;
v___y_1459_ = v___x_1502_;
goto v___jp_1453_;
}
else
{
lean_object* v___x_1500_; 
lean_dec_ref(v___x_1498_);
v___x_1500_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElseLike___closed__0));
v___y_1454_ = v_decl_1490_;
v___y_1455_ = v_cfg_1484_;
v___y_1456_ = v___y_1482_;
v___y_1457_ = v___x_1499_;
v___y_1458_ = v___y_1481_;
v___y_1459_ = v___x_1500_;
goto v___jp_1453_;
}
}
}
else
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; 
v___x_1503_ = lean_unsigned_to_nat(1u);
v___x_1504_ = lean_mk_empty_array_with_capacity(v___x_1503_);
lean_inc_ref(v___x_1504_);
v___x_1505_ = lean_array_push(v___x_1504_, v_letTk_1478_);
if (!lean_is_scalar(v_mutTk_x3f_1480_))
{
lean_object* v_val_1507_; lean_object* v___x_1508_; 
v_val_1507_ = lean_ctor_get(v_mutTk_x3f_1480_, 0);
lean_inc(v_val_1507_);
lean_dec_ref_known(v_mutTk_x3f_1480_, 1);
v___x_1508_ = lean_array_push(v___x_1504_, v_val_1507_);
v___y_1464_ = v_decl_1490_;
v___y_1465_ = v_cfg_1484_;
v___y_1466_ = v___y_1482_;
v___y_1467_ = v___x_1505_;
v___y_1468_ = v___y_1481_;
v___y_1469_ = v___x_1508_;
goto v___jp_1463_;
}
else
{
lean_object* v___x_1506_; 
lean_dec_ref(v___x_1504_);
v___x_1506_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElseLike___closed__0));
v___y_1464_ = v_decl_1490_;
v___y_1465_ = v_cfg_1484_;
v___y_1466_ = v___y_1482_;
v___y_1467_ = v___x_1505_;
v___y_1468_ = v___y_1481_;
v___y_1469_ = v___x_1506_;
goto v___jp_1463_;
}
}
}
}
}
v___jp_1453_:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; 
v___x_1460_ = l_Array_append___redArg(v___y_1457_, v___y_1459_);
lean_dec_ref(v___y_1459_);
v___x_1461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1461_, 0, v___y_1455_);
v___x_1462_ = l_Lean_Fmt_fmtWithDoPatDecl(v___x_1460_, v___x_1461_, v___y_1454_, v___y_1458_, v___y_1456_);
return v___x_1462_;
}
v___jp_1463_:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; 
v___x_1470_ = l_Array_append___redArg(v___y_1467_, v___y_1469_);
lean_dec_ref(v___y_1469_);
v___x_1471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1471_, 0, v___y_1465_);
v___x_1472_ = l_Lean_Fmt_fmtWithDoIdDecl(v___x_1470_, v___x_1471_, v___y_1464_, v___y_1468_, v___y_1466_);
return v___x_1472_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetArrow___boxed(lean_object* v_x_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_){
_start:
{
lean_object* v_res_1521_; 
v_res_1521_ = l_Lean_Fmt_fmtDoLetArrow(v_x_1518_, v_a_1519_, v_a_1520_);
lean_dec_ref(v_a_1519_);
return v_res_1521_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1(){
_start:
{
lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1528_ = l_Lean_Fmt_fmtAttribute;
v___x_1529_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetArrow___closed__1));
v___x_1530_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___closed__1));
v___x_1531_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoLetArrow___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1528_, v___x_1529_, v___x_1530_, v___x_1531_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___boxed(lean_object* v_a_1534_){
_start:
{
lean_object* v_res_1535_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1();
v_res_1535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1535_, 0, _res.v0);
}
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetElse(lean_object* v_x_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_){
_start:
{
lean_object* v___x_1545_; uint8_t v___x_1546_; 
v___x_1545_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElse___closed__1));
lean_inc(v_x_1542_);
v___x_1546_ = l_Lean_Syntax_isOfKind(v_x_1542_, v___x_1545_);
if (v___x_1546_ == 0)
{
lean_object* v___x_1547_; lean_object* v___x_1548_; 
lean_dec(v_x_1542_);
v___x_1547_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1547_);
lean_ctor_set(v___x_1548_, 1, v_a_1544_);
return v___x_1548_;
}
else
{
lean_object* v___x_1549_; lean_object* v_letTk_1550_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1555_; lean_object* v___y_1556_; lean_object* v___y_1557_; lean_object* v___y_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___x_1611_; lean_object* v___y_1613_; lean_object* v___y_1614_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1617_; lean_object* v___y_1618_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1621_; lean_object* v_body_x3f_1622_; lean_object* v___y_1623_; lean_object* v___y_1624_; lean_object* v_mutTk_x3f_1631_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___x_1666_; uint8_t v___x_1667_; 
v___x_1549_ = lean_unsigned_to_nat(0u);
v_letTk_1550_ = l_Lean_Syntax_getArg(v_x_1542_, v___x_1549_);
v___x_1611_ = lean_unsigned_to_nat(1u);
v___x_1666_ = l_Lean_Syntax_getArg(v_x_1542_, v___x_1611_);
v___x_1667_ = l_Lean_Syntax_isNone(v___x_1666_);
if (v___x_1667_ == 0)
{
uint8_t v___x_1668_; 
lean_inc(v___x_1666_);
v___x_1668_ = l_Lean_Syntax_matchesNull(v___x_1666_, v___x_1611_);
if (v___x_1668_ == 0)
{
lean_object* v___x_1669_; lean_object* v___x_1670_; 
lean_dec(v___x_1666_);
lean_dec(v_letTk_1550_);
lean_dec(v_x_1542_);
v___x_1669_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1670_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1670_, 0, v___x_1669_);
lean_ctor_set(v___x_1670_, 1, v_a_1544_);
return v___x_1670_;
}
else
{
lean_object* v_mutTk_x3f_1671_; lean_object* v___x_1672_; 
v_mutTk_x3f_1671_ = l_Lean_Syntax_getArg(v___x_1666_, v___x_1549_);
lean_dec(v___x_1666_);
v___x_1672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1672_, 0, v_mutTk_x3f_1671_);
v_mutTk_x3f_1631_ = v___x_1672_;
v___y_1632_ = v_a_1543_;
v___y_1633_ = v_a_1544_;
goto v___jp_1630_;
}
}
else
{
lean_object* v___x_1673_; 
lean_dec(v___x_1666_);
v___x_1673_ = lean_box(0);
v_mutTk_x3f_1631_ = v___x_1673_;
v___y_1632_ = v_a_1543_;
v___y_1633_ = v_a_1544_;
goto v___jp_1630_;
}
v___jp_1551_:
{
lean_object* v___x_1566_; 
v___x_1566_ = l_Lean_Fmt_fmt(v_letTk_1550_, v___y_1552_, v___y_1564_);
if (lean_ptr_tag(v___x_1566_) == 0)
{
lean_object* v_a_1567_; lean_object* v_a_1568_; lean_object* v___x_1569_; 
v_a_1567_ = lean_ctor_get(v___x_1566_, 0);
lean_inc(v_a_1567_);
v_a_1568_ = lean_ctor_get(v___x_1566_, 1);
lean_inc(v_a_1568_);
lean_dec_ref_known(v___x_1566_, 2);
v___x_1569_ = l_Lean_Fmt_fmt_x3f(v___y_1558_, v___y_1552_, v_a_1568_);
if (lean_ptr_tag(v___x_1569_) == 0)
{
lean_object* v_a_1570_; lean_object* v_a_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; 
v_a_1570_ = lean_ctor_get(v___x_1569_, 0);
lean_inc(v_a_1570_);
v_a_1571_ = lean_ctor_get(v___x_1569_, 1);
lean_inc(v_a_1571_);
lean_dec_ref_known(v___x_1569_, 2);
v___x_1572_ = lean_mk_empty_array_with_capacity(v___y_1557_);
lean_inc(v___y_1554_);
v___x_1573_ = lean_array_push(v___x_1572_, v___y_1554_);
v___x_1574_ = l_Lean_Fmt_fmt(v___y_1554_, v___y_1552_, v_a_1571_);
if (lean_ptr_tag(v___x_1574_) == 0)
{
lean_object* v_a_1575_; lean_object* v_a_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
v_a_1575_ = lean_ctor_get(v___x_1574_, 0);
lean_inc(v_a_1575_);
v_a_1576_ = lean_ctor_get(v___x_1574_, 1);
lean_inc(v_a_1576_);
lean_dec_ref_known(v___x_1574_, 2);
lean_inc(v___y_1553_);
v___x_1577_ = lean_array_push(v___x_1573_, v___y_1553_);
v___x_1578_ = l_Lean_Fmt_fmt(v___y_1553_, v___y_1552_, v_a_1576_);
if (lean_ptr_tag(v___x_1578_) == 0)
{
lean_object* v_a_1579_; lean_object* v_a_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; 
v_a_1579_ = lean_ctor_get(v___x_1578_, 0);
lean_inc(v_a_1579_);
v_a_1580_ = lean_ctor_get(v___x_1578_, 1);
lean_inc(v_a_1580_);
lean_dec_ref_known(v___x_1578_, 2);
lean_inc(v___y_1560_);
v___x_1581_ = lean_array_push(v___x_1577_, v___y_1560_);
v___x_1582_ = l_Lean_Fmt_fmt(v___y_1560_, v___y_1552_, v_a_1580_);
if (lean_ptr_tag(v___x_1582_) == 0)
{
lean_object* v_a_1583_; lean_object* v_a_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; 
v_a_1583_ = lean_ctor_get(v___x_1582_, 0);
lean_inc(v_a_1583_);
v_a_1584_ = lean_ctor_get(v___x_1582_, 1);
lean_inc(v_a_1584_);
lean_dec_ref_known(v___x_1582_, 2);
lean_inc(v___y_1562_);
v___x_1585_ = lean_array_push(v___x_1581_, v___y_1562_);
v___x_1586_ = l_Lean_Fmt_fmt(v___y_1562_, v___y_1552_, v_a_1584_);
if (lean_ptr_tag(v___x_1586_) == 0)
{
lean_object* v_a_1587_; lean_object* v_a_1588_; lean_object* v___x_1589_; lean_object* v_declComponents_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; uint8_t v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; 
v_a_1587_ = lean_ctor_get(v___x_1586_, 0);
lean_inc(v_a_1587_);
v_a_1588_ = lean_ctor_get(v___x_1586_, 1);
lean_inc(v_a_1588_);
lean_dec_ref_known(v___x_1586_, 2);
v___x_1589_ = l_Array_append___redArg(v___y_1556_, v___y_1565_);
lean_dec_ref(v___y_1565_);
v_declComponents_1590_ = l_Array_append___redArg(v___x_1589_, v___x_1585_);
lean_dec_ref(v___x_1585_);
v___x_1591_ = lean_mk_empty_array_with_capacity(v___y_1559_);
v___x_1592_ = lean_array_push(v___x_1591_, v_a_1567_);
v___x_1593_ = lean_array_push(v___x_1592_, v_a_1570_);
v___x_1594_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_1593_);
lean_dec_ref(v___x_1593_);
v___x_1595_ = 0;
v___x_1596_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1579_, v_a_1583_, v_a_1587_, v___x_1595_);
v___x_1597_ = l_Lean_Fmt_Layouts_letDecl(v___x_1594_, v_a_1575_, v___x_1596_, v___x_1595_);
v___x_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1598_, 0, v___y_1561_);
v___x_1599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1599_, 0, v___y_1563_);
if (!lean_is_scalar(v___y_1555_))
{
lean_object* v_val_1602_; lean_object* v___x_1604_; uint8_t v_isShared_1605_; uint8_t v_isSharedCheck_1610_; 
v_val_1602_ = lean_ctor_get(v___y_1555_, 0);
v_isSharedCheck_1610_ = !lean_is_exclusive(v___y_1555_);
if (v_isSharedCheck_1610_ == 0)
{
v___x_1604_ = v___y_1555_;
v_isShared_1605_ = v_isSharedCheck_1610_;
goto v_resetjp_1603_;
}
else
{
lean_inc(v_val_1602_);
lean_dec(v___y_1555_);
v___x_1604_ = lean_box(0);
v_isShared_1605_ = v_isSharedCheck_1610_;
goto v_resetjp_1603_;
}
v_resetjp_1603_:
{
lean_object* v___x_1607_; 
if (v_isShared_1605_ == 0)
{
v___x_1607_ = v___x_1604_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v_val_1602_);
v___x_1607_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
lean_object* v___x_1608_; 
v___x_1608_ = l_Lean_Fmt_fmtDoLetElseLike(v___x_1597_, v_declComponents_1590_, v___x_1598_, v___x_1599_, v___x_1607_, v___y_1552_, v_a_1588_);
return v___x_1608_;
}
}
}
else
{
lean_object* v___x_1600_; lean_object* v___x_1601_; 
v___x_1600_ = lean_box(0);
v___x_1601_ = l_Lean_Fmt_fmtDoLetElseLike(v___x_1597_, v_declComponents_1590_, v___x_1598_, v___x_1599_, v___x_1600_, v___y_1552_, v_a_1588_);
return v___x_1601_;
}
}
else
{
lean_dec_ref(v___x_1585_);
lean_dec(v_a_1583_);
lean_dec(v_a_1579_);
lean_dec(v_a_1575_);
lean_dec(v_a_1570_);
lean_dec(v_a_1567_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1563_);
lean_dec(v___y_1561_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
return v___x_1586_;
}
}
else
{
lean_dec_ref(v___x_1581_);
lean_dec(v_a_1579_);
lean_dec(v_a_1575_);
lean_dec(v_a_1570_);
lean_dec(v_a_1567_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec(v___y_1561_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
return v___x_1582_;
}
}
else
{
lean_dec_ref(v___x_1577_);
lean_dec(v_a_1575_);
lean_dec(v_a_1570_);
lean_dec(v_a_1567_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
return v___x_1578_;
}
}
else
{
lean_dec_ref(v___x_1573_);
lean_dec(v_a_1570_);
lean_dec(v_a_1567_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec(v___y_1553_);
return v___x_1574_;
}
}
else
{
lean_dec(v_a_1567_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec(v___y_1554_);
lean_dec(v___y_1553_);
return v___x_1569_;
}
}
else
{
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec(v___y_1561_);
lean_dec(v___y_1560_);
lean_dec(v___y_1558_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec(v___y_1554_);
lean_dec(v___y_1553_);
return v___x_1566_;
}
}
v___jp_1612_:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1625_ = lean_mk_empty_array_with_capacity(v___x_1611_);
lean_inc(v_letTk_1550_);
lean_inc_ref(v___x_1625_);
v___x_1626_ = lean_array_push(v___x_1625_, v_letTk_1550_);
if (!lean_is_scalar(v___y_1621_))
{
lean_object* v_val_1628_; lean_object* v___x_1629_; 
v_val_1628_ = lean_ctor_get(v___y_1621_, 0);
lean_inc(v_val_1628_);
v___x_1629_ = lean_array_push(v___x_1625_, v_val_1628_);
v___y_1552_ = v___y_1623_;
v___y_1553_ = v___y_1615_;
v___y_1554_ = v___y_1617_;
v___y_1555_ = v_body_x3f_1622_;
v___y_1556_ = v___x_1626_;
v___y_1557_ = v___y_1619_;
v___y_1558_ = v___y_1621_;
v___y_1559_ = v___y_1613_;
v___y_1560_ = v___y_1614_;
v___y_1561_ = v___y_1616_;
v___y_1562_ = v___y_1618_;
v___y_1563_ = v___y_1620_;
v___y_1564_ = v___y_1624_;
v___y_1565_ = v___x_1629_;
goto v___jp_1551_;
}
else
{
lean_object* v___x_1627_; 
lean_dec_ref(v___x_1625_);
v___x_1627_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElseLike___closed__0));
v___y_1552_ = v___y_1623_;
v___y_1553_ = v___y_1615_;
v___y_1554_ = v___y_1617_;
v___y_1555_ = v_body_x3f_1622_;
v___y_1556_ = v___x_1626_;
v___y_1557_ = v___y_1619_;
v___y_1558_ = v___y_1621_;
v___y_1559_ = v___y_1613_;
v___y_1560_ = v___y_1614_;
v___y_1561_ = v___y_1616_;
v___y_1562_ = v___y_1618_;
v___y_1563_ = v___y_1620_;
v___y_1564_ = v___y_1624_;
v___y_1565_ = v___x_1627_;
goto v___jp_1551_;
}
}
v___jp_1630_:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; uint8_t v___x_1637_; 
v___x_1634_ = lean_unsigned_to_nat(2u);
v___x_1635_ = l_Lean_Syntax_getArg(v_x_1542_, v___x_1634_);
v___x_1636_ = ((lean_object*)(l_Lean_Fmt_fmtDoLet___closed__3));
lean_inc(v___x_1635_);
v___x_1637_ = l_Lean_Syntax_isOfKind(v___x_1635_, v___x_1636_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1638_; lean_object* v___x_1639_; 
lean_dec(v___x_1635_);
lean_dec(v_mutTk_x3f_1631_);
lean_dec(v_letTk_1550_);
lean_dec(v_x_1542_);
v___x_1638_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1639_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1638_);
lean_ctor_set(v___x_1639_, 1, v___y_1633_);
return v___x_1639_;
}
else
{
lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1640_ = lean_unsigned_to_nat(7u);
v___x_1641_ = l_Lean_Syntax_getArg(v_x_1542_, v___x_1640_);
v___x_1642_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqIndent___closed__1));
lean_inc(v___x_1641_);
v___x_1643_ = l_Lean_Syntax_isOfKind(v___x_1641_, v___x_1642_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1644_; lean_object* v___x_1645_; 
lean_dec(v___x_1641_);
lean_dec(v___x_1635_);
lean_dec(v_mutTk_x3f_1631_);
lean_dec(v_letTk_1550_);
lean_dec(v_x_1542_);
v___x_1644_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1645_, 0, v___x_1644_);
lean_ctor_set(v___x_1645_, 1, v___y_1633_);
return v___x_1645_;
}
else
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v_colonEqTk_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v_pipeTk_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; uint8_t v___x_1656_; 
v___x_1646_ = lean_unsigned_to_nat(3u);
v___x_1647_ = l_Lean_Syntax_getArg(v_x_1542_, v___x_1646_);
v___x_1648_ = lean_unsigned_to_nat(4u);
v_colonEqTk_1649_ = l_Lean_Syntax_getArg(v_x_1542_, v___x_1648_);
v___x_1650_ = lean_unsigned_to_nat(5u);
v___x_1651_ = l_Lean_Syntax_getArg(v_x_1542_, v___x_1650_);
v___x_1652_ = lean_unsigned_to_nat(6u);
v_pipeTk_1653_ = l_Lean_Syntax_getArg(v_x_1542_, v___x_1652_);
v___x_1654_ = lean_unsigned_to_nat(8u);
v___x_1655_ = l_Lean_Syntax_getArg(v_x_1542_, v___x_1654_);
lean_dec(v_x_1542_);
v___x_1656_ = l_Lean_Syntax_isNone(v___x_1655_);
if (v___x_1656_ == 0)
{
uint8_t v___x_1657_; 
lean_inc(v___x_1655_);
v___x_1657_ = l_Lean_Syntax_matchesNull(v___x_1655_, v___x_1611_);
if (v___x_1657_ == 0)
{
lean_object* v___x_1658_; lean_object* v___x_1659_; 
lean_dec(v___x_1655_);
lean_dec(v_pipeTk_1653_);
lean_dec(v___x_1651_);
lean_dec(v_colonEqTk_1649_);
lean_dec(v___x_1647_);
lean_dec(v___x_1641_);
lean_dec(v___x_1635_);
lean_dec(v_mutTk_x3f_1631_);
lean_dec(v_letTk_1550_);
v___x_1658_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1659_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___x_1658_);
lean_ctor_set(v___x_1659_, 1, v___y_1633_);
return v___x_1659_;
}
else
{
lean_object* v_body_x3f_1660_; uint8_t v___x_1661_; 
v_body_x3f_1660_ = l_Lean_Syntax_getArg(v___x_1655_, v___x_1549_);
lean_dec(v___x_1655_);
lean_inc(v_body_x3f_1660_);
v___x_1661_ = l_Lean_Syntax_isOfKind(v_body_x3f_1660_, v___x_1642_);
if (v___x_1661_ == 0)
{
lean_object* v___x_1662_; lean_object* v___x_1663_; 
lean_dec(v_body_x3f_1660_);
lean_dec(v_pipeTk_1653_);
lean_dec(v___x_1651_);
lean_dec(v_colonEqTk_1649_);
lean_dec(v___x_1647_);
lean_dec(v___x_1641_);
lean_dec(v___x_1635_);
lean_dec(v_mutTk_x3f_1631_);
lean_dec(v_letTk_1550_);
v___x_1662_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1663_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1663_, 0, v___x_1662_);
lean_ctor_set(v___x_1663_, 1, v___y_1633_);
return v___x_1663_;
}
else
{
lean_object* v___x_1664_; 
v___x_1664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1664_, 0, v_body_x3f_1660_);
v___y_1613_ = v___x_1634_;
v___y_1614_ = v_colonEqTk_1649_;
v___y_1615_ = v___x_1647_;
v___y_1616_ = v_pipeTk_1653_;
v___y_1617_ = v___x_1635_;
v___y_1618_ = v___x_1651_;
v___y_1619_ = v___x_1648_;
v___y_1620_ = v___x_1641_;
v___y_1621_ = v_mutTk_x3f_1631_;
v_body_x3f_1622_ = v___x_1664_;
v___y_1623_ = v___y_1632_;
v___y_1624_ = v___y_1633_;
goto v___jp_1612_;
}
}
}
else
{
lean_object* v___x_1665_; 
lean_dec(v___x_1655_);
v___x_1665_ = lean_box(0);
v___y_1613_ = v___x_1634_;
v___y_1614_ = v_colonEqTk_1649_;
v___y_1615_ = v___x_1647_;
v___y_1616_ = v_pipeTk_1653_;
v___y_1617_ = v___x_1635_;
v___y_1618_ = v___x_1651_;
v___y_1619_ = v___x_1648_;
v___y_1620_ = v___x_1641_;
v___y_1621_ = v_mutTk_x3f_1631_;
v_body_x3f_1622_ = v___x_1665_;
v___y_1623_ = v___y_1632_;
v___y_1624_ = v___y_1633_;
goto v___jp_1612_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetElse___boxed(lean_object* v_x_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_){
_start:
{
lean_object* v_res_1677_; 
v_res_1677_ = l_Lean_Fmt_fmtDoLetElse(v_x_1674_, v_a_1675_, v_a_1676_);
lean_dec_ref(v_a_1675_);
return v_res_1677_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1(){
_start:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1684_ = l_Lean_Fmt_fmtAttribute;
v___x_1685_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElse___closed__1));
v___x_1686_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___closed__1));
v___x_1687_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoLetElse___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1684_, v___x_1685_, v___x_1686_, v___x_1687_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___boxed(lean_object* v_a_1690_){
_start:
{
lean_object* v_res_1691_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1();
v_res_1691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1691_, 0, _res.v0);
}
return v_res_1691_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetExpr(lean_object* v_x_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_){
_start:
{
lean_object* v___x_1707_; uint8_t v___x_1708_; 
v___x_1707_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetExpr___closed__1));
lean_inc(v_x_1704_);
v___x_1708_ = l_Lean_Syntax_isOfKind(v_x_1704_, v___x_1707_);
if (v___x_1708_ == 0)
{
lean_object* v___x_1709_; lean_object* v___x_1710_; 
lean_dec(v_x_1704_);
v___x_1709_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1710_, 0, v___x_1709_);
lean_ctor_set(v___x_1710_, 1, v_a_1706_);
return v___x_1710_;
}
else
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; uint8_t v___x_1714_; 
v___x_1711_ = lean_unsigned_to_nat(1u);
v___x_1712_ = l_Lean_Syntax_getArg(v_x_1704_, v___x_1711_);
v___x_1713_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetExpr___closed__3));
lean_inc(v___x_1712_);
v___x_1714_ = l_Lean_Syntax_isOfKind(v___x_1712_, v___x_1713_);
if (v___x_1714_ == 0)
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
lean_dec(v___x_1712_);
lean_dec(v_x_1704_);
v___x_1715_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1716_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1716_, 0, v___x_1715_);
lean_ctor_set(v___x_1716_, 1, v_a_1706_);
return v___x_1716_;
}
else
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; uint8_t v___x_1720_; 
v___x_1717_ = lean_unsigned_to_nat(5u);
v___x_1718_ = l_Lean_Syntax_getArg(v_x_1704_, v___x_1717_);
v___x_1719_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqIndent___closed__1));
lean_inc(v___x_1718_);
v___x_1720_ = l_Lean_Syntax_isOfKind(v___x_1718_, v___x_1719_);
if (v___x_1720_ == 0)
{
lean_object* v___x_1721_; lean_object* v___x_1722_; 
lean_dec(v___x_1718_);
lean_dec(v___x_1712_);
lean_dec(v_x_1704_);
v___x_1721_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1722_, 0, v___x_1721_);
lean_ctor_set(v___x_1722_, 1, v_a_1706_);
return v___x_1722_;
}
else
{
lean_object* v___x_1723_; lean_object* v_letExprTk_1724_; lean_object* v___x_1725_; lean_object* v_colonEqTk_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v_pipeTk_1730_; lean_object* v_body_x3f_1732_; lean_object* v___y_1733_; lean_object* v___y_1734_; lean_object* v___x_1769_; lean_object* v___x_1770_; uint8_t v___x_1771_; 
v___x_1723_ = lean_unsigned_to_nat(0u);
v_letExprTk_1724_ = l_Lean_Syntax_getArg(v_x_1704_, v___x_1723_);
v___x_1725_ = lean_unsigned_to_nat(2u);
v_colonEqTk_1726_ = l_Lean_Syntax_getArg(v_x_1704_, v___x_1725_);
v___x_1727_ = lean_unsigned_to_nat(3u);
v___x_1728_ = l_Lean_Syntax_getArg(v_x_1704_, v___x_1727_);
v___x_1729_ = lean_unsigned_to_nat(4u);
v_pipeTk_1730_ = l_Lean_Syntax_getArg(v_x_1704_, v___x_1729_);
v___x_1769_ = lean_unsigned_to_nat(6u);
v___x_1770_ = l_Lean_Syntax_getArg(v_x_1704_, v___x_1769_);
lean_dec(v_x_1704_);
v___x_1771_ = l_Lean_Syntax_isNone(v___x_1770_);
if (v___x_1771_ == 0)
{
uint8_t v___x_1772_; 
lean_inc(v___x_1770_);
v___x_1772_ = l_Lean_Syntax_matchesNull(v___x_1770_, v___x_1711_);
if (v___x_1772_ == 0)
{
lean_object* v___x_1773_; lean_object* v___x_1774_; 
lean_dec(v___x_1770_);
lean_dec(v_pipeTk_1730_);
lean_dec(v___x_1728_);
lean_dec(v_colonEqTk_1726_);
lean_dec(v_letExprTk_1724_);
lean_dec(v___x_1718_);
lean_dec(v___x_1712_);
v___x_1773_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1773_);
lean_ctor_set(v___x_1774_, 1, v_a_1706_);
return v___x_1774_;
}
else
{
lean_object* v_body_x3f_1775_; uint8_t v___x_1776_; 
v_body_x3f_1775_ = l_Lean_Syntax_getArg(v___x_1770_, v___x_1723_);
lean_dec(v___x_1770_);
lean_inc(v_body_x3f_1775_);
v___x_1776_ = l_Lean_Syntax_isOfKind(v_body_x3f_1775_, v___x_1719_);
if (v___x_1776_ == 0)
{
lean_object* v___x_1777_; lean_object* v___x_1778_; 
lean_dec(v_body_x3f_1775_);
lean_dec(v_pipeTk_1730_);
lean_dec(v___x_1728_);
lean_dec(v_colonEqTk_1726_);
lean_dec(v_letExprTk_1724_);
lean_dec(v___x_1718_);
lean_dec(v___x_1712_);
v___x_1777_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1777_);
lean_ctor_set(v___x_1778_, 1, v_a_1706_);
return v___x_1778_;
}
else
{
lean_object* v___x_1779_; 
v___x_1779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1779_, 0, v_body_x3f_1775_);
v_body_x3f_1732_ = v___x_1779_;
v___y_1733_ = v_a_1705_;
v___y_1734_ = v_a_1706_;
goto v___jp_1731_;
}
}
}
else
{
lean_object* v___x_1780_; 
lean_dec(v___x_1770_);
v___x_1780_ = lean_box(0);
v_body_x3f_1732_ = v___x_1780_;
v___y_1733_ = v_a_1705_;
v___y_1734_ = v_a_1706_;
goto v___jp_1731_;
}
v___jp_1731_:
{
lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___x_1735_ = lean_mk_empty_array_with_capacity(v___x_1729_);
lean_inc(v_letExprTk_1724_);
v___x_1736_ = lean_array_push(v___x_1735_, v_letExprTk_1724_);
v___x_1737_ = l_Lean_Fmt_fmt(v_letExprTk_1724_, v___y_1733_, v___y_1734_);
if (lean_ptr_tag(v___x_1737_) == 0)
{
lean_object* v_a_1738_; lean_object* v_a_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; 
v_a_1738_ = lean_ctor_get(v___x_1737_, 0);
lean_inc(v_a_1738_);
v_a_1739_ = lean_ctor_get(v___x_1737_, 1);
lean_inc(v_a_1739_);
lean_dec_ref_known(v___x_1737_, 2);
lean_inc(v___x_1712_);
v___x_1740_ = lean_array_push(v___x_1736_, v___x_1712_);
v___x_1741_ = l_Lean_Fmt_fmt(v___x_1712_, v___y_1733_, v_a_1739_);
if (lean_ptr_tag(v___x_1741_) == 0)
{
lean_object* v_a_1742_; lean_object* v_a_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; 
v_a_1742_ = lean_ctor_get(v___x_1741_, 0);
lean_inc(v_a_1742_);
v_a_1743_ = lean_ctor_get(v___x_1741_, 1);
lean_inc(v_a_1743_);
lean_dec_ref_known(v___x_1741_, 2);
lean_inc(v_colonEqTk_1726_);
v___x_1744_ = lean_array_push(v___x_1740_, v_colonEqTk_1726_);
v___x_1745_ = l_Lean_Fmt_fmt(v_colonEqTk_1726_, v___y_1733_, v_a_1743_);
if (lean_ptr_tag(v___x_1745_) == 0)
{
lean_object* v_a_1746_; lean_object* v_a_1747_; lean_object* v_declComponents_1748_; lean_object* v___x_1749_; 
v_a_1746_ = lean_ctor_get(v___x_1745_, 0);
lean_inc(v_a_1746_);
v_a_1747_ = lean_ctor_get(v___x_1745_, 1);
lean_inc(v_a_1747_);
lean_dec_ref_known(v___x_1745_, 2);
lean_inc(v___x_1728_);
v_declComponents_1748_ = lean_array_push(v___x_1744_, v___x_1728_);
v___x_1749_ = l_Lean_Fmt_fmt(v___x_1728_, v___y_1733_, v_a_1747_);
if (lean_ptr_tag(v___x_1749_) == 0)
{
lean_object* v_a_1750_; lean_object* v_a_1751_; uint8_t v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; 
v_a_1750_ = lean_ctor_get(v___x_1749_, 0);
lean_inc(v_a_1750_);
v_a_1751_ = lean_ctor_get(v___x_1749_, 1);
lean_inc(v_a_1751_);
lean_dec_ref_known(v___x_1749_, 2);
v___x_1752_ = 0;
v___x_1753_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1742_, v_a_1746_, v_a_1750_, v___x_1752_);
v___x_1754_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_1755_ = l_Lean_Fmt_Layouts_letDecl(v_a_1738_, v___x_1754_, v___x_1753_, v___x_1752_);
v___x_1756_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1756_, 0, v_pipeTk_1730_);
v___x_1757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1757_, 0, v___x_1718_);
if (!lean_is_scalar(v_body_x3f_1732_))
{
lean_object* v_val_1760_; lean_object* v___x_1762_; uint8_t v_isShared_1763_; uint8_t v_isSharedCheck_1768_; 
v_val_1760_ = lean_ctor_get(v_body_x3f_1732_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v_body_x3f_1732_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1762_ = v_body_x3f_1732_;
v_isShared_1763_ = v_isSharedCheck_1768_;
goto v_resetjp_1761_;
}
else
{
lean_inc(v_val_1760_);
lean_dec(v_body_x3f_1732_);
v___x_1762_ = lean_box(0);
v_isShared_1763_ = v_isSharedCheck_1768_;
goto v_resetjp_1761_;
}
v_resetjp_1761_:
{
lean_object* v___x_1765_; 
if (v_isShared_1763_ == 0)
{
v___x_1765_ = v___x_1762_;
goto v_reusejp_1764_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_val_1760_);
v___x_1765_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1764_;
}
v_reusejp_1764_:
{
lean_object* v___x_1766_; 
v___x_1766_ = l_Lean_Fmt_fmtDoLetElseLike(v___x_1755_, v_declComponents_1748_, v___x_1756_, v___x_1757_, v___x_1765_, v___y_1733_, v_a_1751_);
return v___x_1766_;
}
}
}
else
{
lean_object* v___x_1758_; lean_object* v___x_1759_; 
v___x_1758_ = lean_box(0);
v___x_1759_ = l_Lean_Fmt_fmtDoLetElseLike(v___x_1755_, v_declComponents_1748_, v___x_1756_, v___x_1757_, v___x_1758_, v___y_1733_, v_a_1751_);
return v___x_1759_;
}
}
else
{
lean_dec_ref(v_declComponents_1748_);
lean_dec(v_a_1746_);
lean_dec(v_a_1742_);
lean_dec(v_a_1738_);
lean_dec(v_body_x3f_1732_);
lean_dec(v_pipeTk_1730_);
lean_dec(v___x_1718_);
return v___x_1749_;
}
}
else
{
lean_dec_ref(v___x_1744_);
lean_dec(v_a_1742_);
lean_dec(v_a_1738_);
lean_dec(v_body_x3f_1732_);
lean_dec(v_pipeTk_1730_);
lean_dec(v___x_1728_);
lean_dec(v___x_1718_);
return v___x_1745_;
}
}
else
{
lean_dec_ref(v___x_1740_);
lean_dec(v_a_1738_);
lean_dec(v_body_x3f_1732_);
lean_dec(v_pipeTk_1730_);
lean_dec(v___x_1728_);
lean_dec(v_colonEqTk_1726_);
lean_dec(v___x_1718_);
return v___x_1741_;
}
}
else
{
lean_dec_ref(v___x_1736_);
lean_dec(v_body_x3f_1732_);
lean_dec(v_pipeTk_1730_);
lean_dec(v___x_1728_);
lean_dec(v_colonEqTk_1726_);
lean_dec(v___x_1718_);
lean_dec(v___x_1712_);
return v___x_1737_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetExpr___boxed(lean_object* v_x_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_){
_start:
{
lean_object* v_res_1784_; 
v_res_1784_ = l_Lean_Fmt_fmtDoLetExpr(v_x_1781_, v_a_1782_, v_a_1783_);
lean_dec_ref(v_a_1782_);
return v_res_1784_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1(){
_start:
{
lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; 
v___x_1791_ = l_Lean_Fmt_fmtAttribute;
v___x_1792_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetExpr___closed__1));
v___x_1793_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___closed__1));
v___x_1794_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoLetExpr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1791_, v___x_1792_, v___x_1793_, v___x_1794_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___boxed(lean_object* v_a_1797_){
_start:
{
lean_object* v_res_1798_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1();
v_res_1798_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1798_, 0, _res.v0);
}
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetMetaExpr(lean_object* v_x_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_){
_start:
{
lean_object* v___x_1808_; uint8_t v___x_1809_; 
v___x_1808_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetMetaExpr___closed__1));
lean_inc(v_x_1805_);
v___x_1809_ = l_Lean_Syntax_isOfKind(v_x_1805_, v___x_1808_);
if (v___x_1809_ == 0)
{
lean_object* v___x_1810_; lean_object* v___x_1811_; 
lean_dec(v_x_1805_);
v___x_1810_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1811_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1811_, 0, v___x_1810_);
lean_ctor_set(v___x_1811_, 1, v_a_1807_);
return v___x_1811_;
}
else
{
lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; uint8_t v___x_1815_; 
v___x_1812_ = lean_unsigned_to_nat(1u);
v___x_1813_ = l_Lean_Syntax_getArg(v_x_1805_, v___x_1812_);
v___x_1814_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetExpr___closed__3));
lean_inc(v___x_1813_);
v___x_1815_ = l_Lean_Syntax_isOfKind(v___x_1813_, v___x_1814_);
if (v___x_1815_ == 0)
{
lean_object* v___x_1816_; lean_object* v___x_1817_; 
lean_dec(v___x_1813_);
lean_dec(v_x_1805_);
v___x_1816_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1817_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1817_, 0, v___x_1816_);
lean_ctor_set(v___x_1817_, 1, v_a_1807_);
return v___x_1817_;
}
else
{
lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; uint8_t v___x_1821_; 
v___x_1818_ = lean_unsigned_to_nat(5u);
v___x_1819_ = l_Lean_Syntax_getArg(v_x_1805_, v___x_1818_);
v___x_1820_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqIndent___closed__1));
lean_inc(v___x_1819_);
v___x_1821_ = l_Lean_Syntax_isOfKind(v___x_1819_, v___x_1820_);
if (v___x_1821_ == 0)
{
lean_object* v___x_1822_; lean_object* v___x_1823_; 
lean_dec(v___x_1819_);
lean_dec(v___x_1813_);
lean_dec(v_x_1805_);
v___x_1822_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1823_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1822_);
lean_ctor_set(v___x_1823_, 1, v_a_1807_);
return v___x_1823_;
}
else
{
lean_object* v___x_1824_; lean_object* v_letExprTk_1825_; lean_object* v___x_1826_; lean_object* v_leftArrowTk_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v_pipeTk_1831_; lean_object* v_body_x3f_1833_; lean_object* v___y_1834_; lean_object* v___y_1835_; lean_object* v___x_1870_; lean_object* v___x_1871_; uint8_t v___x_1872_; 
v___x_1824_ = lean_unsigned_to_nat(0u);
v_letExprTk_1825_ = l_Lean_Syntax_getArg(v_x_1805_, v___x_1824_);
v___x_1826_ = lean_unsigned_to_nat(2u);
v_leftArrowTk_1827_ = l_Lean_Syntax_getArg(v_x_1805_, v___x_1826_);
v___x_1828_ = lean_unsigned_to_nat(3u);
v___x_1829_ = l_Lean_Syntax_getArg(v_x_1805_, v___x_1828_);
v___x_1830_ = lean_unsigned_to_nat(4u);
v_pipeTk_1831_ = l_Lean_Syntax_getArg(v_x_1805_, v___x_1830_);
v___x_1870_ = lean_unsigned_to_nat(6u);
v___x_1871_ = l_Lean_Syntax_getArg(v_x_1805_, v___x_1870_);
lean_dec(v_x_1805_);
v___x_1872_ = l_Lean_Syntax_isNone(v___x_1871_);
if (v___x_1872_ == 0)
{
uint8_t v___x_1873_; 
lean_inc(v___x_1871_);
v___x_1873_ = l_Lean_Syntax_matchesNull(v___x_1871_, v___x_1812_);
if (v___x_1873_ == 0)
{
lean_object* v___x_1874_; lean_object* v___x_1875_; 
lean_dec(v___x_1871_);
lean_dec(v_pipeTk_1831_);
lean_dec(v___x_1829_);
lean_dec(v_leftArrowTk_1827_);
lean_dec(v_letExprTk_1825_);
lean_dec(v___x_1819_);
lean_dec(v___x_1813_);
v___x_1874_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1874_);
lean_ctor_set(v___x_1875_, 1, v_a_1807_);
return v___x_1875_;
}
else
{
lean_object* v_body_x3f_1876_; uint8_t v___x_1877_; 
v_body_x3f_1876_ = l_Lean_Syntax_getArg(v___x_1871_, v___x_1824_);
lean_dec(v___x_1871_);
lean_inc(v_body_x3f_1876_);
v___x_1877_ = l_Lean_Syntax_isOfKind(v_body_x3f_1876_, v___x_1820_);
if (v___x_1877_ == 0)
{
lean_object* v___x_1878_; lean_object* v___x_1879_; 
lean_dec(v_body_x3f_1876_);
lean_dec(v_pipeTk_1831_);
lean_dec(v___x_1829_);
lean_dec(v_leftArrowTk_1827_);
lean_dec(v_letExprTk_1825_);
lean_dec(v___x_1819_);
lean_dec(v___x_1813_);
v___x_1878_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1879_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1878_);
lean_ctor_set(v___x_1879_, 1, v_a_1807_);
return v___x_1879_;
}
else
{
lean_object* v___x_1880_; 
v___x_1880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1880_, 0, v_body_x3f_1876_);
v_body_x3f_1833_ = v___x_1880_;
v___y_1834_ = v_a_1806_;
v___y_1835_ = v_a_1807_;
goto v___jp_1832_;
}
}
}
else
{
lean_object* v___x_1881_; 
lean_dec(v___x_1871_);
v___x_1881_ = lean_box(0);
v_body_x3f_1833_ = v___x_1881_;
v___y_1834_ = v_a_1806_;
v___y_1835_ = v_a_1807_;
goto v___jp_1832_;
}
v___jp_1832_:
{
lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; 
v___x_1836_ = lean_mk_empty_array_with_capacity(v___x_1830_);
lean_inc(v_letExprTk_1825_);
v___x_1837_ = lean_array_push(v___x_1836_, v_letExprTk_1825_);
v___x_1838_ = l_Lean_Fmt_fmt(v_letExprTk_1825_, v___y_1834_, v___y_1835_);
if (lean_ptr_tag(v___x_1838_) == 0)
{
lean_object* v_a_1839_; lean_object* v_a_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
v_a_1839_ = lean_ctor_get(v___x_1838_, 0);
lean_inc(v_a_1839_);
v_a_1840_ = lean_ctor_get(v___x_1838_, 1);
lean_inc(v_a_1840_);
lean_dec_ref_known(v___x_1838_, 2);
lean_inc(v___x_1813_);
v___x_1841_ = lean_array_push(v___x_1837_, v___x_1813_);
v___x_1842_ = l_Lean_Fmt_fmt(v___x_1813_, v___y_1834_, v_a_1840_);
if (lean_ptr_tag(v___x_1842_) == 0)
{
lean_object* v_a_1843_; lean_object* v_a_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; 
v_a_1843_ = lean_ctor_get(v___x_1842_, 0);
lean_inc(v_a_1843_);
v_a_1844_ = lean_ctor_get(v___x_1842_, 1);
lean_inc(v_a_1844_);
lean_dec_ref_known(v___x_1842_, 2);
lean_inc(v_leftArrowTk_1827_);
v___x_1845_ = lean_array_push(v___x_1841_, v_leftArrowTk_1827_);
v___x_1846_ = l_Lean_Fmt_fmt(v_leftArrowTk_1827_, v___y_1834_, v_a_1844_);
if (lean_ptr_tag(v___x_1846_) == 0)
{
lean_object* v_a_1847_; lean_object* v_a_1848_; lean_object* v_declComponents_1849_; lean_object* v___x_1850_; 
v_a_1847_ = lean_ctor_get(v___x_1846_, 0);
lean_inc(v_a_1847_);
v_a_1848_ = lean_ctor_get(v___x_1846_, 1);
lean_inc(v_a_1848_);
lean_dec_ref_known(v___x_1846_, 2);
lean_inc(v___x_1829_);
v_declComponents_1849_ = lean_array_push(v___x_1845_, v___x_1829_);
v___x_1850_ = l_Lean_Fmt_fmt(v___x_1829_, v___y_1834_, v_a_1848_);
if (lean_ptr_tag(v___x_1850_) == 0)
{
lean_object* v_a_1851_; lean_object* v_a_1852_; uint8_t v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; 
v_a_1851_ = lean_ctor_get(v___x_1850_, 0);
lean_inc(v_a_1851_);
v_a_1852_ = lean_ctor_get(v___x_1850_, 1);
lean_inc(v_a_1852_);
lean_dec_ref_known(v___x_1850_, 2);
v___x_1853_ = 0;
v___x_1854_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1843_, v_a_1847_, v_a_1851_, v___x_1853_);
v___x_1855_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_1856_ = l_Lean_Fmt_Layouts_letDecl(v_a_1839_, v___x_1855_, v___x_1854_, v___x_1853_);
v___x_1857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1857_, 0, v_pipeTk_1831_);
v___x_1858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1858_, 0, v___x_1819_);
if (!lean_is_scalar(v_body_x3f_1833_))
{
lean_object* v_val_1861_; lean_object* v___x_1863_; uint8_t v_isShared_1864_; uint8_t v_isSharedCheck_1869_; 
v_val_1861_ = lean_ctor_get(v_body_x3f_1833_, 0);
v_isSharedCheck_1869_ = !lean_is_exclusive(v_body_x3f_1833_);
if (v_isSharedCheck_1869_ == 0)
{
v___x_1863_ = v_body_x3f_1833_;
v_isShared_1864_ = v_isSharedCheck_1869_;
goto v_resetjp_1862_;
}
else
{
lean_inc(v_val_1861_);
lean_dec(v_body_x3f_1833_);
v___x_1863_ = lean_box(0);
v_isShared_1864_ = v_isSharedCheck_1869_;
goto v_resetjp_1862_;
}
v_resetjp_1862_:
{
lean_object* v___x_1866_; 
if (v_isShared_1864_ == 0)
{
v___x_1866_ = v___x_1863_;
goto v_reusejp_1865_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v_val_1861_);
v___x_1866_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1865_;
}
v_reusejp_1865_:
{
lean_object* v___x_1867_; 
v___x_1867_ = l_Lean_Fmt_fmtDoLetElseLike(v___x_1856_, v_declComponents_1849_, v___x_1857_, v___x_1858_, v___x_1866_, v___y_1834_, v_a_1852_);
return v___x_1867_;
}
}
}
else
{
lean_object* v___x_1859_; lean_object* v___x_1860_; 
v___x_1859_ = lean_box(0);
v___x_1860_ = l_Lean_Fmt_fmtDoLetElseLike(v___x_1856_, v_declComponents_1849_, v___x_1857_, v___x_1858_, v___x_1859_, v___y_1834_, v_a_1852_);
return v___x_1860_;
}
}
else
{
lean_dec_ref(v_declComponents_1849_);
lean_dec(v_a_1847_);
lean_dec(v_a_1843_);
lean_dec(v_a_1839_);
lean_dec(v_body_x3f_1833_);
lean_dec(v_pipeTk_1831_);
lean_dec(v___x_1819_);
return v___x_1850_;
}
}
else
{
lean_dec_ref(v___x_1845_);
lean_dec(v_a_1843_);
lean_dec(v_a_1839_);
lean_dec(v_body_x3f_1833_);
lean_dec(v_pipeTk_1831_);
lean_dec(v___x_1829_);
lean_dec(v___x_1819_);
return v___x_1846_;
}
}
else
{
lean_dec_ref(v___x_1841_);
lean_dec(v_a_1839_);
lean_dec(v_body_x3f_1833_);
lean_dec(v_pipeTk_1831_);
lean_dec(v___x_1829_);
lean_dec(v_leftArrowTk_1827_);
lean_dec(v___x_1819_);
return v___x_1842_;
}
}
else
{
lean_dec_ref(v___x_1837_);
lean_dec(v_body_x3f_1833_);
lean_dec(v_pipeTk_1831_);
lean_dec(v___x_1829_);
lean_dec(v_leftArrowTk_1827_);
lean_dec(v___x_1819_);
lean_dec(v___x_1813_);
return v___x_1838_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetMetaExpr___boxed(lean_object* v_x_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_){
_start:
{
lean_object* v_res_1885_; 
v_res_1885_ = l_Lean_Fmt_fmtDoLetMetaExpr(v_x_1882_, v_a_1883_, v_a_1884_);
lean_dec_ref(v_a_1883_);
return v_res_1885_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1(){
_start:
{
lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; 
v___x_1892_ = l_Lean_Fmt_fmtAttribute;
v___x_1893_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetMetaExpr___closed__1));
v___x_1894_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___closed__1));
v___x_1895_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoLetMetaExpr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1892_, v___x_1893_, v___x_1894_, v___x_1895_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___boxed(lean_object* v_a_1898_){
_start:
{
lean_object* v_res_1899_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1();
v_res_1899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1899_, 0, _res.v0);
}
return v_res_1899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetRec(lean_object* v_x_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_){
_start:
{
lean_object* v___x_1918_; uint8_t v___x_1919_; 
v___x_1918_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetRec___closed__1));
lean_inc(v_x_1915_);
v___x_1919_ = l_Lean_Syntax_isOfKind(v_x_1915_, v___x_1918_);
if (v___x_1919_ == 0)
{
lean_object* v___x_1920_; lean_object* v___x_1921_; 
lean_dec(v_x_1915_);
v___x_1920_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1921_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1921_, 0, v___x_1920_);
lean_ctor_set(v___x_1921_, 1, v_a_1917_);
return v___x_1921_;
}
else
{
lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; uint8_t v___x_1925_; 
v___x_1922_ = lean_unsigned_to_nat(0u);
v___x_1923_ = l_Lean_Syntax_getArg(v_x_1915_, v___x_1922_);
v___x_1924_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetRec___closed__3));
lean_inc(v___x_1923_);
v___x_1925_ = l_Lean_Syntax_isOfKind(v___x_1923_, v___x_1924_);
if (v___x_1925_ == 0)
{
lean_object* v___x_1926_; lean_object* v___x_1927_; 
lean_dec(v___x_1923_);
lean_dec(v_x_1915_);
v___x_1926_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1927_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1926_);
lean_ctor_set(v___x_1927_, 1, v_a_1917_);
return v___x_1927_;
}
else
{
lean_object* v___x_1928_; lean_object* v_decls_1929_; lean_object* v___x_1930_; uint8_t v___x_1931_; 
v___x_1928_ = lean_unsigned_to_nat(1u);
v_decls_1929_ = l_Lean_Syntax_getArg(v_x_1915_, v___x_1928_);
lean_dec(v_x_1915_);
v___x_1930_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetRec___closed__5));
lean_inc(v_decls_1929_);
v___x_1931_ = l_Lean_Syntax_isOfKind(v_decls_1929_, v___x_1930_);
if (v___x_1931_ == 0)
{
lean_object* v___x_1932_; lean_object* v___x_1933_; 
lean_dec(v_decls_1929_);
lean_dec(v___x_1923_);
v___x_1932_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1932_);
lean_ctor_set(v___x_1933_, 1, v_a_1917_);
return v___x_1933_;
}
else
{
lean_object* v_letTk_1934_; lean_object* v_recTk_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; 
v_letTk_1934_ = l_Lean_Syntax_getArg(v___x_1923_, v___x_1922_);
v_recTk_1935_ = l_Lean_Syntax_getArg(v___x_1923_, v___x_1928_);
lean_dec(v___x_1923_);
v___x_1936_ = lean_unsigned_to_nat(2u);
v___x_1937_ = lean_mk_empty_array_with_capacity(v___x_1936_);
v___x_1938_ = lean_array_push(v___x_1937_, v_letTk_1934_);
v___x_1939_ = lean_array_push(v___x_1938_, v_recTk_1935_);
v___x_1940_ = l_Lean_Fmt_fmtFullLetRecDecl(v___x_1939_, v_decls_1929_, v_a_1916_, v_a_1917_);
return v___x_1940_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoLetRec___boxed(lean_object* v_x_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_){
_start:
{
lean_object* v_res_1944_; 
v_res_1944_ = l_Lean_Fmt_fmtDoLetRec(v_x_1941_, v_a_1942_, v_a_1943_);
lean_dec_ref(v_a_1942_);
return v_res_1944_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1(){
_start:
{
lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; 
v___x_1951_ = l_Lean_Fmt_fmtAttribute;
v___x_1952_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetRec___closed__1));
v___x_1953_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___closed__1));
v___x_1954_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoLetRec___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1951_, v___x_1952_, v___x_1953_, v___x_1954_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___boxed(lean_object* v_a_1957_){
_start:
{
lean_object* v_res_1958_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1();
v_res_1958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1958_, 0, _res.v0);
}
return v_res_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLetIdDeclNoBinders(lean_object* v_x_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_){
_start:
{
lean_object* v___x_1974_; uint8_t v___x_1975_; 
v___x_1974_ = ((lean_object*)(l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1));
lean_inc(v_x_1971_);
v___x_1975_ = l_Lean_Syntax_isOfKind(v_x_1971_, v___x_1974_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; lean_object* v___x_1977_; 
lean_dec(v_x_1971_);
v___x_1976_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1977_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1976_);
lean_ctor_set(v___x_1977_, 1, v_a_1973_);
return v___x_1977_;
}
else
{
lean_object* v___x_1978_; lean_object* v___y_1980_; lean_object* v___y_1981_; lean_object* v___y_1982_; lean_object* v___y_1983_; lean_object* v___y_1984_; lean_object* v___y_1985_; lean_object* v___y_1986_; lean_object* v___x_2010_; lean_object* v___x_2011_; uint8_t v___x_2012_; 
v___x_1978_ = lean_unsigned_to_nat(0u);
v___x_2010_ = l_Lean_Syntax_getArg(v_x_1971_, v___x_1978_);
v___x_2011_ = ((lean_object*)(l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__3));
lean_inc(v___x_2010_);
v___x_2012_ = l_Lean_Syntax_isOfKind(v___x_2010_, v___x_2011_);
if (v___x_2012_ == 0)
{
lean_object* v___x_2013_; lean_object* v___x_2014_; 
lean_dec(v___x_2010_);
lean_dec(v_x_1971_);
v___x_2013_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2014_, 0, v___x_2013_);
lean_ctor_set(v___x_2014_, 1, v_a_1973_);
return v___x_2014_;
}
else
{
lean_object* v___x_2015_; lean_object* v_typeAscriptionTk_x3f_2017_; lean_object* v_type_x3f_2018_; lean_object* v___y_2019_; lean_object* v___y_2020_; lean_object* v___x_2040_; uint8_t v___x_2041_; 
v___x_2015_ = l_Lean_Syntax_getArg(v___x_2010_, v___x_1978_);
lean_dec(v___x_2010_);
v___x_2040_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__4));
lean_inc(v___x_2015_);
v___x_2041_ = l_Lean_Syntax_isOfKind(v___x_2015_, v___x_2040_);
if (v___x_2041_ == 0)
{
lean_object* v___x_2042_; lean_object* v___x_2043_; 
lean_dec(v___x_2015_);
lean_dec(v_x_1971_);
v___x_2042_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2043_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2043_, 0, v___x_2042_);
lean_ctor_set(v___x_2043_, 1, v_a_1973_);
return v___x_2043_;
}
else
{
lean_object* v___x_2044_; lean_object* v___x_2045_; uint8_t v___x_2046_; 
v___x_2044_ = lean_unsigned_to_nat(1u);
v___x_2045_ = l_Lean_Syntax_getArg(v_x_1971_, v___x_2044_);
v___x_2046_ = l_Lean_Syntax_matchesNull(v___x_2045_, v___x_1978_);
if (v___x_2046_ == 0)
{
lean_object* v___x_2047_; lean_object* v___x_2048_; 
lean_dec(v___x_2015_);
lean_dec(v_x_1971_);
v___x_2047_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2048_, 0, v___x_2047_);
lean_ctor_set(v___x_2048_, 1, v_a_1973_);
return v___x_2048_;
}
else
{
lean_object* v___x_2049_; lean_object* v___x_2050_; uint8_t v___x_2051_; 
v___x_2049_ = lean_unsigned_to_nat(2u);
v___x_2050_ = l_Lean_Syntax_getArg(v_x_1971_, v___x_2049_);
v___x_2051_ = l_Lean_Syntax_isNone(v___x_2050_);
if (v___x_2051_ == 0)
{
uint8_t v___x_2052_; 
lean_inc(v___x_2050_);
v___x_2052_ = l_Lean_Syntax_matchesNull(v___x_2050_, v___x_2044_);
if (v___x_2052_ == 0)
{
lean_object* v___x_2053_; lean_object* v___x_2054_; 
lean_dec(v___x_2050_);
lean_dec(v___x_2015_);
lean_dec(v_x_1971_);
v___x_2053_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2054_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2054_, 0, v___x_2053_);
lean_ctor_set(v___x_2054_, 1, v_a_1973_);
return v___x_2054_;
}
else
{
lean_object* v___x_2055_; lean_object* v___x_2056_; uint8_t v___x_2057_; 
v___x_2055_ = l_Lean_Syntax_getArg(v___x_2050_, v___x_1978_);
lean_dec(v___x_2050_);
v___x_2056_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__6));
lean_inc(v___x_2055_);
v___x_2057_ = l_Lean_Syntax_isOfKind(v___x_2055_, v___x_2056_);
if (v___x_2057_ == 0)
{
lean_object* v___x_2058_; lean_object* v___x_2059_; 
lean_dec(v___x_2055_);
lean_dec(v___x_2015_);
lean_dec(v_x_1971_);
v___x_2058_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2059_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2058_);
lean_ctor_set(v___x_2059_, 1, v_a_1973_);
return v___x_2059_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_2060_; lean_object* v_type_x3f_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v_typeAscriptionTk_x3f_2060_ = l_Lean_Syntax_getArg(v___x_2055_, v___x_1978_);
v_type_x3f_2061_ = l_Lean_Syntax_getArg(v___x_2055_, v___x_2044_);
lean_dec(v___x_2055_);
v___x_2062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2062_, 0, v_typeAscriptionTk_x3f_2060_);
v___x_2063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2063_, 0, v_type_x3f_2061_);
v_typeAscriptionTk_x3f_2017_ = v___x_2062_;
v_type_x3f_2018_ = v___x_2063_;
v___y_2019_ = v_a_1972_;
v___y_2020_ = v_a_1973_;
goto v___jp_2016_;
}
}
}
else
{
lean_object* v___x_2064_; 
lean_dec(v___x_2050_);
v___x_2064_ = lean_box(0);
v_typeAscriptionTk_x3f_2017_ = v___x_2064_;
v_type_x3f_2018_ = v___x_2064_;
v___y_2019_ = v_a_1972_;
v___y_2020_ = v_a_1973_;
goto v___jp_2016_;
}
}
}
v___jp_2016_:
{
lean_object* v___x_2021_; 
v___x_2021_ = l_Lean_Fmt_fmt(v___x_2015_, v___y_2019_, v___y_2020_);
if (lean_ptr_tag(v___x_2021_) == 0)
{
lean_object* v_a_2022_; lean_object* v_a_2023_; lean_object* v___x_2024_; 
v_a_2022_ = lean_ctor_get(v___x_2021_, 0);
lean_inc(v_a_2022_);
v_a_2023_ = lean_ctor_get(v___x_2021_, 1);
lean_inc(v_a_2023_);
lean_dec_ref_known(v___x_2021_, 2);
v___x_2024_ = l_Lean_Fmt_fmt_x3f(v_typeAscriptionTk_x3f_2017_, v___y_2019_, v_a_2023_);
if (lean_ptr_tag(v___x_2024_) == 0)
{
lean_object* v_a_2025_; lean_object* v_a_2026_; lean_object* v___x_2027_; lean_object* v_colonEqTk_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; 
v_a_2025_ = lean_ctor_get(v___x_2024_, 0);
lean_inc(v_a_2025_);
v_a_2026_ = lean_ctor_get(v___x_2024_, 1);
lean_inc(v_a_2026_);
lean_dec_ref_known(v___x_2024_, 2);
v___x_2027_ = lean_unsigned_to_nat(3u);
v_colonEqTk_2028_ = l_Lean_Syntax_getArg(v_x_1971_, v___x_2027_);
v___x_2029_ = lean_unsigned_to_nat(4u);
v___x_2030_ = l_Lean_Syntax_getArg(v_x_1971_, v___x_2029_);
lean_dec(v_x_1971_);
if (!lean_is_scalar(v_type_x3f_2018_))
{
lean_object* v_val_2032_; lean_object* v___x_2034_; uint8_t v_isShared_2035_; uint8_t v_isSharedCheck_2039_; 
v_val_2032_ = lean_ctor_get(v_type_x3f_2018_, 0);
v_isSharedCheck_2039_ = !lean_is_exclusive(v_type_x3f_2018_);
if (v_isSharedCheck_2039_ == 0)
{
v___x_2034_ = v_type_x3f_2018_;
v_isShared_2035_ = v_isSharedCheck_2039_;
goto v_resetjp_2033_;
}
else
{
lean_inc(v_val_2032_);
lean_dec(v_type_x3f_2018_);
v___x_2034_ = lean_box(0);
v_isShared_2035_ = v_isSharedCheck_2039_;
goto v_resetjp_2033_;
}
v_resetjp_2033_:
{
lean_object* v___x_2037_; 
if (v_isShared_2035_ == 0)
{
v___x_2037_ = v___x_2034_;
goto v_reusejp_2036_;
}
else
{
lean_object* v_reuseFailAlloc_2038_; 
v_reuseFailAlloc_2038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2038_, 0, v_val_2032_);
v___x_2037_ = v_reuseFailAlloc_2038_;
goto v_reusejp_2036_;
}
v_reusejp_2036_:
{
v___y_1980_ = v_colonEqTk_2028_;
v___y_1981_ = v___y_2019_;
v___y_1982_ = v_a_2026_;
v___y_1983_ = v___x_2030_;
v___y_1984_ = v_a_2025_;
v___y_1985_ = v_a_2022_;
v___y_1986_ = v___x_2037_;
goto v___jp_1979_;
}
}
}
else
{
lean_object* v___x_2031_; 
v___x_2031_ = lean_box(0);
v___y_1980_ = v_colonEqTk_2028_;
v___y_1981_ = v___y_2019_;
v___y_1982_ = v_a_2026_;
v___y_1983_ = v___x_2030_;
v___y_1984_ = v_a_2025_;
v___y_1985_ = v_a_2022_;
v___y_1986_ = v___x_2031_;
goto v___jp_1979_;
}
}
else
{
lean_dec(v_a_2022_);
lean_dec(v_type_x3f_2018_);
lean_dec(v_x_1971_);
return v___x_2024_;
}
}
else
{
lean_dec(v_type_x3f_2018_);
lean_dec(v_typeAscriptionTk_x3f_2017_);
lean_dec(v_x_1971_);
return v___x_2021_;
}
}
}
v___jp_1979_:
{
lean_object* v___x_1987_; 
v___x_1987_ = l_Lean_Fmt_fmt_x3f(v___y_1986_, v___y_1981_, v___y_1982_);
if (lean_ptr_tag(v___x_1987_) == 0)
{
lean_object* v_a_1988_; lean_object* v_a_1989_; lean_object* v___x_1990_; 
v_a_1988_ = lean_ctor_get(v___x_1987_, 0);
lean_inc(v_a_1988_);
v_a_1989_ = lean_ctor_get(v___x_1987_, 1);
lean_inc(v_a_1989_);
lean_dec_ref_known(v___x_1987_, 2);
v___x_1990_ = l_Lean_Fmt_fmt(v___y_1980_, v___y_1981_, v_a_1989_);
if (lean_ptr_tag(v___x_1990_) == 0)
{
lean_object* v_a_1991_; lean_object* v_a_1992_; lean_object* v___x_1993_; 
v_a_1991_ = lean_ctor_get(v___x_1990_, 0);
lean_inc(v_a_1991_);
v_a_1992_ = lean_ctor_get(v___x_1990_, 1);
lean_inc(v_a_1992_);
lean_dec_ref_known(v___x_1990_, 2);
v___x_1993_ = l_Lean_Fmt_fmt(v___y_1983_, v___y_1981_, v_a_1992_);
if (lean_ptr_tag(v___x_1993_) == 0)
{
lean_object* v_a_1994_; lean_object* v_a_1995_; lean_object* v___x_1997_; uint8_t v_isShared_1998_; uint8_t v_isSharedCheck_2009_; 
v_a_1994_ = lean_ctor_get(v___x_1993_, 0);
v_a_1995_ = lean_ctor_get(v___x_1993_, 1);
v_isSharedCheck_2009_ = !lean_is_exclusive(v___x_1993_);
if (v_isSharedCheck_2009_ == 0)
{
v___x_1997_ = v___x_1993_;
v_isShared_1998_ = v_isSharedCheck_2009_;
goto v_resetjp_1996_;
}
else
{
lean_inc(v_a_1995_);
lean_inc(v_a_1994_);
lean_dec(v___x_1993_);
v___x_1997_ = lean_box(0);
v_isShared_1998_ = v_isSharedCheck_2009_;
goto v_resetjp_1996_;
}
v_resetjp_1996_:
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; uint8_t v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2007_; 
v___x_1999_ = lean_unsigned_to_nat(1u);
v___x_2000_ = lean_mk_empty_array_with_capacity(v___x_1999_);
v___x_2001_ = lean_array_push(v___x_2000_, v___y_1985_);
v___x_2002_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__2));
v___x_2003_ = l_Lean_Fmt_Layouts_localSignature(v___x_2001_, v___x_2002_, v___y_1984_, v_a_1988_);
lean_dec_ref(v___x_2001_);
v___x_2004_ = 0;
v___x_2005_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_2003_, v_a_1991_, v_a_1994_, v___x_2004_);
if (v_isShared_1998_ == 0)
{
lean_ctor_set(v___x_1997_, 0, v___x_2005_);
v___x_2007_ = v___x_1997_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v___x_2005_);
lean_ctor_set(v_reuseFailAlloc_2008_, 1, v_a_1995_);
v___x_2007_ = v_reuseFailAlloc_2008_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
return v___x_2007_;
}
}
}
else
{
lean_dec(v_a_1991_);
lean_dec(v_a_1988_);
lean_dec_ref(v___y_1985_);
lean_dec_ref(v___y_1984_);
return v___x_1993_;
}
}
else
{
lean_dec(v_a_1988_);
lean_dec_ref(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec(v___y_1983_);
return v___x_1990_;
}
}
else
{
lean_dec_ref(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec(v___y_1983_);
lean_dec(v___y_1980_);
return v___x_1987_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLetIdDeclNoBinders___boxed(lean_object* v_x_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_){
_start:
{
lean_object* v_res_2068_; 
v_res_2068_ = l_Lean_Fmt_fmtLetIdDeclNoBinders(v_x_2065_, v_a_2066_, v_a_2067_);
lean_dec_ref(v_a_2066_);
return v_res_2068_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1(){
_start:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; 
v___x_2075_ = l_Lean_Fmt_fmtAttribute;
v___x_2076_ = ((lean_object*)(l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1));
v___x_2077_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___closed__1));
v___x_2078_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLetIdDeclNoBinders___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2075_, v___x_2076_, v___x_2077_, v___x_2078_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___boxed(lean_object* v_a_2081_){
_start:
{
lean_object* v_res_2082_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1();
v_res_2082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2082_, 0, _res.v0);
}
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReassign(lean_object* v_x_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_){
_start:
{
lean_object* v___x_2098_; uint8_t v___x_2099_; 
v___x_2098_ = ((lean_object*)(l_Lean_Fmt_fmtDoReassign___closed__1));
lean_inc(v_x_2095_);
v___x_2099_ = l_Lean_Syntax_isOfKind(v_x_2095_, v___x_2098_);
if (v___x_2099_ == 0)
{
lean_object* v___x_2100_; lean_object* v___x_2101_; 
lean_dec(v_x_2095_);
v___x_2100_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2101_, 0, v___x_2100_);
lean_ctor_set(v___x_2101_, 1, v_a_2097_);
return v___x_2101_;
}
else
{
lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; uint8_t v___x_2105_; 
v___x_2102_ = lean_unsigned_to_nat(0u);
v___x_2103_ = l_Lean_Syntax_getArg(v_x_2095_, v___x_2102_);
lean_dec(v_x_2095_);
v___x_2104_ = ((lean_object*)(l_Lean_Fmt_fmtLetIdDeclNoBinders___closed__1));
lean_inc(v___x_2103_);
v___x_2105_ = l_Lean_Syntax_isOfKind(v___x_2103_, v___x_2104_);
if (v___x_2105_ == 0)
{
lean_object* v___x_2106_; uint8_t v___x_2107_; 
v___x_2106_ = ((lean_object*)(l_Lean_Fmt_fmtDoReassign___closed__3));
lean_inc(v___x_2103_);
v___x_2107_ = l_Lean_Syntax_isOfKind(v___x_2103_, v___x_2106_);
if (v___x_2107_ == 0)
{
lean_object* v___x_2108_; lean_object* v___x_2109_; 
lean_dec(v___x_2103_);
v___x_2108_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2108_);
lean_ctor_set(v___x_2109_, 1, v_a_2097_);
return v___x_2109_;
}
else
{
lean_object* v___x_2110_; 
v___x_2110_ = l_Lean_Fmt_fmt(v___x_2103_, v_a_2096_, v_a_2097_);
return v___x_2110_;
}
}
else
{
lean_object* v___x_2111_; 
v___x_2111_ = l_Lean_Fmt_fmt(v___x_2103_, v_a_2096_, v_a_2097_);
return v___x_2111_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReassign___boxed(lean_object* v_x_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_){
_start:
{
lean_object* v_res_2115_; 
v_res_2115_ = l_Lean_Fmt_fmtDoReassign(v_x_2112_, v_a_2113_, v_a_2114_);
lean_dec_ref(v_a_2113_);
return v_res_2115_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1(){
_start:
{
lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; 
v___x_2122_ = l_Lean_Fmt_fmtAttribute;
v___x_2123_ = ((lean_object*)(l_Lean_Fmt_fmtDoReassign___closed__1));
v___x_2124_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___closed__1));
v___x_2125_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoReassign___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2122_, v___x_2123_, v___x_2124_, v___x_2125_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___boxed(lean_object* v_a_2128_){
_start:
{
lean_object* v_res_2129_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1();
v_res_2129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2129_, 0, _res.v0);
}
return v_res_2129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReassignArrow(lean_object* v_x_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_){
_start:
{
lean_object* v___x_2139_; uint8_t v___x_2140_; 
v___x_2139_ = ((lean_object*)(l_Lean_Fmt_fmtDoReassignArrow___closed__1));
lean_inc(v_x_2136_);
v___x_2140_ = l_Lean_Syntax_isOfKind(v_x_2136_, v___x_2139_);
if (v___x_2140_ == 0)
{
lean_object* v___x_2141_; lean_object* v___x_2142_; 
lean_dec(v_x_2136_);
v___x_2141_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2142_, 0, v___x_2141_);
lean_ctor_set(v___x_2142_, 1, v_a_2138_);
return v___x_2142_;
}
else
{
lean_object* v___x_2143_; lean_object* v_decl_2144_; lean_object* v___x_2145_; uint8_t v___x_2146_; 
v___x_2143_ = lean_unsigned_to_nat(0u);
v_decl_2144_ = l_Lean_Syntax_getArg(v_x_2136_, v___x_2143_);
lean_dec(v_x_2136_);
v___x_2145_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__1));
lean_inc(v_decl_2144_);
v___x_2146_ = l_Lean_Syntax_isOfKind(v_decl_2144_, v___x_2145_);
if (v___x_2146_ == 0)
{
lean_object* v___x_2147_; uint8_t v___x_2148_; 
v___x_2147_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoPatDecl___closed__1));
lean_inc(v_decl_2144_);
v___x_2148_ = l_Lean_Syntax_isOfKind(v_decl_2144_, v___x_2147_);
if (v___x_2148_ == 0)
{
lean_object* v___x_2149_; lean_object* v___x_2150_; 
lean_dec(v_decl_2144_);
v___x_2149_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2150_, 0, v___x_2149_);
lean_ctor_set(v___x_2150_, 1, v_a_2138_);
return v___x_2150_;
}
else
{
lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
v___x_2151_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElseLike___closed__0));
v___x_2152_ = lean_box(0);
v___x_2153_ = l_Lean_Fmt_fmtWithDoPatDecl(v___x_2151_, v___x_2152_, v_decl_2144_, v_a_2137_, v_a_2138_);
return v___x_2153_;
}
}
else
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2154_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetElseLike___closed__0));
v___x_2155_ = lean_box(0);
v___x_2156_ = l_Lean_Fmt_fmtWithDoIdDecl(v___x_2154_, v___x_2155_, v_decl_2144_, v_a_2137_, v_a_2138_);
return v___x_2156_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoReassignArrow___boxed(lean_object* v_x_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_){
_start:
{
lean_object* v_res_2160_; 
v_res_2160_ = l_Lean_Fmt_fmtDoReassignArrow(v_x_2157_, v_a_2158_, v_a_2159_);
lean_dec_ref(v_a_2158_);
return v_res_2160_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1(){
_start:
{
lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2167_ = l_Lean_Fmt_fmtAttribute;
v___x_2168_ = ((lean_object*)(l_Lean_Fmt_fmtDoReassignArrow___closed__1));
v___x_2169_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___closed__1));
v___x_2170_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoReassignArrow___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2167_, v___x_2168_, v___x_2169_, v___x_2170_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___boxed(lean_object* v_a_2173_){
_start:
{
lean_object* v_res_2174_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1();
v_res_2174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2174_, 0, _res.v0);
}
return v_res_2174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfProp(lean_object* v_x_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_){
_start:
{
lean_object* v___x_2184_; uint8_t v___x_2185_; lean_object* v___y_2187_; lean_object* v___y_2188_; lean_object* v___y_2189_; lean_object* v___y_2190_; lean_object* v___y_2191_; lean_object* v_h_x3f_2212_; lean_object* v_colonTk_x3f_2213_; lean_object* v___y_2214_; lean_object* v___y_2215_; 
v___x_2184_ = ((lean_object*)(l_Lean_Fmt_fmtDoIfProp___closed__1));
lean_inc(v_x_2181_);
v___x_2185_ = l_Lean_Syntax_isOfKind(v_x_2181_, v___x_2184_);
if (v___x_2185_ == 0)
{
lean_object* v___x_2227_; lean_object* v___x_2228_; 
lean_dec(v_x_2181_);
v___x_2227_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2227_);
lean_ctor_set(v___x_2228_, 1, v_a_2183_);
return v___x_2228_;
}
else
{
lean_object* v___x_2229_; lean_object* v___x_2230_; uint8_t v___x_2231_; 
v___x_2229_ = lean_unsigned_to_nat(0u);
v___x_2230_ = l_Lean_Syntax_getArg(v_x_2181_, v___x_2229_);
v___x_2231_ = l_Lean_Syntax_isNone(v___x_2230_);
if (v___x_2231_ == 0)
{
lean_object* v___x_2232_; uint8_t v___x_2233_; 
v___x_2232_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_2230_);
v___x_2233_ = l_Lean_Syntax_matchesNull(v___x_2230_, v___x_2232_);
if (v___x_2233_ == 0)
{
lean_object* v___x_2234_; lean_object* v___x_2235_; 
lean_dec(v___x_2230_);
lean_dec(v_x_2181_);
v___x_2234_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2235_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2235_, 0, v___x_2234_);
lean_ctor_set(v___x_2235_, 1, v_a_2183_);
return v___x_2235_;
}
else
{
lean_object* v_h_x3f_2236_; lean_object* v___x_2237_; lean_object* v_colonTk_x3f_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v_h_x3f_2236_ = l_Lean_Syntax_getArg(v___x_2230_, v___x_2229_);
v___x_2237_ = lean_unsigned_to_nat(1u);
v_colonTk_x3f_2238_ = l_Lean_Syntax_getArg(v___x_2230_, v___x_2237_);
lean_dec(v___x_2230_);
v___x_2239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2239_, 0, v_h_x3f_2236_);
v___x_2240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2240_, 0, v_colonTk_x3f_2238_);
v_h_x3f_2212_ = v___x_2239_;
v_colonTk_x3f_2213_ = v___x_2240_;
v___y_2214_ = v_a_2182_;
v___y_2215_ = v_a_2183_;
goto v___jp_2211_;
}
}
else
{
lean_object* v___x_2241_; 
lean_dec(v___x_2230_);
v___x_2241_ = lean_box(0);
v_h_x3f_2212_ = v___x_2241_;
v_colonTk_x3f_2213_ = v___x_2241_;
v___y_2214_ = v_a_2182_;
v___y_2215_ = v_a_2183_;
goto v___jp_2211_;
}
}
v___jp_2186_:
{
lean_object* v___x_2192_; 
v___x_2192_ = l_Lean_Fmt_fmt_x3f(v___y_2191_, v___y_2190_, v___y_2189_);
if (lean_ptr_tag(v___x_2192_) == 0)
{
lean_object* v_a_2193_; lean_object* v_a_2194_; lean_object* v___x_2195_; 
v_a_2193_ = lean_ctor_get(v___x_2192_, 0);
lean_inc(v_a_2193_);
v_a_2194_ = lean_ctor_get(v___x_2192_, 1);
lean_inc(v_a_2194_);
lean_dec_ref_known(v___x_2192_, 2);
v___x_2195_ = l_Lean_Fmt_fmt_x3f(v___y_2188_, v___y_2190_, v_a_2194_);
if (lean_ptr_tag(v___x_2195_) == 0)
{
lean_object* v_a_2196_; lean_object* v_a_2197_; lean_object* v___x_2198_; 
v_a_2196_ = lean_ctor_get(v___x_2195_, 0);
lean_inc(v_a_2196_);
v_a_2197_ = lean_ctor_get(v___x_2195_, 1);
lean_inc(v_a_2197_);
lean_dec_ref_known(v___x_2195_, 2);
v___x_2198_ = l_Lean_Fmt_fmt(v___y_2187_, v___y_2190_, v_a_2197_);
if (lean_ptr_tag(v___x_2198_) == 0)
{
lean_object* v_a_2199_; lean_object* v_a_2200_; lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2210_; 
v_a_2199_ = lean_ctor_get(v___x_2198_, 0);
v_a_2200_ = lean_ctor_get(v___x_2198_, 1);
v_isSharedCheck_2210_ = !lean_is_exclusive(v___x_2198_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2202_ = v___x_2198_;
v_isShared_2203_ = v_isSharedCheck_2210_;
goto v_resetjp_2201_;
}
else
{
lean_inc(v_a_2200_);
lean_inc(v_a_2199_);
lean_dec(v___x_2198_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2210_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
uint8_t v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2206_; lean_object* v___x_2208_; 
v___x_2204_ = 0;
v___x_2205_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2205_, 0, v___x_2185_);
lean_ctor_set_uint8(v___x_2205_, 1, v___x_2204_);
lean_ctor_set_uint8(v___x_2205_, 2, v___x_2185_);
lean_ctor_set_uint8(v___x_2205_, 3, v___x_2185_);
v___x_2206_ = l_Lean_Fmt_Layouts_typeAscription(v_a_2193_, v_a_2196_, v_a_2199_, v___x_2205_);
lean_dec_ref_known(v___x_2205_, 0);
if (v_isShared_2203_ == 0)
{
lean_ctor_set(v___x_2202_, 0, v___x_2206_);
v___x_2208_ = v___x_2202_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v___x_2206_);
lean_ctor_set(v_reuseFailAlloc_2209_, 1, v_a_2200_);
v___x_2208_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
return v___x_2208_;
}
}
}
else
{
lean_dec(v_a_2196_);
lean_dec(v_a_2193_);
return v___x_2198_;
}
}
else
{
lean_dec(v_a_2193_);
lean_dec(v___y_2187_);
return v___x_2195_;
}
}
else
{
lean_dec(v___y_2188_);
lean_dec(v___y_2187_);
return v___x_2192_;
}
}
v___jp_2211_:
{
lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___x_2216_ = lean_unsigned_to_nat(1u);
v___x_2217_ = l_Lean_Syntax_getArg(v_x_2181_, v___x_2216_);
lean_dec(v_x_2181_);
if (!lean_is_scalar(v_h_x3f_2212_))
{
lean_object* v_val_2219_; lean_object* v___x_2221_; uint8_t v_isShared_2222_; uint8_t v_isSharedCheck_2226_; 
v_val_2219_ = lean_ctor_get(v_h_x3f_2212_, 0);
v_isSharedCheck_2226_ = !lean_is_exclusive(v_h_x3f_2212_);
if (v_isSharedCheck_2226_ == 0)
{
v___x_2221_ = v_h_x3f_2212_;
v_isShared_2222_ = v_isSharedCheck_2226_;
goto v_resetjp_2220_;
}
else
{
lean_inc(v_val_2219_);
lean_dec(v_h_x3f_2212_);
v___x_2221_ = lean_box(0);
v_isShared_2222_ = v_isSharedCheck_2226_;
goto v_resetjp_2220_;
}
v_resetjp_2220_:
{
lean_object* v___x_2224_; 
if (v_isShared_2222_ == 0)
{
v___x_2224_ = v___x_2221_;
goto v_reusejp_2223_;
}
else
{
lean_object* v_reuseFailAlloc_2225_; 
v_reuseFailAlloc_2225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2225_, 0, v_val_2219_);
v___x_2224_ = v_reuseFailAlloc_2225_;
goto v_reusejp_2223_;
}
v_reusejp_2223_:
{
v___y_2187_ = v___x_2217_;
v___y_2188_ = v_colonTk_x3f_2213_;
v___y_2189_ = v___y_2215_;
v___y_2190_ = v___y_2214_;
v___y_2191_ = v___x_2224_;
goto v___jp_2186_;
}
}
}
else
{
lean_object* v___x_2218_; 
v___x_2218_ = lean_box(0);
v___y_2187_ = v___x_2217_;
v___y_2188_ = v_colonTk_x3f_2213_;
v___y_2189_ = v___y_2215_;
v___y_2190_ = v___y_2214_;
v___y_2191_ = v___x_2218_;
goto v___jp_2186_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfProp___boxed(lean_object* v_x_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_){
_start:
{
lean_object* v_res_2245_; 
v_res_2245_ = l_Lean_Fmt_fmtDoIfProp(v_x_2242_, v_a_2243_, v_a_2244_);
lean_dec_ref(v_a_2243_);
return v_res_2245_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1(){
_start:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v___x_2252_ = l_Lean_Fmt_fmtAttribute;
v___x_2253_ = ((lean_object*)(l_Lean_Fmt_fmtDoIfProp___closed__1));
v___x_2254_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___closed__1));
v___x_2255_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoIfProp___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2252_, v___x_2253_, v___x_2254_, v___x_2255_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___boxed(lean_object* v_a_2258_){
_start:
{
lean_object* v_res_2259_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1();
v_res_2259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2259_, 0, _res.v0);
}
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfLetLike(lean_object* v_letTk_2260_, lean_object* v_pat_2261_, lean_object* v_sepTk_2262_, lean_object* v_value_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_){
_start:
{
lean_object* v___x_2266_; 
v___x_2266_ = l_Lean_Fmt_fmt(v_letTk_2260_, v_a_2264_, v_a_2265_);
if (lean_ptr_tag(v___x_2266_) == 0)
{
lean_object* v_a_2267_; lean_object* v_a_2268_; lean_object* v___x_2269_; 
v_a_2267_ = lean_ctor_get(v___x_2266_, 0);
lean_inc(v_a_2267_);
v_a_2268_ = lean_ctor_get(v___x_2266_, 1);
lean_inc(v_a_2268_);
lean_dec_ref_known(v___x_2266_, 2);
v___x_2269_ = l_Lean_Fmt_fmt(v_pat_2261_, v_a_2264_, v_a_2268_);
if (lean_ptr_tag(v___x_2269_) == 0)
{
lean_object* v_a_2270_; lean_object* v_a_2271_; lean_object* v___x_2272_; 
v_a_2270_ = lean_ctor_get(v___x_2269_, 0);
lean_inc(v_a_2270_);
v_a_2271_ = lean_ctor_get(v___x_2269_, 1);
lean_inc(v_a_2271_);
lean_dec_ref_known(v___x_2269_, 2);
v___x_2272_ = l_Lean_Fmt_fmt(v_sepTk_2262_, v_a_2264_, v_a_2271_);
if (lean_ptr_tag(v___x_2272_) == 0)
{
lean_object* v_a_2273_; lean_object* v_a_2274_; lean_object* v___x_2275_; 
v_a_2273_ = lean_ctor_get(v___x_2272_, 0);
lean_inc(v_a_2273_);
v_a_2274_ = lean_ctor_get(v___x_2272_, 1);
lean_inc(v_a_2274_);
lean_dec_ref_known(v___x_2272_, 2);
v___x_2275_ = l_Lean_Fmt_fmt(v_value_2263_, v_a_2264_, v_a_2274_);
if (lean_ptr_tag(v___x_2275_) == 0)
{
lean_object* v_a_2276_; lean_object* v_a_2277_; lean_object* v___x_2279_; uint8_t v_isShared_2280_; uint8_t v_isSharedCheck_2288_; 
v_a_2276_ = lean_ctor_get(v___x_2275_, 0);
v_a_2277_ = lean_ctor_get(v___x_2275_, 1);
v_isSharedCheck_2288_ = !lean_is_exclusive(v___x_2275_);
if (v_isSharedCheck_2288_ == 0)
{
v___x_2279_ = v___x_2275_;
v_isShared_2280_ = v_isSharedCheck_2288_;
goto v_resetjp_2278_;
}
else
{
lean_inc(v_a_2277_);
lean_inc(v_a_2276_);
lean_dec(v___x_2275_);
v___x_2279_ = lean_box(0);
v_isShared_2280_ = v_isSharedCheck_2288_;
goto v_resetjp_2278_;
}
v_resetjp_2278_:
{
uint8_t v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2286_; 
v___x_2281_ = 0;
v___x_2282_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_2270_, v_a_2273_, v_a_2276_, v___x_2281_);
v___x_2283_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_2284_ = l_Lean_Fmt_Layouts_letDecl(v_a_2267_, v___x_2283_, v___x_2282_, v___x_2281_);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 0, v___x_2284_);
v___x_2286_ = v___x_2279_;
goto v_reusejp_2285_;
}
else
{
lean_object* v_reuseFailAlloc_2287_; 
v_reuseFailAlloc_2287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2287_, 0, v___x_2284_);
lean_ctor_set(v_reuseFailAlloc_2287_, 1, v_a_2277_);
v___x_2286_ = v_reuseFailAlloc_2287_;
goto v_reusejp_2285_;
}
v_reusejp_2285_:
{
return v___x_2286_;
}
}
}
else
{
lean_dec(v_a_2273_);
lean_dec(v_a_2270_);
lean_dec(v_a_2267_);
return v___x_2275_;
}
}
else
{
lean_dec(v_a_2270_);
lean_dec(v_a_2267_);
lean_dec(v_value_2263_);
return v___x_2272_;
}
}
else
{
lean_dec(v_a_2267_);
lean_dec(v_value_2263_);
lean_dec(v_sepTk_2262_);
return v___x_2269_;
}
}
else
{
lean_dec(v_value_2263_);
lean_dec(v_sepTk_2262_);
lean_dec(v_pat_2261_);
return v___x_2266_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfLetLike___boxed(lean_object* v_letTk_2289_, lean_object* v_pat_2290_, lean_object* v_sepTk_2291_, lean_object* v_value_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_){
_start:
{
lean_object* v_res_2295_; 
v_res_2295_ = l_Lean_Fmt_fmtDoIfLetLike(v_letTk_2289_, v_pat_2290_, v_sepTk_2291_, v_value_2292_, v_a_2293_, v_a_2294_);
lean_dec_ref(v_a_2293_);
return v_res_2295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfLet(lean_object* v_x_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_){
_start:
{
lean_object* v___x_2317_; uint8_t v___x_2318_; 
v___x_2317_ = ((lean_object*)(l_Lean_Fmt_fmtDoIfLet___closed__1));
lean_inc(v_x_2314_);
v___x_2318_ = l_Lean_Syntax_isOfKind(v_x_2314_, v___x_2317_);
if (v___x_2318_ == 0)
{
lean_object* v___x_2319_; lean_object* v___x_2320_; 
lean_dec(v_x_2314_);
v___x_2319_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2320_, 0, v___x_2319_);
lean_ctor_set(v___x_2320_, 1, v_a_2316_);
return v___x_2320_;
}
else
{
lean_object* v___x_2321_; lean_object* v_letTk_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; 
v___x_2321_ = lean_unsigned_to_nat(0u);
v_letTk_2322_ = l_Lean_Syntax_getArg(v_x_2314_, v___x_2321_);
v___x_2323_ = lean_unsigned_to_nat(1u);
v___x_2324_ = l_Lean_Syntax_getArg(v_x_2314_, v___x_2323_);
v___x_2325_ = lean_unsigned_to_nat(2u);
v___x_2326_ = l_Lean_Syntax_getArg(v_x_2314_, v___x_2325_);
lean_dec(v_x_2314_);
v___x_2327_ = ((lean_object*)(l_Lean_Fmt_fmtDoIfLet___closed__3));
lean_inc(v___x_2326_);
v___x_2328_ = l_Lean_Syntax_isOfKind(v___x_2326_, v___x_2327_);
if (v___x_2328_ == 0)
{
lean_object* v___x_2329_; uint8_t v___x_2330_; 
v___x_2329_ = ((lean_object*)(l_Lean_Fmt_fmtDoIfLet___closed__5));
lean_inc(v___x_2326_);
v___x_2330_ = l_Lean_Syntax_isOfKind(v___x_2326_, v___x_2329_);
if (v___x_2330_ == 0)
{
lean_object* v___x_2331_; lean_object* v___x_2332_; 
lean_dec(v___x_2326_);
lean_dec(v___x_2324_);
lean_dec(v_letTk_2322_);
v___x_2331_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2332_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2332_, 0, v___x_2331_);
lean_ctor_set(v___x_2332_, 1, v_a_2316_);
return v___x_2332_;
}
else
{
lean_object* v_leftArrowTk_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; 
v_leftArrowTk_2333_ = l_Lean_Syntax_getArg(v___x_2326_, v___x_2321_);
v___x_2334_ = l_Lean_Syntax_getArg(v___x_2326_, v___x_2323_);
lean_dec(v___x_2326_);
v___x_2335_ = l_Lean_Fmt_fmtDoIfLetLike(v_letTk_2322_, v___x_2324_, v_leftArrowTk_2333_, v___x_2334_, v_a_2315_, v_a_2316_);
return v___x_2335_;
}
}
else
{
lean_object* v_colonEqTk_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
v_colonEqTk_2336_ = l_Lean_Syntax_getArg(v___x_2326_, v___x_2321_);
v___x_2337_ = l_Lean_Syntax_getArg(v___x_2326_, v___x_2323_);
lean_dec(v___x_2326_);
v___x_2338_ = l_Lean_Fmt_fmtDoIfLetLike(v_letTk_2322_, v___x_2324_, v_colonEqTk_2336_, v___x_2337_, v_a_2315_, v_a_2316_);
return v___x_2338_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIfLet___boxed(lean_object* v_x_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_){
_start:
{
lean_object* v_res_2342_; 
v_res_2342_ = l_Lean_Fmt_fmtDoIfLet(v_x_2339_, v_a_2340_, v_a_2341_);
lean_dec_ref(v_a_2340_);
return v_res_2342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1(){
_start:
{
lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2349_ = l_Lean_Fmt_fmtAttribute;
v___x_2350_ = ((lean_object*)(l_Lean_Fmt_fmtDoIfLet___closed__1));
v___x_2351_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___closed__1));
v___x_2352_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoIfLet___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2349_, v___x_2350_, v___x_2351_, v___x_2352_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___boxed(lean_object* v_a_2355_){
_start:
{
lean_object* v_res_2356_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1();
v_res_2356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2356_, 0, _res.v0);
}
return v_res_2356_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__4(size_t v_sz_2357_, size_t v_i_2358_, lean_object* v_bs_2359_){
_start:
{
uint8_t v___x_2360_; 
v___x_2360_ = lean_usize_dec_lt(v_i_2358_, v_sz_2357_);
if (v___x_2360_ == 0)
{
return v_bs_2359_;
}
else
{
lean_object* v_v_2361_; lean_object* v_snd_2362_; lean_object* v_fst_2363_; lean_object* v___x_2364_; lean_object* v_bs_x27_2365_; size_t v___x_2366_; size_t v___x_2367_; lean_object* v___x_2368_; 
v_v_2361_ = lean_array_uget_borrowed(v_bs_2359_, v_i_2358_);
v_snd_2362_ = lean_ctor_get(v_v_2361_, 1);
v_fst_2363_ = lean_ctor_get(v_snd_2362_, 0);
lean_inc(v_fst_2363_);
v___x_2364_ = lean_unsigned_to_nat(0u);
v_bs_x27_2365_ = lean_array_uset(v_bs_2359_, v_i_2358_, v___x_2364_);
v___x_2366_ = ((size_t)1ULL);
v___x_2367_ = lean_usize_add(v_i_2358_, v___x_2366_);
v___x_2368_ = lean_array_uset(v_bs_x27_2365_, v_i_2358_, v_fst_2363_);
v_i_2358_ = v___x_2367_;
v_bs_2359_ = v___x_2368_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__4___boxed(lean_object* v_sz_2370_, lean_object* v_i_2371_, lean_object* v_bs_2372_){
_start:
{
size_t v_sz_boxed_2373_; size_t v_i_boxed_2374_; lean_object* v_res_2375_; 
v_sz_boxed_2373_ = lean_unbox_usize(v_sz_2370_);
lean_dec(v_sz_2370_);
v_i_boxed_2374_ = lean_unbox_usize(v_i_2371_);
lean_dec(v_i_2371_);
v_res_2375_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__4(v_sz_boxed_2373_, v_i_boxed_2374_, v_bs_2372_);
return v_res_2375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__1(size_t v_sz_2376_, size_t v_i_2377_, lean_object* v_bs_2378_){
_start:
{
uint8_t v___x_2379_; 
v___x_2379_ = lean_usize_dec_lt(v_i_2377_, v_sz_2376_);
if (v___x_2379_ == 0)
{
return v_bs_2378_;
}
else
{
lean_object* v_v_2380_; lean_object* v_snd_2381_; lean_object* v_snd_2382_; lean_object* v_snd_2383_; lean_object* v_snd_2384_; lean_object* v___x_2385_; lean_object* v_bs_x27_2386_; size_t v___x_2387_; size_t v___x_2388_; lean_object* v___x_2389_; 
v_v_2380_ = lean_array_uget_borrowed(v_bs_2378_, v_i_2377_);
v_snd_2381_ = lean_ctor_get(v_v_2380_, 1);
v_snd_2382_ = lean_ctor_get(v_snd_2381_, 1);
v_snd_2383_ = lean_ctor_get(v_snd_2382_, 1);
v_snd_2384_ = lean_ctor_get(v_snd_2383_, 1);
lean_inc(v_snd_2384_);
v___x_2385_ = lean_unsigned_to_nat(0u);
v_bs_x27_2386_ = lean_array_uset(v_bs_2378_, v_i_2377_, v___x_2385_);
v___x_2387_ = ((size_t)1ULL);
v___x_2388_ = lean_usize_add(v_i_2377_, v___x_2387_);
v___x_2389_ = lean_array_uset(v_bs_x27_2386_, v_i_2377_, v_snd_2384_);
v_i_2377_ = v___x_2388_;
v_bs_2378_ = v___x_2389_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__1___boxed(lean_object* v_sz_2391_, lean_object* v_i_2392_, lean_object* v_bs_2393_){
_start:
{
size_t v_sz_boxed_2394_; size_t v_i_boxed_2395_; lean_object* v_res_2396_; 
v_sz_boxed_2394_ = lean_unbox_usize(v_sz_2391_);
lean_dec(v_sz_2391_);
v_i_boxed_2395_ = lean_unbox_usize(v_i_2392_);
lean_dec(v_i_2392_);
v_res_2396_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__1(v_sz_boxed_2394_, v_i_boxed_2395_, v_bs_2393_);
return v_res_2396_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__0(size_t v_sz_2397_, size_t v_i_2398_, lean_object* v_bs_2399_){
_start:
{
uint8_t v___x_2400_; 
v___x_2400_ = lean_usize_dec_lt(v_i_2398_, v_sz_2397_);
if (v___x_2400_ == 0)
{
lean_object* v___x_2401_; 
v___x_2401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2401_, 0, v_bs_2399_);
return v___x_2401_;
}
else
{
lean_object* v_v_2402_; lean_object* v___x_2403_; uint8_t v___x_2404_; 
v_v_2402_ = lean_array_uget(v_bs_2399_, v_i_2398_);
v___x_2403_ = ((lean_object*)(l_Lean_Fmt_fmtDoLetRec___closed__3));
lean_inc(v_v_2402_);
v___x_2404_ = l_Lean_Syntax_isOfKind(v_v_2402_, v___x_2403_);
if (v___x_2404_ == 0)
{
lean_object* v___x_2405_; 
lean_dec(v_v_2402_);
lean_dec_ref(v_bs_2399_);
v___x_2405_ = lean_box(0);
return v___x_2405_;
}
else
{
lean_object* v___x_2406_; lean_object* v___x_2407_; uint8_t v___x_2408_; 
v___x_2406_ = lean_unsigned_to_nat(0u);
v___x_2407_ = l_Lean_Syntax_getArg(v_v_2402_, v___x_2406_);
lean_inc(v___x_2407_);
v___x_2408_ = l_Lean_Syntax_isOfKind(v___x_2407_, v___x_2403_);
if (v___x_2408_ == 0)
{
lean_object* v___x_2409_; 
lean_dec(v___x_2407_);
lean_dec(v_v_2402_);
lean_dec_ref(v_bs_2399_);
v___x_2409_ = lean_box(0);
return v___x_2409_;
}
else
{
lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v_bs_x27_2413_; lean_object* v_elseIfElseTks_2414_; lean_object* v_elseIfIfTks_2415_; lean_object* v_elseIfConds_2416_; lean_object* v_elseIfThenTks_2417_; lean_object* v_elseIfBlocks_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; size_t v___x_2423_; size_t v___x_2424_; lean_object* v___x_2425_; 
v___x_2410_ = lean_unsigned_to_nat(1u);
v___x_2411_ = lean_unsigned_to_nat(2u);
v___x_2412_ = lean_unsigned_to_nat(3u);
v_bs_x27_2413_ = lean_array_uset(v_bs_2399_, v_i_2398_, v___x_2406_);
v_elseIfElseTks_2414_ = l_Lean_Syntax_getArg(v___x_2407_, v___x_2406_);
v_elseIfIfTks_2415_ = l_Lean_Syntax_getArg(v___x_2407_, v___x_2410_);
lean_dec(v___x_2407_);
v_elseIfConds_2416_ = l_Lean_Syntax_getArg(v_v_2402_, v___x_2410_);
v_elseIfThenTks_2417_ = l_Lean_Syntax_getArg(v_v_2402_, v___x_2411_);
v_elseIfBlocks_2418_ = l_Lean_Syntax_getArg(v_v_2402_, v___x_2412_);
lean_dec(v_v_2402_);
v___x_2419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2419_, 0, v_elseIfThenTks_2417_);
lean_ctor_set(v___x_2419_, 1, v_elseIfBlocks_2418_);
v___x_2420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2420_, 0, v_elseIfConds_2416_);
lean_ctor_set(v___x_2420_, 1, v___x_2419_);
v___x_2421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2421_, 0, v_elseIfIfTks_2415_);
lean_ctor_set(v___x_2421_, 1, v___x_2420_);
v___x_2422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2422_, 0, v_elseIfElseTks_2414_);
lean_ctor_set(v___x_2422_, 1, v___x_2421_);
v___x_2423_ = ((size_t)1ULL);
v___x_2424_ = lean_usize_add(v_i_2398_, v___x_2423_);
v___x_2425_ = lean_array_uset(v_bs_x27_2413_, v_i_2398_, v___x_2422_);
v_i_2398_ = v___x_2424_;
v_bs_2399_ = v___x_2425_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__0___boxed(lean_object* v_sz_2427_, lean_object* v_i_2428_, lean_object* v_bs_2429_){
_start:
{
size_t v_sz_boxed_2430_; size_t v_i_boxed_2431_; lean_object* v_res_2432_; 
v_sz_boxed_2430_ = lean_unbox_usize(v_sz_2427_);
lean_dec(v_sz_2427_);
v_i_boxed_2431_ = lean_unbox_usize(v_i_2428_);
lean_dec(v_i_2428_);
v_res_2432_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__0(v_sz_boxed_2430_, v_i_boxed_2431_, v_bs_2429_);
return v_res_2432_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtDoIf_spec__6(lean_object* v_as_2433_, size_t v_sz_2434_, size_t v_i_2435_, lean_object* v_b_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
uint8_t v___x_2439_; 
v___x_2439_ = lean_usize_dec_lt(v_i_2435_, v_sz_2434_);
if (v___x_2439_ == 0)
{
lean_object* v___x_2440_; 
v___x_2440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2440_, 0, v_b_2436_);
lean_ctor_set(v___x_2440_, 1, v___y_2438_);
return v___x_2440_;
}
else
{
lean_object* v_snd_2441_; lean_object* v_snd_2442_; lean_object* v_snd_2443_; lean_object* v_snd_2444_; lean_object* v_fst_2445_; lean_object* v___x_2447_; uint8_t v_isShared_2448_; uint8_t v_isSharedCheck_2614_; 
v_snd_2441_ = lean_ctor_get(v_b_2436_, 1);
lean_inc(v_snd_2441_);
v_snd_2442_ = lean_ctor_get(v_snd_2441_, 1);
lean_inc(v_snd_2442_);
v_snd_2443_ = lean_ctor_get(v_snd_2442_, 1);
lean_inc(v_snd_2443_);
v_snd_2444_ = lean_ctor_get(v_snd_2443_, 1);
lean_inc(v_snd_2444_);
v_fst_2445_ = lean_ctor_get(v_b_2436_, 0);
v_isSharedCheck_2614_ = !lean_is_exclusive(v_b_2436_);
if (v_isSharedCheck_2614_ == 0)
{
lean_object* v_unused_2615_; 
v_unused_2615_ = lean_ctor_get(v_b_2436_, 1);
lean_dec(v_unused_2615_);
v___x_2447_ = v_b_2436_;
v_isShared_2448_ = v_isSharedCheck_2614_;
goto v_resetjp_2446_;
}
else
{
lean_inc(v_fst_2445_);
lean_dec(v_b_2436_);
v___x_2447_ = lean_box(0);
v_isShared_2448_ = v_isSharedCheck_2614_;
goto v_resetjp_2446_;
}
v_resetjp_2446_:
{
lean_object* v_fst_2449_; lean_object* v___x_2451_; uint8_t v_isShared_2452_; uint8_t v_isSharedCheck_2612_; 
v_fst_2449_ = lean_ctor_get(v_snd_2441_, 0);
v_isSharedCheck_2612_ = !lean_is_exclusive(v_snd_2441_);
if (v_isSharedCheck_2612_ == 0)
{
lean_object* v_unused_2613_; 
v_unused_2613_ = lean_ctor_get(v_snd_2441_, 1);
lean_dec(v_unused_2613_);
v___x_2451_ = v_snd_2441_;
v_isShared_2452_ = v_isSharedCheck_2612_;
goto v_resetjp_2450_;
}
else
{
lean_inc(v_fst_2449_);
lean_dec(v_snd_2441_);
v___x_2451_ = lean_box(0);
v_isShared_2452_ = v_isSharedCheck_2612_;
goto v_resetjp_2450_;
}
v_resetjp_2450_:
{
lean_object* v_fst_2453_; lean_object* v___x_2455_; uint8_t v_isShared_2456_; uint8_t v_isSharedCheck_2610_; 
v_fst_2453_ = lean_ctor_get(v_snd_2442_, 0);
v_isSharedCheck_2610_ = !lean_is_exclusive(v_snd_2442_);
if (v_isSharedCheck_2610_ == 0)
{
lean_object* v_unused_2611_; 
v_unused_2611_ = lean_ctor_get(v_snd_2442_, 1);
lean_dec(v_unused_2611_);
v___x_2455_ = v_snd_2442_;
v_isShared_2456_ = v_isSharedCheck_2610_;
goto v_resetjp_2454_;
}
else
{
lean_inc(v_fst_2453_);
lean_dec(v_snd_2442_);
v___x_2455_ = lean_box(0);
v_isShared_2456_ = v_isSharedCheck_2610_;
goto v_resetjp_2454_;
}
v_resetjp_2454_:
{
lean_object* v_fst_2457_; lean_object* v___x_2459_; uint8_t v_isShared_2460_; uint8_t v_isSharedCheck_2608_; 
v_fst_2457_ = lean_ctor_get(v_snd_2443_, 0);
v_isSharedCheck_2608_ = !lean_is_exclusive(v_snd_2443_);
if (v_isSharedCheck_2608_ == 0)
{
lean_object* v_unused_2609_; 
v_unused_2609_ = lean_ctor_get(v_snd_2443_, 1);
lean_dec(v_unused_2609_);
v___x_2459_ = v_snd_2443_;
v_isShared_2460_ = v_isSharedCheck_2608_;
goto v_resetjp_2458_;
}
else
{
lean_inc(v_fst_2457_);
lean_dec(v_snd_2443_);
v___x_2459_ = lean_box(0);
v_isShared_2460_ = v_isSharedCheck_2608_;
goto v_resetjp_2458_;
}
v_resetjp_2458_:
{
lean_object* v_array_2461_; lean_object* v_start_2462_; lean_object* v_stop_2463_; uint8_t v___x_2464_; 
v_array_2461_ = lean_ctor_get(v_snd_2444_, 0);
v_start_2462_ = lean_ctor_get(v_snd_2444_, 1);
v_stop_2463_ = lean_ctor_get(v_snd_2444_, 2);
v___x_2464_ = lean_nat_dec_lt(v_start_2462_, v_stop_2463_);
if (v___x_2464_ == 0)
{
lean_object* v___x_2466_; 
if (v_isShared_2460_ == 0)
{
v___x_2466_ = v___x_2459_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2477_; 
v_reuseFailAlloc_2477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2477_, 0, v_fst_2457_);
lean_ctor_set(v_reuseFailAlloc_2477_, 1, v_snd_2444_);
v___x_2466_ = v_reuseFailAlloc_2477_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
lean_object* v___x_2468_; 
if (v_isShared_2456_ == 0)
{
lean_ctor_set(v___x_2455_, 1, v___x_2466_);
v___x_2468_ = v___x_2455_;
goto v_reusejp_2467_;
}
else
{
lean_object* v_reuseFailAlloc_2476_; 
v_reuseFailAlloc_2476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2476_, 0, v_fst_2453_);
lean_ctor_set(v_reuseFailAlloc_2476_, 1, v___x_2466_);
v___x_2468_ = v_reuseFailAlloc_2476_;
goto v_reusejp_2467_;
}
v_reusejp_2467_:
{
lean_object* v___x_2470_; 
if (v_isShared_2452_ == 0)
{
lean_ctor_set(v___x_2451_, 1, v___x_2468_);
v___x_2470_ = v___x_2451_;
goto v_reusejp_2469_;
}
else
{
lean_object* v_reuseFailAlloc_2475_; 
v_reuseFailAlloc_2475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2475_, 0, v_fst_2449_);
lean_ctor_set(v_reuseFailAlloc_2475_, 1, v___x_2468_);
v___x_2470_ = v_reuseFailAlloc_2475_;
goto v_reusejp_2469_;
}
v_reusejp_2469_:
{
lean_object* v___x_2472_; 
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 1, v___x_2470_);
v___x_2472_ = v___x_2447_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v_fst_2445_);
lean_ctor_set(v_reuseFailAlloc_2474_, 1, v___x_2470_);
v___x_2472_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
lean_object* v___x_2473_; 
v___x_2473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2472_);
lean_ctor_set(v___x_2473_, 1, v___y_2438_);
return v___x_2473_;
}
}
}
}
}
else
{
lean_object* v___x_2479_; uint8_t v_isShared_2480_; uint8_t v_isSharedCheck_2604_; 
lean_inc(v_stop_2463_);
lean_inc(v_start_2462_);
lean_inc_ref(v_array_2461_);
v_isSharedCheck_2604_ = !lean_is_exclusive(v_snd_2444_);
if (v_isSharedCheck_2604_ == 0)
{
lean_object* v_unused_2605_; lean_object* v_unused_2606_; lean_object* v_unused_2607_; 
v_unused_2605_ = lean_ctor_get(v_snd_2444_, 2);
lean_dec(v_unused_2605_);
v_unused_2606_ = lean_ctor_get(v_snd_2444_, 1);
lean_dec(v_unused_2606_);
v_unused_2607_ = lean_ctor_get(v_snd_2444_, 0);
lean_dec(v_unused_2607_);
v___x_2479_ = v_snd_2444_;
v_isShared_2480_ = v_isSharedCheck_2604_;
goto v_resetjp_2478_;
}
else
{
lean_dec(v_snd_2444_);
v___x_2479_ = lean_box(0);
v_isShared_2480_ = v_isSharedCheck_2604_;
goto v_resetjp_2478_;
}
v_resetjp_2478_:
{
lean_object* v_array_2481_; lean_object* v_start_2482_; lean_object* v_stop_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2488_; 
v_array_2481_ = lean_ctor_get(v_fst_2457_, 0);
v_start_2482_ = lean_ctor_get(v_fst_2457_, 1);
v_stop_2483_ = lean_ctor_get(v_fst_2457_, 2);
v___x_2484_ = lean_array_fget(v_array_2461_, v_start_2462_);
v___x_2485_ = lean_unsigned_to_nat(1u);
v___x_2486_ = lean_nat_add(v_start_2462_, v___x_2485_);
lean_dec(v_start_2462_);
if (v_isShared_2480_ == 0)
{
lean_ctor_set(v___x_2479_, 1, v___x_2486_);
v___x_2488_ = v___x_2479_;
goto v_reusejp_2487_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v_array_2461_);
lean_ctor_set(v_reuseFailAlloc_2603_, 1, v___x_2486_);
lean_ctor_set(v_reuseFailAlloc_2603_, 2, v_stop_2463_);
v___x_2488_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2487_;
}
v_reusejp_2487_:
{
uint8_t v___x_2489_; 
v___x_2489_ = lean_nat_dec_lt(v_start_2482_, v_stop_2483_);
if (v___x_2489_ == 0)
{
lean_object* v___x_2491_; 
lean_dec(v___x_2484_);
if (v_isShared_2460_ == 0)
{
lean_ctor_set(v___x_2459_, 1, v___x_2488_);
v___x_2491_ = v___x_2459_;
goto v_reusejp_2490_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v_fst_2457_);
lean_ctor_set(v_reuseFailAlloc_2502_, 1, v___x_2488_);
v___x_2491_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2490_;
}
v_reusejp_2490_:
{
lean_object* v___x_2493_; 
if (v_isShared_2456_ == 0)
{
lean_ctor_set(v___x_2455_, 1, v___x_2491_);
v___x_2493_ = v___x_2455_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2501_; 
v_reuseFailAlloc_2501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2501_, 0, v_fst_2453_);
lean_ctor_set(v_reuseFailAlloc_2501_, 1, v___x_2491_);
v___x_2493_ = v_reuseFailAlloc_2501_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
lean_object* v___x_2495_; 
if (v_isShared_2452_ == 0)
{
lean_ctor_set(v___x_2451_, 1, v___x_2493_);
v___x_2495_ = v___x_2451_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2500_; 
v_reuseFailAlloc_2500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2500_, 0, v_fst_2449_);
lean_ctor_set(v_reuseFailAlloc_2500_, 1, v___x_2493_);
v___x_2495_ = v_reuseFailAlloc_2500_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
lean_object* v___x_2497_; 
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 1, v___x_2495_);
v___x_2497_ = v___x_2447_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v_fst_2445_);
lean_ctor_set(v_reuseFailAlloc_2499_, 1, v___x_2495_);
v___x_2497_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2496_;
}
v_reusejp_2496_:
{
lean_object* v___x_2498_; 
v___x_2498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2498_, 0, v___x_2497_);
lean_ctor_set(v___x_2498_, 1, v___y_2438_);
return v___x_2498_;
}
}
}
}
}
else
{
lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2599_; 
lean_inc(v_stop_2483_);
lean_inc(v_start_2482_);
lean_inc_ref(v_array_2481_);
v_isSharedCheck_2599_ = !lean_is_exclusive(v_fst_2457_);
if (v_isSharedCheck_2599_ == 0)
{
lean_object* v_unused_2600_; lean_object* v_unused_2601_; lean_object* v_unused_2602_; 
v_unused_2600_ = lean_ctor_get(v_fst_2457_, 2);
lean_dec(v_unused_2600_);
v_unused_2601_ = lean_ctor_get(v_fst_2457_, 1);
lean_dec(v_unused_2601_);
v_unused_2602_ = lean_ctor_get(v_fst_2457_, 0);
lean_dec(v_unused_2602_);
v___x_2504_ = v_fst_2457_;
v_isShared_2505_ = v_isSharedCheck_2599_;
goto v_resetjp_2503_;
}
else
{
lean_dec(v_fst_2457_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2599_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
lean_object* v_array_2506_; lean_object* v_start_2507_; lean_object* v_stop_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2512_; 
v_array_2506_ = lean_ctor_get(v_fst_2453_, 0);
v_start_2507_ = lean_ctor_get(v_fst_2453_, 1);
v_stop_2508_ = lean_ctor_get(v_fst_2453_, 2);
v___x_2509_ = lean_array_fget(v_array_2481_, v_start_2482_);
v___x_2510_ = lean_nat_add(v_start_2482_, v___x_2485_);
lean_dec(v_start_2482_);
if (v_isShared_2505_ == 0)
{
lean_ctor_set(v___x_2504_, 1, v___x_2510_);
v___x_2512_ = v___x_2504_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v_array_2481_);
lean_ctor_set(v_reuseFailAlloc_2598_, 1, v___x_2510_);
lean_ctor_set(v_reuseFailAlloc_2598_, 2, v_stop_2483_);
v___x_2512_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
uint8_t v___x_2513_; 
v___x_2513_ = lean_nat_dec_lt(v_start_2507_, v_stop_2508_);
if (v___x_2513_ == 0)
{
lean_object* v___x_2515_; 
lean_dec(v___x_2509_);
lean_dec(v___x_2484_);
if (v_isShared_2460_ == 0)
{
lean_ctor_set(v___x_2459_, 1, v___x_2488_);
lean_ctor_set(v___x_2459_, 0, v___x_2512_);
v___x_2515_ = v___x_2459_;
goto v_reusejp_2514_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v___x_2512_);
lean_ctor_set(v_reuseFailAlloc_2526_, 1, v___x_2488_);
v___x_2515_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2514_;
}
v_reusejp_2514_:
{
lean_object* v___x_2517_; 
if (v_isShared_2456_ == 0)
{
lean_ctor_set(v___x_2455_, 1, v___x_2515_);
v___x_2517_ = v___x_2455_;
goto v_reusejp_2516_;
}
else
{
lean_object* v_reuseFailAlloc_2525_; 
v_reuseFailAlloc_2525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2525_, 0, v_fst_2453_);
lean_ctor_set(v_reuseFailAlloc_2525_, 1, v___x_2515_);
v___x_2517_ = v_reuseFailAlloc_2525_;
goto v_reusejp_2516_;
}
v_reusejp_2516_:
{
lean_object* v___x_2519_; 
if (v_isShared_2452_ == 0)
{
lean_ctor_set(v___x_2451_, 1, v___x_2517_);
v___x_2519_ = v___x_2451_;
goto v_reusejp_2518_;
}
else
{
lean_object* v_reuseFailAlloc_2524_; 
v_reuseFailAlloc_2524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2524_, 0, v_fst_2449_);
lean_ctor_set(v_reuseFailAlloc_2524_, 1, v___x_2517_);
v___x_2519_ = v_reuseFailAlloc_2524_;
goto v_reusejp_2518_;
}
v_reusejp_2518_:
{
lean_object* v___x_2521_; 
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 1, v___x_2519_);
v___x_2521_ = v___x_2447_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v_fst_2445_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v___x_2519_);
v___x_2521_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
lean_object* v___x_2522_; 
v___x_2522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2522_, 0, v___x_2521_);
lean_ctor_set(v___x_2522_, 1, v___y_2438_);
return v___x_2522_;
}
}
}
}
}
else
{
lean_object* v___x_2528_; uint8_t v_isShared_2529_; uint8_t v_isSharedCheck_2594_; 
lean_inc(v_stop_2508_);
lean_inc(v_start_2507_);
lean_inc_ref(v_array_2506_);
v_isSharedCheck_2594_ = !lean_is_exclusive(v_fst_2453_);
if (v_isSharedCheck_2594_ == 0)
{
lean_object* v_unused_2595_; lean_object* v_unused_2596_; lean_object* v_unused_2597_; 
v_unused_2595_ = lean_ctor_get(v_fst_2453_, 2);
lean_dec(v_unused_2595_);
v_unused_2596_ = lean_ctor_get(v_fst_2453_, 1);
lean_dec(v_unused_2596_);
v_unused_2597_ = lean_ctor_get(v_fst_2453_, 0);
lean_dec(v_unused_2597_);
v___x_2528_ = v_fst_2453_;
v_isShared_2529_ = v_isSharedCheck_2594_;
goto v_resetjp_2527_;
}
else
{
lean_dec(v_fst_2453_);
v___x_2528_ = lean_box(0);
v_isShared_2529_ = v_isSharedCheck_2594_;
goto v_resetjp_2527_;
}
v_resetjp_2527_:
{
lean_object* v_array_2530_; lean_object* v_start_2531_; lean_object* v_stop_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2536_; 
v_array_2530_ = lean_ctor_get(v_fst_2449_, 0);
v_start_2531_ = lean_ctor_get(v_fst_2449_, 1);
v_stop_2532_ = lean_ctor_get(v_fst_2449_, 2);
v___x_2533_ = lean_array_fget(v_array_2506_, v_start_2507_);
v___x_2534_ = lean_nat_add(v_start_2507_, v___x_2485_);
lean_dec(v_start_2507_);
if (v_isShared_2529_ == 0)
{
lean_ctor_set(v___x_2528_, 1, v___x_2534_);
v___x_2536_ = v___x_2528_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_array_2506_);
lean_ctor_set(v_reuseFailAlloc_2593_, 1, v___x_2534_);
lean_ctor_set(v_reuseFailAlloc_2593_, 2, v_stop_2508_);
v___x_2536_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
uint8_t v___x_2537_; 
v___x_2537_ = lean_nat_dec_lt(v_start_2531_, v_stop_2532_);
if (v___x_2537_ == 0)
{
lean_object* v___x_2539_; 
lean_dec(v___x_2533_);
lean_dec(v___x_2509_);
lean_dec(v___x_2484_);
if (v_isShared_2460_ == 0)
{
lean_ctor_set(v___x_2459_, 1, v___x_2488_);
lean_ctor_set(v___x_2459_, 0, v___x_2512_);
v___x_2539_ = v___x_2459_;
goto v_reusejp_2538_;
}
else
{
lean_object* v_reuseFailAlloc_2550_; 
v_reuseFailAlloc_2550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2550_, 0, v___x_2512_);
lean_ctor_set(v_reuseFailAlloc_2550_, 1, v___x_2488_);
v___x_2539_ = v_reuseFailAlloc_2550_;
goto v_reusejp_2538_;
}
v_reusejp_2538_:
{
lean_object* v___x_2541_; 
if (v_isShared_2456_ == 0)
{
lean_ctor_set(v___x_2455_, 1, v___x_2539_);
lean_ctor_set(v___x_2455_, 0, v___x_2536_);
v___x_2541_ = v___x_2455_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2549_; 
v_reuseFailAlloc_2549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2549_, 0, v___x_2536_);
lean_ctor_set(v_reuseFailAlloc_2549_, 1, v___x_2539_);
v___x_2541_ = v_reuseFailAlloc_2549_;
goto v_reusejp_2540_;
}
v_reusejp_2540_:
{
lean_object* v___x_2543_; 
if (v_isShared_2452_ == 0)
{
lean_ctor_set(v___x_2451_, 1, v___x_2541_);
v___x_2543_ = v___x_2451_;
goto v_reusejp_2542_;
}
else
{
lean_object* v_reuseFailAlloc_2548_; 
v_reuseFailAlloc_2548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2548_, 0, v_fst_2449_);
lean_ctor_set(v_reuseFailAlloc_2548_, 1, v___x_2541_);
v___x_2543_ = v_reuseFailAlloc_2548_;
goto v_reusejp_2542_;
}
v_reusejp_2542_:
{
lean_object* v___x_2545_; 
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 1, v___x_2543_);
v___x_2545_ = v___x_2447_;
goto v_reusejp_2544_;
}
else
{
lean_object* v_reuseFailAlloc_2547_; 
v_reuseFailAlloc_2547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2547_, 0, v_fst_2445_);
lean_ctor_set(v_reuseFailAlloc_2547_, 1, v___x_2543_);
v___x_2545_ = v_reuseFailAlloc_2547_;
goto v_reusejp_2544_;
}
v_reusejp_2544_:
{
lean_object* v___x_2546_; 
v___x_2546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2546_, 0, v___x_2545_);
lean_ctor_set(v___x_2546_, 1, v___y_2438_);
return v___x_2546_;
}
}
}
}
}
else
{
lean_object* v___x_2552_; uint8_t v_isShared_2553_; uint8_t v_isSharedCheck_2589_; 
lean_inc(v_stop_2532_);
lean_inc(v_start_2531_);
lean_inc_ref(v_array_2530_);
v_isSharedCheck_2589_ = !lean_is_exclusive(v_fst_2449_);
if (v_isSharedCheck_2589_ == 0)
{
lean_object* v_unused_2590_; lean_object* v_unused_2591_; lean_object* v_unused_2592_; 
v_unused_2590_ = lean_ctor_get(v_fst_2449_, 2);
lean_dec(v_unused_2590_);
v_unused_2591_ = lean_ctor_get(v_fst_2449_, 1);
lean_dec(v_unused_2591_);
v_unused_2592_ = lean_ctor_get(v_fst_2449_, 0);
lean_dec(v_unused_2592_);
v___x_2552_ = v_fst_2449_;
v_isShared_2553_ = v_isSharedCheck_2589_;
goto v_resetjp_2551_;
}
else
{
lean_dec(v_fst_2449_);
v___x_2552_ = lean_box(0);
v_isShared_2553_ = v_isSharedCheck_2589_;
goto v_resetjp_2551_;
}
v_resetjp_2551_:
{
lean_object* v___x_2554_; 
v___x_2554_ = l_Lean_Fmt_fmt(v___x_2533_, v___y_2437_, v___y_2438_);
if (lean_ptr_tag(v___x_2554_) == 0)
{
lean_object* v_a_2555_; lean_object* v_a_2556_; lean_object* v_a_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2561_; 
v_a_2555_ = lean_ctor_get(v___x_2554_, 0);
lean_inc(v_a_2555_);
v_a_2556_ = lean_ctor_get(v___x_2554_, 1);
lean_inc(v_a_2556_);
lean_dec_ref_known(v___x_2554_, 2);
v_a_2557_ = lean_array_uget_borrowed(v_as_2433_, v_i_2435_);
v___x_2558_ = lean_array_fget(v_array_2530_, v_start_2531_);
v___x_2559_ = lean_nat_add(v_start_2531_, v___x_2485_);
lean_dec(v_start_2531_);
if (v_isShared_2553_ == 0)
{
lean_ctor_set(v___x_2552_, 1, v___x_2559_);
v___x_2561_ = v___x_2552_;
goto v_reusejp_2560_;
}
else
{
lean_object* v_reuseFailAlloc_2579_; 
v_reuseFailAlloc_2579_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2579_, 0, v_array_2530_);
lean_ctor_set(v_reuseFailAlloc_2579_, 1, v___x_2559_);
lean_ctor_set(v_reuseFailAlloc_2579_, 2, v_stop_2532_);
v___x_2561_ = v_reuseFailAlloc_2579_;
goto v_reusejp_2560_;
}
v_reusejp_2560_:
{
lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2565_; 
lean_inc(v_a_2557_);
v___x_2562_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2562_, 0, v_a_2557_);
lean_ctor_set(v___x_2562_, 1, v___x_2558_);
lean_ctor_set(v___x_2562_, 2, v_a_2555_);
lean_ctor_set(v___x_2562_, 3, v___x_2509_);
lean_ctor_set(v___x_2562_, 4, v___x_2484_);
v___x_2563_ = lean_array_push(v_fst_2445_, v___x_2562_);
if (v_isShared_2460_ == 0)
{
lean_ctor_set(v___x_2459_, 1, v___x_2488_);
lean_ctor_set(v___x_2459_, 0, v___x_2512_);
v___x_2565_ = v___x_2459_;
goto v_reusejp_2564_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v___x_2512_);
lean_ctor_set(v_reuseFailAlloc_2578_, 1, v___x_2488_);
v___x_2565_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2564_;
}
v_reusejp_2564_:
{
lean_object* v___x_2567_; 
if (v_isShared_2456_ == 0)
{
lean_ctor_set(v___x_2455_, 1, v___x_2565_);
lean_ctor_set(v___x_2455_, 0, v___x_2536_);
v___x_2567_ = v___x_2455_;
goto v_reusejp_2566_;
}
else
{
lean_object* v_reuseFailAlloc_2577_; 
v_reuseFailAlloc_2577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2577_, 0, v___x_2536_);
lean_ctor_set(v_reuseFailAlloc_2577_, 1, v___x_2565_);
v___x_2567_ = v_reuseFailAlloc_2577_;
goto v_reusejp_2566_;
}
v_reusejp_2566_:
{
lean_object* v___x_2569_; 
if (v_isShared_2452_ == 0)
{
lean_ctor_set(v___x_2451_, 1, v___x_2567_);
lean_ctor_set(v___x_2451_, 0, v___x_2561_);
v___x_2569_ = v___x_2451_;
goto v_reusejp_2568_;
}
else
{
lean_object* v_reuseFailAlloc_2576_; 
v_reuseFailAlloc_2576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2576_, 0, v___x_2561_);
lean_ctor_set(v_reuseFailAlloc_2576_, 1, v___x_2567_);
v___x_2569_ = v_reuseFailAlloc_2576_;
goto v_reusejp_2568_;
}
v_reusejp_2568_:
{
lean_object* v___x_2571_; 
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 1, v___x_2569_);
lean_ctor_set(v___x_2447_, 0, v___x_2563_);
v___x_2571_ = v___x_2447_;
goto v_reusejp_2570_;
}
else
{
lean_object* v_reuseFailAlloc_2575_; 
v_reuseFailAlloc_2575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2575_, 0, v___x_2563_);
lean_ctor_set(v_reuseFailAlloc_2575_, 1, v___x_2569_);
v___x_2571_ = v_reuseFailAlloc_2575_;
goto v_reusejp_2570_;
}
v_reusejp_2570_:
{
size_t v___x_2572_; size_t v___x_2573_; 
v___x_2572_ = ((size_t)1ULL);
v___x_2573_ = lean_usize_add(v_i_2435_, v___x_2572_);
v_i_2435_ = v___x_2573_;
v_b_2436_ = v___x_2571_;
v___y_2438_ = v_a_2556_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_a_2580_; lean_object* v_a_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2588_; 
lean_del_object(v___x_2552_);
lean_dec_ref(v___x_2536_);
lean_dec(v_stop_2532_);
lean_dec(v_start_2531_);
lean_dec_ref(v_array_2530_);
lean_dec_ref(v___x_2512_);
lean_dec(v___x_2509_);
lean_dec_ref(v___x_2488_);
lean_dec(v___x_2484_);
lean_del_object(v___x_2459_);
lean_del_object(v___x_2455_);
lean_del_object(v___x_2451_);
lean_del_object(v___x_2447_);
lean_dec(v_fst_2445_);
v_a_2580_ = lean_ctor_get(v___x_2554_, 0);
v_a_2581_ = lean_ctor_get(v___x_2554_, 1);
v_isSharedCheck_2588_ = !lean_is_exclusive(v___x_2554_);
if (v_isSharedCheck_2588_ == 0)
{
v___x_2583_ = v___x_2554_;
v_isShared_2584_ = v_isSharedCheck_2588_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_a_2581_);
lean_inc(v_a_2580_);
lean_dec(v___x_2554_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2588_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v___x_2586_; 
if (v_isShared_2584_ == 0)
{
v___x_2586_ = v___x_2583_;
goto v_reusejp_2585_;
}
else
{
lean_object* v_reuseFailAlloc_2587_; 
v_reuseFailAlloc_2587_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2587_, 0, v_a_2580_);
lean_ctor_set(v_reuseFailAlloc_2587_, 1, v_a_2581_);
v___x_2586_ = v_reuseFailAlloc_2587_;
goto v_reusejp_2585_;
}
v_reusejp_2585_:
{
return v___x_2586_;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtDoIf_spec__6___boxed(lean_object* v_as_2616_, lean_object* v_sz_2617_, lean_object* v_i_2618_, lean_object* v_b_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_){
_start:
{
size_t v_sz_boxed_2622_; size_t v_i_boxed_2623_; lean_object* v_res_2624_; 
v_sz_boxed_2622_ = lean_unbox_usize(v_sz_2617_);
lean_dec(v_sz_2617_);
v_i_boxed_2623_ = lean_unbox_usize(v_i_2618_);
lean_dec(v_i_2618_);
v_res_2624_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtDoIf_spec__6(v_as_2616_, v_sz_boxed_2622_, v_i_boxed_2623_, v_b_2619_, v___y_2620_, v___y_2621_);
lean_dec_ref(v___y_2620_);
lean_dec_ref(v_as_2616_);
return v_res_2624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__3(size_t v_sz_2625_, size_t v_i_2626_, lean_object* v_bs_2627_){
_start:
{
uint8_t v___x_2628_; 
v___x_2628_ = lean_usize_dec_lt(v_i_2626_, v_sz_2625_);
if (v___x_2628_ == 0)
{
return v_bs_2627_;
}
else
{
lean_object* v_v_2629_; lean_object* v_snd_2630_; lean_object* v_snd_2631_; lean_object* v_fst_2632_; lean_object* v___x_2633_; lean_object* v_bs_x27_2634_; size_t v___x_2635_; size_t v___x_2636_; lean_object* v___x_2637_; 
v_v_2629_ = lean_array_uget_borrowed(v_bs_2627_, v_i_2626_);
v_snd_2630_ = lean_ctor_get(v_v_2629_, 1);
v_snd_2631_ = lean_ctor_get(v_snd_2630_, 1);
v_fst_2632_ = lean_ctor_get(v_snd_2631_, 0);
lean_inc(v_fst_2632_);
v___x_2633_ = lean_unsigned_to_nat(0u);
v_bs_x27_2634_ = lean_array_uset(v_bs_2627_, v_i_2626_, v___x_2633_);
v___x_2635_ = ((size_t)1ULL);
v___x_2636_ = lean_usize_add(v_i_2626_, v___x_2635_);
v___x_2637_ = lean_array_uset(v_bs_x27_2634_, v_i_2626_, v_fst_2632_);
v_i_2626_ = v___x_2636_;
v_bs_2627_ = v___x_2637_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__3___boxed(lean_object* v_sz_2639_, lean_object* v_i_2640_, lean_object* v_bs_2641_){
_start:
{
size_t v_sz_boxed_2642_; size_t v_i_boxed_2643_; lean_object* v_res_2644_; 
v_sz_boxed_2642_ = lean_unbox_usize(v_sz_2639_);
lean_dec(v_sz_2639_);
v_i_boxed_2643_ = lean_unbox_usize(v_i_2640_);
lean_dec(v_i_2640_);
v_res_2644_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__3(v_sz_boxed_2642_, v_i_boxed_2643_, v_bs_2641_);
return v_res_2644_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__2(size_t v_sz_2645_, size_t v_i_2646_, lean_object* v_bs_2647_){
_start:
{
uint8_t v___x_2648_; 
v___x_2648_ = lean_usize_dec_lt(v_i_2646_, v_sz_2645_);
if (v___x_2648_ == 0)
{
return v_bs_2647_;
}
else
{
lean_object* v_v_2649_; lean_object* v_snd_2650_; lean_object* v_snd_2651_; lean_object* v_snd_2652_; lean_object* v_fst_2653_; lean_object* v___x_2654_; lean_object* v_bs_x27_2655_; size_t v___x_2656_; size_t v___x_2657_; lean_object* v___x_2658_; 
v_v_2649_ = lean_array_uget_borrowed(v_bs_2647_, v_i_2646_);
v_snd_2650_ = lean_ctor_get(v_v_2649_, 1);
v_snd_2651_ = lean_ctor_get(v_snd_2650_, 1);
v_snd_2652_ = lean_ctor_get(v_snd_2651_, 1);
v_fst_2653_ = lean_ctor_get(v_snd_2652_, 0);
lean_inc(v_fst_2653_);
v___x_2654_ = lean_unsigned_to_nat(0u);
v_bs_x27_2655_ = lean_array_uset(v_bs_2647_, v_i_2646_, v___x_2654_);
v___x_2656_ = ((size_t)1ULL);
v___x_2657_ = lean_usize_add(v_i_2646_, v___x_2656_);
v___x_2658_ = lean_array_uset(v_bs_x27_2655_, v_i_2646_, v_fst_2653_);
v_i_2646_ = v___x_2657_;
v_bs_2647_ = v___x_2658_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__2___boxed(lean_object* v_sz_2660_, lean_object* v_i_2661_, lean_object* v_bs_2662_){
_start:
{
size_t v_sz_boxed_2663_; size_t v_i_boxed_2664_; lean_object* v_res_2665_; 
v_sz_boxed_2663_ = lean_unbox_usize(v_sz_2660_);
lean_dec(v_sz_2660_);
v_i_boxed_2664_ = lean_unbox_usize(v_i_2661_);
lean_dec(v_i_2661_);
v_res_2665_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__2(v_sz_boxed_2663_, v_i_boxed_2664_, v_bs_2662_);
return v_res_2665_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__5(size_t v_sz_2666_, size_t v_i_2667_, lean_object* v_bs_2668_){
_start:
{
uint8_t v___x_2669_; 
v___x_2669_ = lean_usize_dec_lt(v_i_2667_, v_sz_2666_);
if (v___x_2669_ == 0)
{
return v_bs_2668_;
}
else
{
lean_object* v_v_2670_; lean_object* v_fst_2671_; lean_object* v___x_2672_; lean_object* v_bs_x27_2673_; size_t v___x_2674_; size_t v___x_2675_; lean_object* v___x_2676_; 
v_v_2670_ = lean_array_uget_borrowed(v_bs_2668_, v_i_2667_);
v_fst_2671_ = lean_ctor_get(v_v_2670_, 0);
lean_inc(v_fst_2671_);
v___x_2672_ = lean_unsigned_to_nat(0u);
v_bs_x27_2673_ = lean_array_uset(v_bs_2668_, v_i_2667_, v___x_2672_);
v___x_2674_ = ((size_t)1ULL);
v___x_2675_ = lean_usize_add(v_i_2667_, v___x_2674_);
v___x_2676_ = lean_array_uset(v_bs_x27_2673_, v_i_2667_, v_fst_2671_);
v_i_2667_ = v___x_2675_;
v_bs_2668_ = v___x_2676_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__5___boxed(lean_object* v_sz_2678_, lean_object* v_i_2679_, lean_object* v_bs_2680_){
_start:
{
size_t v_sz_boxed_2681_; size_t v_i_boxed_2682_; lean_object* v_res_2683_; 
v_sz_boxed_2681_ = lean_unbox_usize(v_sz_2678_);
lean_dec(v_sz_2678_);
v_i_boxed_2682_ = lean_unbox_usize(v_i_2679_);
lean_dec(v_i_2679_);
v_res_2683_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__5(v_sz_boxed_2681_, v_i_boxed_2682_, v_bs_2680_);
return v_res_2683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIf(lean_object* v_x_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_){
_start:
{
lean_object* v___x_2695_; uint8_t v___x_2696_; 
v___x_2695_ = ((lean_object*)(l_Lean_Fmt_fmtDoIf___closed__1));
lean_inc(v_x_2692_);
v___x_2696_ = l_Lean_Syntax_isOfKind(v_x_2692_, v___x_2695_);
if (v___x_2696_ == 0)
{
lean_object* v___x_2697_; lean_object* v___x_2698_; 
lean_dec(v_x_2692_);
v___x_2697_ = lean_box(0);
v___x_2698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2698_, 0, v___x_2697_);
lean_ctor_set(v___x_2698_, 1, v_a_2694_);
return v___x_2698_;
}
else
{
lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; size_t v_sz_2702_; size_t v___x_2703_; lean_object* v___x_2704_; 
v___x_2699_ = lean_unsigned_to_nat(4u);
v___x_2700_ = l_Lean_Syntax_getArg(v_x_2692_, v___x_2699_);
v___x_2701_ = l_Lean_Syntax_getArgs(v___x_2700_);
lean_dec(v___x_2700_);
v_sz_2702_ = lean_array_size(v___x_2701_);
v___x_2703_ = ((size_t)0ULL);
v___x_2704_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__0(v_sz_2702_, v___x_2703_, v___x_2701_);
if (!lean_is_scalar(v___x_2704_))
{
lean_object* v_val_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2802_; 
v_val_2707_ = lean_ctor_get(v___x_2704_, 0);
v_isSharedCheck_2802_ = !lean_is_exclusive(v___x_2704_);
if (v_isSharedCheck_2802_ == 0)
{
v___x_2709_ = v___x_2704_;
v_isShared_2710_ = v_isSharedCheck_2802_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_val_2707_);
lean_dec(v___x_2704_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2802_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v_ifTk_2715_; lean_object* v___x_2716_; lean_object* v_thenTk_2717_; lean_object* v___x_2718_; lean_object* v___y_2720_; lean_object* v___y_2721_; lean_object* v___y_2722_; lean_object* v___y_2723_; lean_object* v___y_2724_; size_t v_sz_2730_; lean_object* v_elseIfBlocks_2731_; lean_object* v_elseIfThenTks_2732_; lean_object* v_elseIfConds_2733_; lean_object* v_elseIfIfTks_2734_; lean_object* v_elseIfElseTks_2735_; lean_object* v_elseTk_x3f_2737_; lean_object* v_elseBody_x3f_2738_; lean_object* v___y_2739_; lean_object* v___y_2740_; lean_object* v___x_2791_; lean_object* v___x_2792_; uint8_t v___x_2793_; 
v___x_2711_ = lean_unsigned_to_nat(0u);
v___x_2712_ = lean_unsigned_to_nat(1u);
v___x_2713_ = lean_unsigned_to_nat(2u);
v___x_2714_ = lean_unsigned_to_nat(3u);
v_ifTk_2715_ = l_Lean_Syntax_getArg(v_x_2692_, v___x_2711_);
v___x_2716_ = l_Lean_Syntax_getArg(v_x_2692_, v___x_2712_);
v_thenTk_2717_ = l_Lean_Syntax_getArg(v_x_2692_, v___x_2713_);
v___x_2718_ = l_Lean_Syntax_getArg(v_x_2692_, v___x_2714_);
v_sz_2730_ = lean_array_size(v_val_2707_);
lean_inc_n(v_val_2707_, 4);
v_elseIfBlocks_2731_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__1(v_sz_2730_, v___x_2703_, v_val_2707_);
v_elseIfThenTks_2732_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__2(v_sz_2730_, v___x_2703_, v_val_2707_);
v_elseIfConds_2733_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__3(v_sz_2730_, v___x_2703_, v_val_2707_);
v_elseIfIfTks_2734_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__4(v_sz_2730_, v___x_2703_, v_val_2707_);
v_elseIfElseTks_2735_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoIf_spec__5(v_sz_2730_, v___x_2703_, v_val_2707_);
v___x_2791_ = lean_unsigned_to_nat(5u);
v___x_2792_ = l_Lean_Syntax_getArg(v_x_2692_, v___x_2791_);
lean_dec(v_x_2692_);
v___x_2793_ = l_Lean_Syntax_isNone(v___x_2792_);
if (v___x_2793_ == 0)
{
uint8_t v___x_2794_; 
lean_inc(v___x_2792_);
v___x_2794_ = l_Lean_Syntax_matchesNull(v___x_2792_, v___x_2713_);
if (v___x_2794_ == 0)
{
lean_object* v___x_2795_; lean_object* v___x_2796_; 
lean_dec(v___x_2792_);
lean_dec_ref(v_elseIfElseTks_2735_);
lean_dec_ref(v_elseIfIfTks_2734_);
lean_dec_ref(v_elseIfConds_2733_);
lean_dec_ref(v_elseIfThenTks_2732_);
lean_dec_ref(v_elseIfBlocks_2731_);
lean_dec(v___x_2718_);
lean_dec(v_thenTk_2717_);
lean_dec(v___x_2716_);
lean_dec(v_ifTk_2715_);
lean_del_object(v___x_2709_);
v___x_2795_ = lean_box(0);
v___x_2796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2795_);
lean_ctor_set(v___x_2796_, 1, v_a_2694_);
return v___x_2796_;
}
else
{
lean_object* v_elseTk_x3f_2797_; lean_object* v_elseBody_x3f_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; 
v_elseTk_x3f_2797_ = l_Lean_Syntax_getArg(v___x_2792_, v___x_2711_);
v_elseBody_x3f_2798_ = l_Lean_Syntax_getArg(v___x_2792_, v___x_2712_);
lean_dec(v___x_2792_);
v___x_2799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2799_, 0, v_elseTk_x3f_2797_);
v___x_2800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2800_, 0, v_elseBody_x3f_2798_);
v_elseTk_x3f_2737_ = v___x_2799_;
v_elseBody_x3f_2738_ = v___x_2800_;
v___y_2739_ = v_a_2693_;
v___y_2740_ = v_a_2694_;
goto v___jp_2736_;
}
}
else
{
lean_object* v___x_2801_; 
lean_dec(v___x_2792_);
v___x_2801_ = lean_box(0);
v_elseTk_x3f_2737_ = v___x_2801_;
v_elseBody_x3f_2738_ = v___x_2801_;
v___y_2739_ = v_a_2693_;
v___y_2740_ = v_a_2694_;
goto v___jp_2736_;
}
v___jp_2719_:
{
lean_object* v___x_2725_; lean_object* v___x_2727_; 
v___x_2725_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2725_, 0, v_ifTk_2715_);
lean_ctor_set(v___x_2725_, 1, v___y_2722_);
lean_ctor_set(v___x_2725_, 2, v_thenTk_2717_);
lean_ctor_set(v___x_2725_, 3, v___x_2718_);
lean_ctor_set(v___x_2725_, 4, v___y_2721_);
lean_ctor_set(v___x_2725_, 5, v___y_2723_);
lean_ctor_set(v___x_2725_, 6, v___y_2724_);
if (v_isShared_2710_ == 0)
{
lean_ctor_set(v___x_2709_, 0, v___x_2725_);
v___x_2727_ = v___x_2709_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v___x_2725_);
v___x_2727_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
lean_object* v___x_2728_; 
v___x_2728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2728_, 0, v___x_2727_);
lean_ctor_set(v___x_2728_, 1, v___y_2720_);
return v___x_2728_;
}
}
v___jp_2736_:
{
lean_object* v___x_2741_; 
v___x_2741_ = l_Lean_Fmt_fmt(v___x_2716_, v___y_2739_, v___y_2740_);
if (lean_ptr_tag(v___x_2741_) == 0)
{
lean_object* v_a_2742_; lean_object* v_a_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; size_t v_sz_2757_; lean_object* v___x_2758_; 
v_a_2742_ = lean_ctor_get(v___x_2741_, 0);
lean_inc(v_a_2742_);
v_a_2743_ = lean_ctor_get(v___x_2741_, 1);
lean_inc(v_a_2743_);
lean_dec_ref_known(v___x_2741_, 2);
v___x_2744_ = ((lean_object*)(l_Lean_Fmt_fmtDoIf___closed__2));
v___x_2745_ = lean_array_get_size(v_elseIfIfTks_2734_);
v___x_2746_ = l_Array_toSubarray___redArg(v_elseIfIfTks_2734_, v___x_2711_, v___x_2745_);
v___x_2747_ = lean_array_get_size(v_elseIfConds_2733_);
v___x_2748_ = l_Array_toSubarray___redArg(v_elseIfConds_2733_, v___x_2711_, v___x_2747_);
v___x_2749_ = lean_array_get_size(v_elseIfThenTks_2732_);
v___x_2750_ = l_Array_toSubarray___redArg(v_elseIfThenTks_2732_, v___x_2711_, v___x_2749_);
v___x_2751_ = lean_array_get_size(v_elseIfBlocks_2731_);
v___x_2752_ = l_Array_toSubarray___redArg(v_elseIfBlocks_2731_, v___x_2711_, v___x_2751_);
v___x_2753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2753_, 0, v___x_2750_);
lean_ctor_set(v___x_2753_, 1, v___x_2752_);
v___x_2754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2754_, 0, v___x_2748_);
lean_ctor_set(v___x_2754_, 1, v___x_2753_);
v___x_2755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2755_, 0, v___x_2746_);
lean_ctor_set(v___x_2755_, 1, v___x_2754_);
v___x_2756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2756_, 0, v___x_2744_);
lean_ctor_set(v___x_2756_, 1, v___x_2755_);
v_sz_2757_ = lean_array_size(v_elseIfElseTks_2735_);
v___x_2758_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_fmtDoIf_spec__6(v_elseIfElseTks_2735_, v_sz_2757_, v___x_2703_, v___x_2756_, v___y_2739_, v_a_2743_);
lean_dec_ref(v_elseIfElseTks_2735_);
if (lean_ptr_tag(v___x_2758_) == 0)
{
lean_object* v_a_2759_; 
v_a_2759_ = lean_ctor_get(v___x_2758_, 0);
lean_inc(v_a_2759_);
if (!lean_is_scalar(v_elseBody_x3f_2738_))
{
lean_object* v_a_2763_; lean_object* v_fst_2764_; lean_object* v_val_2765_; lean_object* v___x_2767_; uint8_t v_isShared_2768_; uint8_t v_isSharedCheck_2772_; 
v_a_2763_ = lean_ctor_get(v___x_2758_, 1);
lean_inc(v_a_2763_);
lean_dec_ref_known(v___x_2758_, 2);
v_fst_2764_ = lean_ctor_get(v_a_2759_, 0);
lean_inc(v_fst_2764_);
lean_dec(v_a_2759_);
v_val_2765_ = lean_ctor_get(v_elseBody_x3f_2738_, 0);
v_isSharedCheck_2772_ = !lean_is_exclusive(v_elseBody_x3f_2738_);
if (v_isSharedCheck_2772_ == 0)
{
v___x_2767_ = v_elseBody_x3f_2738_;
v_isShared_2768_ = v_isSharedCheck_2772_;
goto v_resetjp_2766_;
}
else
{
lean_inc(v_val_2765_);
lean_dec(v_elseBody_x3f_2738_);
v___x_2767_ = lean_box(0);
v_isShared_2768_ = v_isSharedCheck_2772_;
goto v_resetjp_2766_;
}
v_resetjp_2766_:
{
lean_object* v___x_2770_; 
if (v_isShared_2768_ == 0)
{
v___x_2770_ = v___x_2767_;
goto v_reusejp_2769_;
}
else
{
lean_object* v_reuseFailAlloc_2771_; 
v_reuseFailAlloc_2771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2771_, 0, v_val_2765_);
v___x_2770_ = v_reuseFailAlloc_2771_;
goto v_reusejp_2769_;
}
v_reusejp_2769_:
{
v___y_2720_ = v_a_2763_;
v___y_2721_ = v_fst_2764_;
v___y_2722_ = v_a_2742_;
v___y_2723_ = v_elseTk_x3f_2737_;
v___y_2724_ = v___x_2770_;
goto v___jp_2719_;
}
}
}
else
{
lean_object* v_a_2760_; lean_object* v_fst_2761_; lean_object* v___x_2762_; 
v_a_2760_ = lean_ctor_get(v___x_2758_, 1);
lean_inc(v_a_2760_);
lean_dec_ref_known(v___x_2758_, 2);
v_fst_2761_ = lean_ctor_get(v_a_2759_, 0);
lean_inc(v_fst_2761_);
lean_dec(v_a_2759_);
v___x_2762_ = lean_box(0);
v___y_2720_ = v_a_2760_;
v___y_2721_ = v_fst_2761_;
v___y_2722_ = v_a_2742_;
v___y_2723_ = v_elseTk_x3f_2737_;
v___y_2724_ = v___x_2762_;
goto v___jp_2719_;
}
}
else
{
lean_object* v_a_2773_; lean_object* v_a_2774_; lean_object* v___x_2776_; uint8_t v_isShared_2777_; uint8_t v_isSharedCheck_2781_; 
lean_dec(v_a_2742_);
lean_dec(v_elseBody_x3f_2738_);
lean_dec(v_elseTk_x3f_2737_);
lean_dec(v___x_2718_);
lean_dec(v_thenTk_2717_);
lean_dec(v_ifTk_2715_);
lean_del_object(v___x_2709_);
v_a_2773_ = lean_ctor_get(v___x_2758_, 0);
v_a_2774_ = lean_ctor_get(v___x_2758_, 1);
v_isSharedCheck_2781_ = !lean_is_exclusive(v___x_2758_);
if (v_isSharedCheck_2781_ == 0)
{
v___x_2776_ = v___x_2758_;
v_isShared_2777_ = v_isSharedCheck_2781_;
goto v_resetjp_2775_;
}
else
{
lean_inc(v_a_2774_);
lean_inc(v_a_2773_);
lean_dec(v___x_2758_);
v___x_2776_ = lean_box(0);
v_isShared_2777_ = v_isSharedCheck_2781_;
goto v_resetjp_2775_;
}
v_resetjp_2775_:
{
lean_object* v___x_2779_; 
if (v_isShared_2777_ == 0)
{
v___x_2779_ = v___x_2776_;
goto v_reusejp_2778_;
}
else
{
lean_object* v_reuseFailAlloc_2780_; 
v_reuseFailAlloc_2780_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2780_, 0, v_a_2773_);
lean_ctor_set(v_reuseFailAlloc_2780_, 1, v_a_2774_);
v___x_2779_ = v_reuseFailAlloc_2780_;
goto v_reusejp_2778_;
}
v_reusejp_2778_:
{
return v___x_2779_;
}
}
}
}
else
{
lean_object* v_a_2782_; lean_object* v_a_2783_; lean_object* v___x_2785_; uint8_t v_isShared_2786_; uint8_t v_isSharedCheck_2790_; 
lean_dec(v_elseBody_x3f_2738_);
lean_dec(v_elseTk_x3f_2737_);
lean_dec_ref(v_elseIfElseTks_2735_);
lean_dec_ref(v_elseIfIfTks_2734_);
lean_dec_ref(v_elseIfConds_2733_);
lean_dec_ref(v_elseIfThenTks_2732_);
lean_dec_ref(v_elseIfBlocks_2731_);
lean_dec(v___x_2718_);
lean_dec(v_thenTk_2717_);
lean_dec(v_ifTk_2715_);
lean_del_object(v___x_2709_);
v_a_2782_ = lean_ctor_get(v___x_2741_, 0);
v_a_2783_ = lean_ctor_get(v___x_2741_, 1);
v_isSharedCheck_2790_ = !lean_is_exclusive(v___x_2741_);
if (v_isSharedCheck_2790_ == 0)
{
v___x_2785_ = v___x_2741_;
v_isShared_2786_ = v_isSharedCheck_2790_;
goto v_resetjp_2784_;
}
else
{
lean_inc(v_a_2783_);
lean_inc(v_a_2782_);
lean_dec(v___x_2741_);
v___x_2785_ = lean_box(0);
v_isShared_2786_ = v_isSharedCheck_2790_;
goto v_resetjp_2784_;
}
v_resetjp_2784_:
{
lean_object* v___x_2788_; 
if (v_isShared_2786_ == 0)
{
v___x_2788_ = v___x_2785_;
goto v_reusejp_2787_;
}
else
{
lean_object* v_reuseFailAlloc_2789_; 
v_reuseFailAlloc_2789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2789_, 0, v_a_2782_);
lean_ctor_set(v_reuseFailAlloc_2789_, 1, v_a_2783_);
v___x_2788_ = v_reuseFailAlloc_2789_;
goto v_reusejp_2787_;
}
v_reusejp_2787_:
{
return v___x_2788_;
}
}
}
}
}
}
else
{
lean_object* v___x_2705_; lean_object* v___x_2706_; 
lean_dec(v_x_2692_);
v___x_2705_ = lean_box(0);
v___x_2706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2706_, 0, v___x_2705_);
lean_ctor_set(v___x_2706_, 1, v_a_2694_);
return v___x_2706_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoIf___boxed(lean_object* v_x_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l_Lean_Fmt_fmtDoIf(v_x_2803_, v_a_2804_, v_a_2805_);
lean_dec_ref(v_a_2804_);
return v_res_2806_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1(){
_start:
{
lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; 
v___x_2813_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_2814_ = ((lean_object*)(l_Lean_Fmt_fmtDoIf___closed__1));
v___x_2815_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___closed__1));
v___x_2816_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoIf___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2813_, v___x_2814_, v___x_2815_, v___x_2816_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___boxed(lean_object* v_a_2819_){
_start:
{
lean_object* v_res_2820_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1();
v_res_2820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2820_, 0, _res.v0);
}
return v_res_2820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnlessLike(lean_object* v_unlessTk_2827_, lean_object* v_cond_2828_, lean_object* v_doTk_2829_, lean_object* v_seq_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_){
_start:
{
lean_object* v___x_2833_; 
v___x_2833_ = l_Lean_Fmt_fmt(v_unlessTk_2827_, v_a_2831_, v_a_2832_);
if (lean_ptr_tag(v___x_2833_) == 0)
{
lean_object* v_a_2834_; lean_object* v_a_2835_; lean_object* v___x_2836_; 
v_a_2834_ = lean_ctor_get(v___x_2833_, 0);
lean_inc(v_a_2834_);
v_a_2835_ = lean_ctor_get(v___x_2833_, 1);
lean_inc(v_a_2835_);
lean_dec_ref_known(v___x_2833_, 2);
v___x_2836_ = l_Lean_Fmt_fmt(v_cond_2828_, v_a_2831_, v_a_2835_);
if (lean_ptr_tag(v___x_2836_) == 0)
{
lean_object* v_a_2837_; lean_object* v_a_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; 
v_a_2837_ = lean_ctor_get(v___x_2836_, 0);
lean_inc(v_a_2837_);
v_a_2838_ = lean_ctor_get(v___x_2836_, 1);
lean_inc(v_a_2838_);
lean_dec_ref_known(v___x_2836_, 2);
v___x_2839_ = ((lean_object*)(l_Lean_Fmt_fmtUnlessLike___closed__0));
v___x_2840_ = l_Lean_Fmt_fmt(v_doTk_2829_, v_a_2831_, v_a_2838_);
if (lean_ptr_tag(v___x_2840_) == 0)
{
lean_object* v_a_2841_; lean_object* v_a_2842_; lean_object* v___x_2843_; 
v_a_2841_ = lean_ctor_get(v___x_2840_, 0);
lean_inc(v_a_2841_);
v_a_2842_ = lean_ctor_get(v___x_2840_, 1);
lean_inc(v_a_2842_);
lean_dec_ref_known(v___x_2840_, 2);
v___x_2843_ = l_Lean_Fmt_fmt(v_seq_2830_, v_a_2831_, v_a_2842_);
if (lean_ptr_tag(v___x_2843_) == 0)
{
lean_object* v_a_2844_; lean_object* v_a_2845_; lean_object* v___x_2847_; uint8_t v_isShared_2848_; uint8_t v_isSharedCheck_2859_; 
v_a_2844_ = lean_ctor_get(v___x_2843_, 0);
v_a_2845_ = lean_ctor_get(v___x_2843_, 1);
v_isSharedCheck_2859_ = !lean_is_exclusive(v___x_2843_);
if (v_isSharedCheck_2859_ == 0)
{
v___x_2847_ = v___x_2843_;
v_isShared_2848_ = v_isSharedCheck_2859_;
goto v_resetjp_2846_;
}
else
{
lean_inc(v_a_2845_);
lean_inc(v_a_2844_);
lean_dec(v___x_2843_);
v___x_2847_ = lean_box(0);
v_isShared_2848_ = v_isSharedCheck_2859_;
goto v_resetjp_2846_;
}
v_resetjp_2846_:
{
lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2857_; 
v___x_2849_ = lean_unsigned_to_nat(2u);
v___x_2850_ = lean_mk_empty_array_with_capacity(v___x_2849_);
v___x_2851_ = lean_array_push(v___x_2850_, v_a_2834_);
v___x_2852_ = lean_array_push(v___x_2851_, v_a_2837_);
v___x_2853_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_2852_, v___x_2839_);
v___x_2854_ = ((lean_object*)(l_Lean_Fmt_fmtUnlessLike___closed__1));
v___x_2855_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_2853_, v_a_2841_, v_a_2844_, v___x_2854_);
if (v_isShared_2848_ == 0)
{
lean_ctor_set(v___x_2847_, 0, v___x_2855_);
v___x_2857_ = v___x_2847_;
goto v_reusejp_2856_;
}
else
{
lean_object* v_reuseFailAlloc_2858_; 
v_reuseFailAlloc_2858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2858_, 0, v___x_2855_);
lean_ctor_set(v_reuseFailAlloc_2858_, 1, v_a_2845_);
v___x_2857_ = v_reuseFailAlloc_2858_;
goto v_reusejp_2856_;
}
v_reusejp_2856_:
{
return v___x_2857_;
}
}
}
else
{
lean_dec(v_a_2841_);
lean_dec(v_a_2837_);
lean_dec(v_a_2834_);
return v___x_2843_;
}
}
else
{
lean_dec(v_a_2837_);
lean_dec(v_a_2834_);
lean_dec(v_seq_2830_);
return v___x_2840_;
}
}
else
{
lean_dec(v_a_2834_);
lean_dec(v_seq_2830_);
lean_dec(v_doTk_2829_);
return v___x_2836_;
}
}
else
{
lean_dec(v_seq_2830_);
lean_dec(v_doTk_2829_);
lean_dec(v_cond_2828_);
return v___x_2833_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnlessLike___boxed(lean_object* v_unlessTk_2860_, lean_object* v_cond_2861_, lean_object* v_doTk_2862_, lean_object* v_seq_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_){
_start:
{
lean_object* v_res_2866_; 
v_res_2866_ = l_Lean_Fmt_fmtUnlessLike(v_unlessTk_2860_, v_cond_2861_, v_doTk_2862_, v_seq_2863_, v_a_2864_, v_a_2865_);
lean_dec_ref(v_a_2864_);
return v_res_2866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoUnless(lean_object* v_x_2873_, lean_object* v_a_2874_, lean_object* v_a_2875_){
_start:
{
lean_object* v___x_2876_; uint8_t v___x_2877_; 
v___x_2876_ = ((lean_object*)(l_Lean_Fmt_fmtDoUnless___closed__1));
lean_inc(v_x_2873_);
v___x_2877_ = l_Lean_Syntax_isOfKind(v_x_2873_, v___x_2876_);
if (v___x_2877_ == 0)
{
lean_object* v___x_2878_; lean_object* v___x_2879_; 
lean_dec(v_x_2873_);
v___x_2878_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2879_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2879_, 0, v___x_2878_);
lean_ctor_set(v___x_2879_, 1, v_a_2875_);
return v___x_2879_;
}
else
{
lean_object* v___x_2880_; lean_object* v_unlessTk_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v_doTk_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___x_2888_; 
v___x_2880_ = lean_unsigned_to_nat(0u);
v_unlessTk_2881_ = l_Lean_Syntax_getArg(v_x_2873_, v___x_2880_);
v___x_2882_ = lean_unsigned_to_nat(1u);
v___x_2883_ = l_Lean_Syntax_getArg(v_x_2873_, v___x_2882_);
v___x_2884_ = lean_unsigned_to_nat(2u);
v_doTk_2885_ = l_Lean_Syntax_getArg(v_x_2873_, v___x_2884_);
v___x_2886_ = lean_unsigned_to_nat(3u);
v___x_2887_ = l_Lean_Syntax_getArg(v_x_2873_, v___x_2886_);
lean_dec(v_x_2873_);
v___x_2888_ = l_Lean_Fmt_fmtUnlessLike(v_unlessTk_2881_, v___x_2883_, v_doTk_2885_, v___x_2887_, v_a_2874_, v_a_2875_);
return v___x_2888_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoUnless___boxed(lean_object* v_x_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_){
_start:
{
lean_object* v_res_2892_; 
v_res_2892_ = l_Lean_Fmt_fmtDoUnless(v_x_2889_, v_a_2890_, v_a_2891_);
lean_dec_ref(v_a_2890_);
return v_res_2892_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1(){
_start:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; lean_object* v___x_2902_; 
v___x_2899_ = l_Lean_Fmt_fmtAttribute;
v___x_2900_ = ((lean_object*)(l_Lean_Fmt_fmtDoUnless___closed__1));
v___x_2901_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___closed__1));
v___x_2902_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoUnless___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2899_, v___x_2900_, v___x_2901_, v___x_2902_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___boxed(lean_object* v_a_2905_){
_start:
{
lean_object* v_res_2906_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1();
v_res_2906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2906_, 0, _res.v0);
}
return v_res_2906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermUnless(lean_object* v_x_2913_, lean_object* v_a_2914_, lean_object* v_a_2915_){
_start:
{
lean_object* v___x_2916_; uint8_t v___x_2917_; 
v___x_2916_ = ((lean_object*)(l_Lean_Fmt_fmtTermUnless___closed__1));
lean_inc(v_x_2913_);
v___x_2917_ = l_Lean_Syntax_isOfKind(v_x_2913_, v___x_2916_);
if (v___x_2917_ == 0)
{
lean_object* v___x_2918_; lean_object* v___x_2919_; 
lean_dec(v_x_2913_);
v___x_2918_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2919_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2919_, 0, v___x_2918_);
lean_ctor_set(v___x_2919_, 1, v_a_2915_);
return v___x_2919_;
}
else
{
lean_object* v___x_2920_; lean_object* v_unlessTk_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v_doTk_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; 
v___x_2920_ = lean_unsigned_to_nat(0u);
v_unlessTk_2921_ = l_Lean_Syntax_getArg(v_x_2913_, v___x_2920_);
v___x_2922_ = lean_unsigned_to_nat(1u);
v___x_2923_ = l_Lean_Syntax_getArg(v_x_2913_, v___x_2922_);
v___x_2924_ = lean_unsigned_to_nat(2u);
v_doTk_2925_ = l_Lean_Syntax_getArg(v_x_2913_, v___x_2924_);
v___x_2926_ = lean_unsigned_to_nat(3u);
v___x_2927_ = l_Lean_Syntax_getArg(v_x_2913_, v___x_2926_);
lean_dec(v_x_2913_);
v___x_2928_ = l_Lean_Fmt_fmtUnlessLike(v_unlessTk_2921_, v___x_2923_, v_doTk_2925_, v___x_2927_, v_a_2914_, v_a_2915_);
return v___x_2928_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermUnless___boxed(lean_object* v_x_2929_, lean_object* v_a_2930_, lean_object* v_a_2931_){
_start:
{
lean_object* v_res_2932_; 
v_res_2932_ = l_Lean_Fmt_fmtTermUnless(v_x_2929_, v_a_2930_, v_a_2931_);
lean_dec_ref(v_a_2930_);
return v_res_2932_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1(){
_start:
{
lean_object* v___x_2939_; lean_object* v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; 
v___x_2939_ = l_Lean_Fmt_fmtAttribute;
v___x_2940_ = ((lean_object*)(l_Lean_Fmt_fmtTermUnless___closed__1));
v___x_2941_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___closed__1));
v___x_2942_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermUnless___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2939_, v___x_2940_, v___x_2941_, v___x_2942_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___boxed(lean_object* v_a_2945_){
_start:
{
lean_object* v_res_2946_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1();
v_res_2946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2946_, 0, _res.v0);
}
return v_res_2946_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoForDecl(lean_object* v_x_2953_, lean_object* v_a_2954_, lean_object* v_a_2955_){
_start:
{
lean_object* v___x_2956_; uint8_t v___x_2957_; lean_object* v___y_2959_; lean_object* v___y_2960_; lean_object* v___y_2961_; lean_object* v___y_2962_; lean_object* v___y_2963_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v_id_x3f_2999_; lean_object* v_colonTk_x3f_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; 
v___x_2956_ = ((lean_object*)(l_Lean_Fmt_fmtDoForDecl___closed__1));
lean_inc(v_x_2953_);
v___x_2957_ = l_Lean_Syntax_isOfKind(v_x_2953_, v___x_2956_);
if (v___x_2957_ == 0)
{
lean_object* v___x_3018_; lean_object* v___x_3019_; 
lean_dec(v_x_2953_);
v___x_3018_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3019_, 0, v___x_3018_);
lean_ctor_set(v___x_3019_, 1, v_a_2955_);
return v___x_3019_;
}
else
{
lean_object* v___x_3020_; lean_object* v___x_3021_; uint8_t v___x_3022_; 
v___x_3020_ = lean_unsigned_to_nat(0u);
v___x_3021_ = l_Lean_Syntax_getArg(v_x_2953_, v___x_3020_);
v___x_3022_ = l_Lean_Syntax_isNone(v___x_3021_);
if (v___x_3022_ == 0)
{
lean_object* v___x_3023_; uint8_t v___x_3024_; 
v___x_3023_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_3021_);
v___x_3024_ = l_Lean_Syntax_matchesNull(v___x_3021_, v___x_3023_);
if (v___x_3024_ == 0)
{
lean_object* v___x_3025_; lean_object* v___x_3026_; 
lean_dec(v___x_3021_);
lean_dec(v_x_2953_);
v___x_3025_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3026_, 0, v___x_3025_);
lean_ctor_set(v___x_3026_, 1, v_a_2955_);
return v___x_3026_;
}
else
{
lean_object* v_id_x3f_3027_; lean_object* v___x_3028_; uint8_t v___x_3029_; 
v_id_x3f_3027_ = l_Lean_Syntax_getArg(v___x_3021_, v___x_3020_);
v___x_3028_ = ((lean_object*)(l_Lean_Fmt_fmtWithDoIdDecl___closed__4));
lean_inc(v_id_x3f_3027_);
v___x_3029_ = l_Lean_Syntax_isOfKind(v_id_x3f_3027_, v___x_3028_);
if (v___x_3029_ == 0)
{
lean_object* v___x_3030_; lean_object* v___x_3031_; 
lean_dec(v_id_x3f_3027_);
lean_dec(v___x_3021_);
lean_dec(v_x_2953_);
v___x_3030_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3031_, 0, v___x_3030_);
lean_ctor_set(v___x_3031_, 1, v_a_2955_);
return v___x_3031_;
}
else
{
lean_object* v___x_3032_; lean_object* v_colonTk_x3f_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; 
v___x_3032_ = lean_unsigned_to_nat(1u);
v_colonTk_x3f_3033_ = l_Lean_Syntax_getArg(v___x_3021_, v___x_3032_);
lean_dec(v___x_3021_);
v___x_3034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3034_, 0, v_id_x3f_3027_);
v___x_3035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3035_, 0, v_colonTk_x3f_3033_);
v_id_x3f_2999_ = v___x_3034_;
v_colonTk_x3f_3000_ = v___x_3035_;
v___y_3001_ = v_a_2954_;
v___y_3002_ = v_a_2955_;
goto v___jp_2998_;
}
}
}
else
{
lean_object* v___x_3036_; 
lean_dec(v___x_3021_);
v___x_3036_ = lean_box(0);
v_id_x3f_2999_ = v___x_3036_;
v_colonTk_x3f_3000_ = v___x_3036_;
v___y_3001_ = v_a_2954_;
v___y_3002_ = v_a_2955_;
goto v___jp_2998_;
}
}
v___jp_2958_:
{
lean_object* v___x_2967_; 
v___x_2967_ = l_Lean_Fmt_fmt_x3f(v___y_2966_, v___y_2962_, v___y_2959_);
if (lean_ptr_tag(v___x_2967_) == 0)
{
lean_object* v_a_2968_; lean_object* v_a_2969_; lean_object* v___x_2970_; 
v_a_2968_ = lean_ctor_get(v___x_2967_, 0);
lean_inc(v_a_2968_);
v_a_2969_ = lean_ctor_get(v___x_2967_, 1);
lean_inc(v_a_2969_);
lean_dec_ref_known(v___x_2967_, 2);
v___x_2970_ = l_Lean_Fmt_fmt_x3f(v___y_2965_, v___y_2962_, v_a_2969_);
if (lean_ptr_tag(v___x_2970_) == 0)
{
lean_object* v_a_2971_; lean_object* v_a_2972_; lean_object* v___x_2973_; 
v_a_2971_ = lean_ctor_get(v___x_2970_, 0);
lean_inc(v_a_2971_);
v_a_2972_ = lean_ctor_get(v___x_2970_, 1);
lean_inc(v_a_2972_);
lean_dec_ref_known(v___x_2970_, 2);
v___x_2973_ = l_Lean_Fmt_fmt(v___y_2960_, v___y_2962_, v_a_2972_);
if (lean_ptr_tag(v___x_2973_) == 0)
{
lean_object* v_a_2974_; lean_object* v_a_2975_; lean_object* v___x_2976_; 
v_a_2974_ = lean_ctor_get(v___x_2973_, 0);
lean_inc(v_a_2974_);
v_a_2975_ = lean_ctor_get(v___x_2973_, 1);
lean_inc(v_a_2975_);
lean_dec_ref_known(v___x_2973_, 2);
v___x_2976_ = l_Lean_Fmt_fmt(v___y_2964_, v___y_2962_, v_a_2975_);
if (lean_ptr_tag(v___x_2976_) == 0)
{
lean_object* v_a_2977_; lean_object* v_a_2978_; lean_object* v___x_2979_; 
v_a_2977_ = lean_ctor_get(v___x_2976_, 0);
lean_inc(v_a_2977_);
v_a_2978_ = lean_ctor_get(v___x_2976_, 1);
lean_inc(v_a_2978_);
lean_dec_ref_known(v___x_2976_, 2);
v___x_2979_ = l_Lean_Fmt_fmt(v___y_2963_, v___y_2962_, v_a_2978_);
if (lean_ptr_tag(v___x_2979_) == 0)
{
lean_object* v_a_2980_; lean_object* v_a_2981_; lean_object* v___x_2983_; uint8_t v_isShared_2984_; uint8_t v_isSharedCheck_2997_; 
v_a_2980_ = lean_ctor_get(v___x_2979_, 0);
v_a_2981_ = lean_ctor_get(v___x_2979_, 1);
v_isSharedCheck_2997_ = !lean_is_exclusive(v___x_2979_);
if (v_isSharedCheck_2997_ == 0)
{
v___x_2983_ = v___x_2979_;
v_isShared_2984_ = v_isSharedCheck_2997_;
goto v_resetjp_2982_;
}
else
{
lean_inc(v_a_2981_);
lean_inc(v_a_2980_);
lean_dec(v___x_2979_);
v___x_2983_ = lean_box(0);
v_isShared_2984_ = v_isSharedCheck_2997_;
goto v_resetjp_2982_;
}
v_resetjp_2982_:
{
uint8_t v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2995_; 
v___x_2985_ = 0;
v___x_2986_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2986_, 0, v___x_2957_);
lean_ctor_set_uint8(v___x_2986_, 1, v___x_2985_);
lean_ctor_set_uint8(v___x_2986_, 2, v___x_2957_);
lean_ctor_set_uint8(v___x_2986_, 3, v___x_2957_);
v___x_2987_ = l_Lean_Fmt_Layouts_typeAscription(v_a_2968_, v_a_2971_, v_a_2974_, v___x_2986_);
lean_dec_ref_known(v___x_2986_, 0);
v___x_2988_ = lean_mk_empty_array_with_capacity(v___y_2961_);
v___x_2989_ = lean_array_push(v___x_2988_, v___x_2987_);
v___x_2990_ = lean_array_push(v___x_2989_, v_a_2977_);
v___x_2991_ = lean_array_push(v___x_2990_, v_a_2980_);
v___x_2992_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_2992_, 0, v___x_2957_);
lean_ctor_set_uint8(v___x_2992_, 1, v___x_2985_);
lean_ctor_set_uint8(v___x_2992_, 2, v___x_2957_);
lean_ctor_set_uint8(v___x_2992_, 3, v___x_2985_);
lean_ctor_set_uint8(v___x_2992_, 4, v___x_2985_);
v___x_2993_ = l_Lean_Fmt_Layouts_infixOperator(v___x_2991_, v___x_2992_);
lean_dec_ref_known(v___x_2992_, 0);
if (v_isShared_2984_ == 0)
{
lean_ctor_set(v___x_2983_, 0, v___x_2993_);
v___x_2995_ = v___x_2983_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_2996_; 
v_reuseFailAlloc_2996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2996_, 0, v___x_2993_);
lean_ctor_set(v_reuseFailAlloc_2996_, 1, v_a_2981_);
v___x_2995_ = v_reuseFailAlloc_2996_;
goto v_reusejp_2994_;
}
v_reusejp_2994_:
{
return v___x_2995_;
}
}
}
else
{
lean_dec(v_a_2977_);
lean_dec(v_a_2974_);
lean_dec(v_a_2971_);
lean_dec(v_a_2968_);
return v___x_2979_;
}
}
else
{
lean_dec(v_a_2974_);
lean_dec(v_a_2971_);
lean_dec(v_a_2968_);
lean_dec(v___y_2963_);
return v___x_2976_;
}
}
else
{
lean_dec(v_a_2971_);
lean_dec(v_a_2968_);
lean_dec(v___y_2964_);
lean_dec(v___y_2963_);
return v___x_2973_;
}
}
else
{
lean_dec(v_a_2968_);
lean_dec(v___y_2964_);
lean_dec(v___y_2963_);
lean_dec(v___y_2960_);
return v___x_2970_;
}
}
else
{
lean_dec(v___y_2965_);
lean_dec(v___y_2964_);
lean_dec(v___y_2963_);
lean_dec(v___y_2960_);
return v___x_2967_;
}
}
v___jp_2998_:
{
lean_object* v___x_3003_; lean_object* v___x_3004_; lean_object* v___x_3005_; lean_object* v_inTk_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; 
v___x_3003_ = lean_unsigned_to_nat(1u);
v___x_3004_ = l_Lean_Syntax_getArg(v_x_2953_, v___x_3003_);
v___x_3005_ = lean_unsigned_to_nat(2u);
v_inTk_3006_ = l_Lean_Syntax_getArg(v_x_2953_, v___x_3005_);
v___x_3007_ = lean_unsigned_to_nat(3u);
v___x_3008_ = l_Lean_Syntax_getArg(v_x_2953_, v___x_3007_);
lean_dec(v_x_2953_);
if (!lean_is_scalar(v_id_x3f_2999_))
{
lean_object* v_val_3010_; lean_object* v___x_3012_; uint8_t v_isShared_3013_; uint8_t v_isSharedCheck_3017_; 
v_val_3010_ = lean_ctor_get(v_id_x3f_2999_, 0);
v_isSharedCheck_3017_ = !lean_is_exclusive(v_id_x3f_2999_);
if (v_isSharedCheck_3017_ == 0)
{
v___x_3012_ = v_id_x3f_2999_;
v_isShared_3013_ = v_isSharedCheck_3017_;
goto v_resetjp_3011_;
}
else
{
lean_inc(v_val_3010_);
lean_dec(v_id_x3f_2999_);
v___x_3012_ = lean_box(0);
v_isShared_3013_ = v_isSharedCheck_3017_;
goto v_resetjp_3011_;
}
v_resetjp_3011_:
{
lean_object* v___x_3015_; 
if (v_isShared_3013_ == 0)
{
v___x_3015_ = v___x_3012_;
goto v_reusejp_3014_;
}
else
{
lean_object* v_reuseFailAlloc_3016_; 
v_reuseFailAlloc_3016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3016_, 0, v_val_3010_);
v___x_3015_ = v_reuseFailAlloc_3016_;
goto v_reusejp_3014_;
}
v_reusejp_3014_:
{
v___y_2959_ = v___y_3002_;
v___y_2960_ = v___x_3004_;
v___y_2961_ = v___x_3007_;
v___y_2962_ = v___y_3001_;
v___y_2963_ = v___x_3008_;
v___y_2964_ = v_inTk_3006_;
v___y_2965_ = v_colonTk_x3f_3000_;
v___y_2966_ = v___x_3015_;
goto v___jp_2958_;
}
}
}
else
{
lean_object* v___x_3009_; 
v___x_3009_ = lean_box(0);
v___y_2959_ = v___y_3002_;
v___y_2960_ = v___x_3004_;
v___y_2961_ = v___x_3007_;
v___y_2962_ = v___y_3001_;
v___y_2963_ = v___x_3008_;
v___y_2964_ = v_inTk_3006_;
v___y_2965_ = v_colonTk_x3f_3000_;
v___y_2966_ = v___x_3009_;
goto v___jp_2958_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoForDecl___boxed(lean_object* v_x_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_){
_start:
{
lean_object* v_res_3040_; 
v_res_3040_ = l_Lean_Fmt_fmtDoForDecl(v_x_3037_, v_a_3038_, v_a_3039_);
lean_dec_ref(v_a_3038_);
return v_res_3040_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1(){
_start:
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; 
v___x_3047_ = l_Lean_Fmt_fmtAttribute;
v___x_3048_ = ((lean_object*)(l_Lean_Fmt_fmtDoForDecl___closed__1));
v___x_3049_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___closed__1));
v___x_3050_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoForDecl___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3047_, v___x_3048_, v___x_3049_, v___x_3050_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___boxed(lean_object* v_a_3053_){
_start:
{
lean_object* v_res_3054_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1();
v_res_3054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3054_, 0, _res.v0);
}
return v_res_3054_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoFor(lean_object* v_x_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_){
_start:
{
lean_object* v___x_3065_; uint8_t v___x_3066_; 
v___x_3065_ = ((lean_object*)(l_Lean_Fmt_fmtDoFor___closed__1));
lean_inc(v_x_3062_);
v___x_3066_ = l_Lean_Syntax_isOfKind(v_x_3062_, v___x_3065_);
if (v___x_3066_ == 0)
{
lean_object* v___x_3067_; lean_object* v___x_3068_; 
lean_dec(v_x_3062_);
v___x_3067_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3068_, 0, v___x_3067_);
lean_ctor_set(v___x_3068_, 1, v_a_3064_);
return v___x_3068_;
}
else
{
lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; uint8_t v___x_3072_; 
v___x_3069_ = lean_unsigned_to_nat(0u);
v___x_3070_ = lean_unsigned_to_nat(2u);
v___x_3071_ = l_Lean_Syntax_getArg(v_x_3062_, v___x_3070_);
v___x_3072_ = l_Lean_Syntax_matchesNull(v___x_3071_, v___x_3069_);
if (v___x_3072_ == 0)
{
lean_object* v___x_3073_; lean_object* v___x_3074_; 
lean_dec(v_x_3062_);
v___x_3073_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3074_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3074_, 0, v___x_3073_);
lean_ctor_set(v___x_3074_, 1, v_a_3064_);
return v___x_3074_;
}
else
{
lean_object* v___x_3075_; lean_object* v___x_3076_; uint8_t v___x_3077_; 
v___x_3075_ = lean_unsigned_to_nat(3u);
v___x_3076_ = l_Lean_Syntax_getArg(v_x_3062_, v___x_3075_);
v___x_3077_ = l_Lean_Syntax_matchesNull(v___x_3076_, v___x_3069_);
if (v___x_3077_ == 0)
{
lean_object* v___x_3078_; lean_object* v___x_3079_; 
lean_dec(v_x_3062_);
v___x_3078_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3079_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3079_, 0, v___x_3078_);
lean_ctor_set(v___x_3079_, 1, v_a_3064_);
return v___x_3079_;
}
else
{
lean_object* v_forTk_3080_; lean_object* v___x_3081_; 
v_forTk_3080_ = l_Lean_Syntax_getArg(v_x_3062_, v___x_3069_);
v___x_3081_ = l_Lean_Fmt_fmt(v_forTk_3080_, v_a_3063_, v_a_3064_);
if (lean_ptr_tag(v___x_3081_) == 0)
{
lean_object* v_a_3082_; lean_object* v_a_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; lean_object* v_decls_3086_; lean_object* v___x_3087_; 
v_a_3082_ = lean_ctor_get(v___x_3081_, 0);
lean_inc(v_a_3082_);
v_a_3083_ = lean_ctor_get(v___x_3081_, 1);
lean_inc(v_a_3083_);
lean_dec_ref_known(v___x_3081_, 2);
v___x_3084_ = lean_unsigned_to_nat(1u);
v___x_3085_ = l_Lean_Syntax_getArg(v_x_3062_, v___x_3084_);
v_decls_3086_ = l_Lean_Syntax_getArgs(v___x_3085_);
lean_dec(v___x_3085_);
v___x_3087_ = l_Lean_Fmt_fmtTSepArray___redArg(v_decls_3086_, v_a_3063_, v_a_3083_);
if (lean_ptr_tag(v___x_3087_) == 0)
{
lean_object* v_a_3088_; lean_object* v_a_3089_; lean_object* v___x_3090_; lean_object* v_doTk_3091_; lean_object* v___x_3092_; 
v_a_3088_ = lean_ctor_get(v___x_3087_, 0);
lean_inc(v_a_3088_);
v_a_3089_ = lean_ctor_get(v___x_3087_, 1);
lean_inc(v_a_3089_);
lean_dec_ref_known(v___x_3087_, 2);
v___x_3090_ = lean_unsigned_to_nat(4u);
v_doTk_3091_ = l_Lean_Syntax_getArg(v_x_3062_, v___x_3090_);
v___x_3092_ = l_Lean_Fmt_fmt(v_doTk_3091_, v_a_3063_, v_a_3089_);
if (lean_ptr_tag(v___x_3092_) == 0)
{
lean_object* v_a_3093_; lean_object* v_a_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; 
v_a_3093_ = lean_ctor_get(v___x_3092_, 0);
lean_inc(v_a_3093_);
v_a_3094_ = lean_ctor_get(v___x_3092_, 1);
lean_inc(v_a_3094_);
lean_dec_ref_known(v___x_3092_, 2);
v___x_3095_ = lean_unsigned_to_nat(5u);
v___x_3096_ = l_Lean_Syntax_getArg(v_x_3062_, v___x_3095_);
lean_dec(v_x_3062_);
v___x_3097_ = l_Lean_Fmt_fmt(v___x_3096_, v_a_3063_, v_a_3094_);
if (lean_ptr_tag(v___x_3097_) == 0)
{
lean_object* v_a_3098_; lean_object* v_a_3099_; lean_object* v___x_3101_; uint8_t v_isShared_3102_; uint8_t v_isSharedCheck_3112_; 
v_a_3098_ = lean_ctor_get(v___x_3097_, 0);
v_a_3099_ = lean_ctor_get(v___x_3097_, 1);
v_isSharedCheck_3112_ = !lean_is_exclusive(v___x_3097_);
if (v_isSharedCheck_3112_ == 0)
{
v___x_3101_ = v___x_3097_;
v_isShared_3102_ = v_isSharedCheck_3112_;
goto v_resetjp_3100_;
}
else
{
lean_inc(v_a_3099_);
lean_inc(v_a_3098_);
lean_dec(v___x_3097_);
v___x_3101_ = lean_box(0);
v_isShared_3102_ = v_isSharedCheck_3112_;
goto v_resetjp_3100_;
}
v_resetjp_3100_:
{
lean_object* v___x_3103_; uint8_t v___x_3104_; lean_object* v___x_3105_; uint8_t v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3110_; 
v___x_3103_ = ((lean_object*)(l_Lean_Fmt_fmtDoFor___closed__2));
v___x_3104_ = 1;
v___x_3105_ = l_Lean_Fmt_Layouts_keywordPrefixedSepFill(v___x_3103_, v_a_3082_, v_a_3088_, v___x_3104_);
lean_dec(v_a_3088_);
v___x_3106_ = 0;
v___x_3107_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3107_, 0, v___x_3106_);
lean_ctor_set_uint8(v___x_3107_, 1, v___x_3077_);
v___x_3108_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_3105_, v_a_3093_, v_a_3098_, v___x_3107_);
if (v_isShared_3102_ == 0)
{
lean_ctor_set(v___x_3101_, 0, v___x_3108_);
v___x_3110_ = v___x_3101_;
goto v_reusejp_3109_;
}
else
{
lean_object* v_reuseFailAlloc_3111_; 
v_reuseFailAlloc_3111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3111_, 0, v___x_3108_);
lean_ctor_set(v_reuseFailAlloc_3111_, 1, v_a_3099_);
v___x_3110_ = v_reuseFailAlloc_3111_;
goto v_reusejp_3109_;
}
v_reusejp_3109_:
{
return v___x_3110_;
}
}
}
else
{
lean_dec(v_a_3093_);
lean_dec(v_a_3088_);
lean_dec(v_a_3082_);
return v___x_3097_;
}
}
else
{
lean_dec(v_a_3088_);
lean_dec(v_a_3082_);
lean_dec(v_x_3062_);
return v___x_3092_;
}
}
else
{
lean_object* v_a_3113_; lean_object* v_a_3114_; lean_object* v___x_3116_; uint8_t v_isShared_3117_; uint8_t v_isSharedCheck_3121_; 
lean_dec(v_a_3082_);
lean_dec(v_x_3062_);
v_a_3113_ = lean_ctor_get(v___x_3087_, 0);
v_a_3114_ = lean_ctor_get(v___x_3087_, 1);
v_isSharedCheck_3121_ = !lean_is_exclusive(v___x_3087_);
if (v_isSharedCheck_3121_ == 0)
{
v___x_3116_ = v___x_3087_;
v_isShared_3117_ = v_isSharedCheck_3121_;
goto v_resetjp_3115_;
}
else
{
lean_inc(v_a_3114_);
lean_inc(v_a_3113_);
lean_dec(v___x_3087_);
v___x_3116_ = lean_box(0);
v_isShared_3117_ = v_isSharedCheck_3121_;
goto v_resetjp_3115_;
}
v_resetjp_3115_:
{
lean_object* v___x_3119_; 
if (v_isShared_3117_ == 0)
{
v___x_3119_ = v___x_3116_;
goto v_reusejp_3118_;
}
else
{
lean_object* v_reuseFailAlloc_3120_; 
v_reuseFailAlloc_3120_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3120_, 0, v_a_3113_);
lean_ctor_set(v_reuseFailAlloc_3120_, 1, v_a_3114_);
v___x_3119_ = v_reuseFailAlloc_3120_;
goto v_reusejp_3118_;
}
v_reusejp_3118_:
{
return v___x_3119_;
}
}
}
}
else
{
lean_dec(v_x_3062_);
return v___x_3081_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoFor___boxed(lean_object* v_x_3122_, lean_object* v_a_3123_, lean_object* v_a_3124_){
_start:
{
lean_object* v_res_3125_; 
v_res_3125_ = l_Lean_Fmt_fmtDoFor(v_x_3122_, v_a_3123_, v_a_3124_);
lean_dec_ref(v_a_3123_);
return v_res_3125_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1(){
_start:
{
lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; 
v___x_3132_ = l_Lean_Fmt_fmtAttribute;
v___x_3133_ = ((lean_object*)(l_Lean_Fmt_fmtDoFor___closed__1));
v___x_3134_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___closed__1));
v___x_3135_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoFor___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3132_, v___x_3133_, v___x_3134_, v___x_3135_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___boxed(lean_object* v_a_3138_){
_start:
{
lean_object* v_res_3139_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1();
v_res_3139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3139_, 0, _res.v0);
}
return v_res_3139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermFor(lean_object* v_x_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_){
_start:
{
lean_object* v___x_3149_; uint8_t v___x_3150_; 
v___x_3149_ = ((lean_object*)(l_Lean_Fmt_fmtTermFor___closed__1));
lean_inc(v_x_3146_);
v___x_3150_ = l_Lean_Syntax_isOfKind(v_x_3146_, v___x_3149_);
if (v___x_3150_ == 0)
{
lean_object* v___x_3151_; lean_object* v___x_3152_; 
lean_dec(v_x_3146_);
v___x_3151_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3152_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3152_, 0, v___x_3151_);
lean_ctor_set(v___x_3152_, 1, v_a_3148_);
return v___x_3152_;
}
else
{
lean_object* v___x_3153_; lean_object* v___x_3154_; lean_object* v___x_3155_; uint8_t v___x_3156_; 
v___x_3153_ = lean_unsigned_to_nat(0u);
v___x_3154_ = lean_unsigned_to_nat(2u);
v___x_3155_ = l_Lean_Syntax_getArg(v_x_3146_, v___x_3154_);
v___x_3156_ = l_Lean_Syntax_matchesNull(v___x_3155_, v___x_3153_);
if (v___x_3156_ == 0)
{
lean_object* v___x_3157_; lean_object* v___x_3158_; 
lean_dec(v_x_3146_);
v___x_3157_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3158_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3158_, 0, v___x_3157_);
lean_ctor_set(v___x_3158_, 1, v_a_3148_);
return v___x_3158_;
}
else
{
lean_object* v___x_3159_; lean_object* v___x_3160_; uint8_t v___x_3161_; 
v___x_3159_ = lean_unsigned_to_nat(3u);
v___x_3160_ = l_Lean_Syntax_getArg(v_x_3146_, v___x_3159_);
v___x_3161_ = l_Lean_Syntax_matchesNull(v___x_3160_, v___x_3153_);
if (v___x_3161_ == 0)
{
lean_object* v___x_3162_; lean_object* v___x_3163_; 
lean_dec(v_x_3146_);
v___x_3162_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3163_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3163_, 0, v___x_3162_);
lean_ctor_set(v___x_3163_, 1, v_a_3148_);
return v___x_3163_;
}
else
{
lean_object* v_forTk_3164_; lean_object* v___x_3165_; 
v_forTk_3164_ = l_Lean_Syntax_getArg(v_x_3146_, v___x_3153_);
v___x_3165_ = l_Lean_Fmt_fmt(v_forTk_3164_, v_a_3147_, v_a_3148_);
if (lean_ptr_tag(v___x_3165_) == 0)
{
lean_object* v_a_3166_; lean_object* v_a_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v_decls_3170_; lean_object* v___x_3171_; 
v_a_3166_ = lean_ctor_get(v___x_3165_, 0);
lean_inc(v_a_3166_);
v_a_3167_ = lean_ctor_get(v___x_3165_, 1);
lean_inc(v_a_3167_);
lean_dec_ref_known(v___x_3165_, 2);
v___x_3168_ = lean_unsigned_to_nat(1u);
v___x_3169_ = l_Lean_Syntax_getArg(v_x_3146_, v___x_3168_);
v_decls_3170_ = l_Lean_Syntax_getArgs(v___x_3169_);
lean_dec(v___x_3169_);
v___x_3171_ = l_Lean_Fmt_fmtTSepArray___redArg(v_decls_3170_, v_a_3147_, v_a_3167_);
if (lean_ptr_tag(v___x_3171_) == 0)
{
lean_object* v_a_3172_; lean_object* v_a_3173_; lean_object* v___x_3174_; lean_object* v_doTk_3175_; lean_object* v___x_3176_; 
v_a_3172_ = lean_ctor_get(v___x_3171_, 0);
lean_inc(v_a_3172_);
v_a_3173_ = lean_ctor_get(v___x_3171_, 1);
lean_inc(v_a_3173_);
lean_dec_ref_known(v___x_3171_, 2);
v___x_3174_ = lean_unsigned_to_nat(4u);
v_doTk_3175_ = l_Lean_Syntax_getArg(v_x_3146_, v___x_3174_);
v___x_3176_ = l_Lean_Fmt_fmt(v_doTk_3175_, v_a_3147_, v_a_3173_);
if (lean_ptr_tag(v___x_3176_) == 0)
{
lean_object* v_a_3177_; lean_object* v_a_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; 
v_a_3177_ = lean_ctor_get(v___x_3176_, 0);
lean_inc(v_a_3177_);
v_a_3178_ = lean_ctor_get(v___x_3176_, 1);
lean_inc(v_a_3178_);
lean_dec_ref_known(v___x_3176_, 2);
v___x_3179_ = lean_unsigned_to_nat(5u);
v___x_3180_ = l_Lean_Syntax_getArg(v_x_3146_, v___x_3179_);
lean_dec(v_x_3146_);
v___x_3181_ = l_Lean_Fmt_fmt(v___x_3180_, v_a_3147_, v_a_3178_);
if (lean_ptr_tag(v___x_3181_) == 0)
{
lean_object* v_a_3182_; lean_object* v_a_3183_; lean_object* v___x_3185_; uint8_t v_isShared_3186_; uint8_t v_isSharedCheck_3196_; 
v_a_3182_ = lean_ctor_get(v___x_3181_, 0);
v_a_3183_ = lean_ctor_get(v___x_3181_, 1);
v_isSharedCheck_3196_ = !lean_is_exclusive(v___x_3181_);
if (v_isSharedCheck_3196_ == 0)
{
v___x_3185_ = v___x_3181_;
v_isShared_3186_ = v_isSharedCheck_3196_;
goto v_resetjp_3184_;
}
else
{
lean_inc(v_a_3183_);
lean_inc(v_a_3182_);
lean_dec(v___x_3181_);
v___x_3185_ = lean_box(0);
v_isShared_3186_ = v_isSharedCheck_3196_;
goto v_resetjp_3184_;
}
v_resetjp_3184_:
{
lean_object* v___x_3187_; uint8_t v___x_3188_; lean_object* v___x_3189_; uint8_t v___x_3190_; lean_object* v___x_3191_; lean_object* v___x_3192_; lean_object* v___x_3194_; 
v___x_3187_ = ((lean_object*)(l_Lean_Fmt_fmtDoFor___closed__2));
v___x_3188_ = 1;
v___x_3189_ = l_Lean_Fmt_Layouts_keywordPrefixedSepFill(v___x_3187_, v_a_3166_, v_a_3172_, v___x_3188_);
lean_dec(v_a_3172_);
v___x_3190_ = 0;
v___x_3191_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3191_, 0, v___x_3190_);
lean_ctor_set_uint8(v___x_3191_, 1, v___x_3161_);
v___x_3192_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_3189_, v_a_3177_, v_a_3182_, v___x_3191_);
if (v_isShared_3186_ == 0)
{
lean_ctor_set(v___x_3185_, 0, v___x_3192_);
v___x_3194_ = v___x_3185_;
goto v_reusejp_3193_;
}
else
{
lean_object* v_reuseFailAlloc_3195_; 
v_reuseFailAlloc_3195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3195_, 0, v___x_3192_);
lean_ctor_set(v_reuseFailAlloc_3195_, 1, v_a_3183_);
v___x_3194_ = v_reuseFailAlloc_3195_;
goto v_reusejp_3193_;
}
v_reusejp_3193_:
{
return v___x_3194_;
}
}
}
else
{
lean_dec(v_a_3177_);
lean_dec(v_a_3172_);
lean_dec(v_a_3166_);
return v___x_3181_;
}
}
else
{
lean_dec(v_a_3172_);
lean_dec(v_a_3166_);
lean_dec(v_x_3146_);
return v___x_3176_;
}
}
else
{
lean_object* v_a_3197_; lean_object* v_a_3198_; lean_object* v___x_3200_; uint8_t v_isShared_3201_; uint8_t v_isSharedCheck_3205_; 
lean_dec(v_a_3166_);
lean_dec(v_x_3146_);
v_a_3197_ = lean_ctor_get(v___x_3171_, 0);
v_a_3198_ = lean_ctor_get(v___x_3171_, 1);
v_isSharedCheck_3205_ = !lean_is_exclusive(v___x_3171_);
if (v_isSharedCheck_3205_ == 0)
{
v___x_3200_ = v___x_3171_;
v_isShared_3201_ = v_isSharedCheck_3205_;
goto v_resetjp_3199_;
}
else
{
lean_inc(v_a_3198_);
lean_inc(v_a_3197_);
lean_dec(v___x_3171_);
v___x_3200_ = lean_box(0);
v_isShared_3201_ = v_isSharedCheck_3205_;
goto v_resetjp_3199_;
}
v_resetjp_3199_:
{
lean_object* v___x_3203_; 
if (v_isShared_3201_ == 0)
{
v___x_3203_ = v___x_3200_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v_a_3197_);
lean_ctor_set(v_reuseFailAlloc_3204_, 1, v_a_3198_);
v___x_3203_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
return v___x_3203_;
}
}
}
}
else
{
lean_dec(v_x_3146_);
return v___x_3165_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermFor___boxed(lean_object* v_x_3206_, lean_object* v_a_3207_, lean_object* v_a_3208_){
_start:
{
lean_object* v_res_3209_; 
v_res_3209_ = l_Lean_Fmt_fmtTermFor(v_x_3206_, v_a_3207_, v_a_3208_);
lean_dec_ref(v_a_3207_);
return v_res_3209_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1(){
_start:
{
lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3219_; 
v___x_3216_ = l_Lean_Fmt_fmtAttribute;
v___x_3217_ = ((lean_object*)(l_Lean_Fmt_fmtTermFor___closed__1));
v___x_3218_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___closed__1));
v___x_3219_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermFor___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3216_, v___x_3217_, v___x_3218_, v___x_3219_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___boxed(lean_object* v_a_3222_){
_start:
{
lean_object* v_res_3223_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1();
v_res_3223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3223_, 0, _res.v0);
}
return v_res_3223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDependentParam(lean_object* v_x_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_){
_start:
{
lean_object* v___x_3233_; uint8_t v___x_3234_; 
v___x_3233_ = ((lean_object*)(l_Lean_Fmt_fmtDependentParam___closed__1));
lean_inc(v_x_3230_);
v___x_3234_ = l_Lean_Syntax_isOfKind(v_x_3230_, v___x_3233_);
if (v___x_3234_ == 0)
{
lean_object* v___x_3235_; lean_object* v___x_3236_; 
lean_dec(v_x_3230_);
v___x_3235_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3236_, 0, v___x_3235_);
lean_ctor_set(v___x_3236_, 1, v_a_3232_);
return v___x_3236_;
}
else
{
lean_object* v___x_3237_; lean_object* v_lbTk_3238_; lean_object* v___x_3239_; lean_object* v_dependentTk_3240_; lean_object* v___x_3241_; lean_object* v_colonEqTk_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v_rbTk_3246_; lean_object* v___x_3247_; 
v___x_3237_ = lean_unsigned_to_nat(0u);
v_lbTk_3238_ = l_Lean_Syntax_getArg(v_x_3230_, v___x_3237_);
v___x_3239_ = lean_unsigned_to_nat(1u);
v_dependentTk_3240_ = l_Lean_Syntax_getArg(v_x_3230_, v___x_3239_);
v___x_3241_ = lean_unsigned_to_nat(2u);
v_colonEqTk_3242_ = l_Lean_Syntax_getArg(v_x_3230_, v___x_3241_);
v___x_3243_ = lean_unsigned_to_nat(3u);
v___x_3244_ = l_Lean_Syntax_getArg(v_x_3230_, v___x_3243_);
v___x_3245_ = lean_unsigned_to_nat(4u);
v_rbTk_3246_ = l_Lean_Syntax_getArg(v_x_3230_, v___x_3245_);
lean_dec(v_x_3230_);
v___x_3247_ = l_Lean_Fmt_fmtNamedArgumentTerm(v_lbTk_3238_, v_dependentTk_3240_, v_colonEqTk_3242_, v___x_3244_, v_rbTk_3246_, v_a_3231_, v_a_3232_);
return v___x_3247_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDependentParam___boxed(lean_object* v_x_3248_, lean_object* v_a_3249_, lean_object* v_a_3250_){
_start:
{
lean_object* v_res_3251_; 
v_res_3251_ = l_Lean_Fmt_fmtDependentParam(v_x_3248_, v_a_3249_, v_a_3250_);
lean_dec_ref(v_a_3249_);
return v_res_3251_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1(){
_start:
{
lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; 
v___x_3258_ = l_Lean_Fmt_fmtAttribute;
v___x_3259_ = ((lean_object*)(l_Lean_Fmt_fmtDependentParam___closed__1));
v___x_3260_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___closed__1));
v___x_3261_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDependentParam___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3258_, v___x_3259_, v___x_3260_, v___x_3261_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___boxed(lean_object* v_a_3264_){
_start:
{
lean_object* v_res_3265_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1();
v_res_3265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3265_, 0, _res.v0);
}
return v_res_3265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoMatch(lean_object* v_x_3292_, lean_object* v_a_3293_, lean_object* v_a_3294_){
_start:
{
lean_object* v___x_3295_; uint8_t v___x_3296_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3300_; lean_object* v___y_3301_; lean_object* v___y_3302_; lean_object* v___y_3303_; lean_object* v___y_3304_; lean_object* v___y_3305_; lean_object* v___y_3306_; lean_object* v___y_3307_; lean_object* v___y_3308_; lean_object* v___y_3350_; lean_object* v___y_3351_; lean_object* v___y_3352_; lean_object* v___y_3353_; lean_object* v___y_3354_; lean_object* v___y_3355_; lean_object* v___y_3356_; lean_object* v___y_3357_; lean_object* v___y_3358_; lean_object* v___y_3359_; lean_object* v___y_3360_; lean_object* v___y_3376_; lean_object* v___y_3377_; lean_object* v___y_3378_; lean_object* v___y_3379_; lean_object* v___y_3380_; lean_object* v___y_3381_; lean_object* v___y_3382_; lean_object* v___y_3383_; lean_object* v___y_3384_; lean_object* v___y_3385_; lean_object* v___y_3386_; 
v___x_3295_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatch___closed__1));
lean_inc(v_x_3292_);
v___x_3296_ = l_Lean_Syntax_isOfKind(v_x_3292_, v___x_3295_);
if (v___x_3296_ == 0)
{
lean_object* v___x_3401_; lean_object* v___x_3402_; 
lean_dec(v_x_3292_);
v___x_3401_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3402_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3402_, 0, v___x_3401_);
lean_ctor_set(v___x_3402_, 1, v_a_3294_);
return v___x_3402_;
}
else
{
lean_object* v___x_3403_; lean_object* v_matchTk_3404_; lean_object* v___y_3406_; lean_object* v___y_3407_; lean_object* v_motive_x3f_3408_; lean_object* v___y_3409_; lean_object* v___y_3410_; lean_object* v___x_3435_; lean_object* v___y_3437_; lean_object* v_generalizingParam_x3f_3438_; lean_object* v___y_3439_; lean_object* v___y_3440_; lean_object* v_dependentParam_x3f_3455_; lean_object* v___y_3456_; lean_object* v___y_3457_; lean_object* v___x_3471_; uint8_t v___x_3472_; 
v___x_3403_ = lean_unsigned_to_nat(0u);
v_matchTk_3404_ = l_Lean_Syntax_getArg(v_x_3292_, v___x_3403_);
v___x_3435_ = lean_unsigned_to_nat(1u);
v___x_3471_ = l_Lean_Syntax_getArg(v_x_3292_, v___x_3435_);
v___x_3472_ = l_Lean_Syntax_isNone(v___x_3471_);
if (v___x_3472_ == 0)
{
uint8_t v___x_3473_; 
lean_inc(v___x_3471_);
v___x_3473_ = l_Lean_Syntax_matchesNull(v___x_3471_, v___x_3435_);
if (v___x_3473_ == 0)
{
lean_object* v___x_3474_; lean_object* v___x_3475_; 
lean_dec(v___x_3471_);
lean_dec(v_matchTk_3404_);
lean_dec(v_x_3292_);
v___x_3474_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3475_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3475_, 0, v___x_3474_);
lean_ctor_set(v___x_3475_, 1, v_a_3294_);
return v___x_3475_;
}
else
{
lean_object* v_dependentParam_x3f_3476_; lean_object* v___x_3477_; uint8_t v___x_3478_; 
v_dependentParam_x3f_3476_ = l_Lean_Syntax_getArg(v___x_3471_, v___x_3403_);
lean_dec(v___x_3471_);
v___x_3477_ = ((lean_object*)(l_Lean_Fmt_fmtDependentParam___closed__1));
lean_inc(v_dependentParam_x3f_3476_);
v___x_3478_ = l_Lean_Syntax_isOfKind(v_dependentParam_x3f_3476_, v___x_3477_);
if (v___x_3478_ == 0)
{
lean_object* v___x_3479_; lean_object* v___x_3480_; 
lean_dec(v_dependentParam_x3f_3476_);
lean_dec(v_matchTk_3404_);
lean_dec(v_x_3292_);
v___x_3479_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3480_, 0, v___x_3479_);
lean_ctor_set(v___x_3480_, 1, v_a_3294_);
return v___x_3480_;
}
else
{
lean_object* v___x_3481_; 
v___x_3481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3481_, 0, v_dependentParam_x3f_3476_);
v_dependentParam_x3f_3455_ = v___x_3481_;
v___y_3456_ = v_a_3293_;
v___y_3457_ = v_a_3294_;
goto v___jp_3454_;
}
}
}
else
{
lean_object* v___x_3482_; 
lean_dec(v___x_3471_);
v___x_3482_ = lean_box(0);
v_dependentParam_x3f_3455_ = v___x_3482_;
v___y_3456_ = v_a_3293_;
v___y_3457_ = v_a_3294_;
goto v___jp_3454_;
}
v___jp_3405_:
{
lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; uint8_t v___x_3414_; 
v___x_3411_ = lean_unsigned_to_nat(6u);
v___x_3412_ = l_Lean_Syntax_getArg(v_x_3292_, v___x_3411_);
v___x_3413_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatch___closed__4));
lean_inc(v___x_3412_);
v___x_3414_ = l_Lean_Syntax_isOfKind(v___x_3412_, v___x_3413_);
if (v___x_3414_ == 0)
{
lean_object* v___x_3415_; lean_object* v___x_3416_; 
lean_dec(v___x_3412_);
lean_dec(v_motive_x3f_3408_);
lean_dec(v___y_3407_);
lean_dec(v___y_3406_);
lean_dec(v_matchTk_3404_);
lean_dec(v_x_3292_);
v___x_3415_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3416_, 0, v___x_3415_);
lean_ctor_set(v___x_3416_, 1, v___y_3410_);
return v___x_3416_;
}
else
{
lean_object* v___x_3417_; 
v___x_3417_ = l_Lean_Fmt_fmt(v_matchTk_3404_, v___y_3409_, v___y_3410_);
if (lean_ptr_tag(v___x_3417_) == 0)
{
lean_object* v_a_3418_; lean_object* v_a_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v_withTk_3423_; lean_object* v___x_3424_; lean_object* v_discrs_3425_; 
v_a_3418_ = lean_ctor_get(v___x_3417_, 0);
lean_inc(v_a_3418_);
v_a_3419_ = lean_ctor_get(v___x_3417_, 1);
lean_inc(v_a_3419_);
lean_dec_ref_known(v___x_3417_, 2);
v___x_3420_ = lean_unsigned_to_nat(4u);
v___x_3421_ = l_Lean_Syntax_getArg(v_x_3292_, v___x_3420_);
v___x_3422_ = lean_unsigned_to_nat(5u);
v_withTk_3423_ = l_Lean_Syntax_getArg(v_x_3292_, v___x_3422_);
lean_dec(v_x_3292_);
v___x_3424_ = ((lean_object*)(l_Lean_Fmt_fmtDoFor___closed__2));
v_discrs_3425_ = l_Lean_Syntax_getArgs(v___x_3421_);
lean_dec(v___x_3421_);
if (!lean_is_scalar(v___y_3406_))
{
lean_object* v_val_3427_; lean_object* v___x_3429_; uint8_t v_isShared_3430_; uint8_t v_isSharedCheck_3434_; 
v_val_3427_ = lean_ctor_get(v___y_3406_, 0);
v_isSharedCheck_3434_ = !lean_is_exclusive(v___y_3406_);
if (v_isSharedCheck_3434_ == 0)
{
v___x_3429_ = v___y_3406_;
v_isShared_3430_ = v_isSharedCheck_3434_;
goto v_resetjp_3428_;
}
else
{
lean_inc(v_val_3427_);
lean_dec(v___y_3406_);
v___x_3429_ = lean_box(0);
v_isShared_3430_ = v_isSharedCheck_3434_;
goto v_resetjp_3428_;
}
v_resetjp_3428_:
{
lean_object* v___x_3432_; 
if (v_isShared_3430_ == 0)
{
v___x_3432_ = v___x_3429_;
goto v_reusejp_3431_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v_val_3427_);
v___x_3432_ = v_reuseFailAlloc_3433_;
goto v_reusejp_3431_;
}
v_reusejp_3431_:
{
v___y_3376_ = v___y_3409_;
v___y_3377_ = v_motive_x3f_3408_;
v___y_3378_ = v_withTk_3423_;
v___y_3379_ = v___x_3420_;
v___y_3380_ = v_discrs_3425_;
v___y_3381_ = v___y_3407_;
v___y_3382_ = v___x_3412_;
v___y_3383_ = v_a_3419_;
v___y_3384_ = v___x_3424_;
v___y_3385_ = v_a_3418_;
v___y_3386_ = v___x_3432_;
goto v___jp_3375_;
}
}
}
else
{
lean_object* v___x_3426_; 
v___x_3426_ = lean_box(0);
v___y_3376_ = v___y_3409_;
v___y_3377_ = v_motive_x3f_3408_;
v___y_3378_ = v_withTk_3423_;
v___y_3379_ = v___x_3420_;
v___y_3380_ = v_discrs_3425_;
v___y_3381_ = v___y_3407_;
v___y_3382_ = v___x_3412_;
v___y_3383_ = v_a_3419_;
v___y_3384_ = v___x_3424_;
v___y_3385_ = v_a_3418_;
v___y_3386_ = v___x_3426_;
goto v___jp_3375_;
}
}
else
{
lean_dec(v___x_3412_);
lean_dec(v_motive_x3f_3408_);
lean_dec(v___y_3407_);
lean_dec(v___y_3406_);
lean_dec(v_x_3292_);
return v___x_3417_;
}
}
}
v___jp_3436_:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; uint8_t v___x_3443_; 
v___x_3441_ = lean_unsigned_to_nat(3u);
v___x_3442_ = l_Lean_Syntax_getArg(v_x_3292_, v___x_3441_);
v___x_3443_ = l_Lean_Syntax_isNone(v___x_3442_);
if (v___x_3443_ == 0)
{
uint8_t v___x_3444_; 
lean_inc(v___x_3442_);
v___x_3444_ = l_Lean_Syntax_matchesNull(v___x_3442_, v___x_3435_);
if (v___x_3444_ == 0)
{
lean_object* v___x_3445_; lean_object* v___x_3446_; 
lean_dec(v___x_3442_);
lean_dec(v_generalizingParam_x3f_3438_);
lean_dec(v___y_3437_);
lean_dec(v_matchTk_3404_);
lean_dec(v_x_3292_);
v___x_3445_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3446_, 0, v___x_3445_);
lean_ctor_set(v___x_3446_, 1, v___y_3440_);
return v___x_3446_;
}
else
{
lean_object* v_motive_x3f_3447_; lean_object* v___x_3448_; uint8_t v___x_3449_; 
v_motive_x3f_3447_ = l_Lean_Syntax_getArg(v___x_3442_, v___x_3403_);
lean_dec(v___x_3442_);
v___x_3448_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatch___closed__6));
lean_inc(v_motive_x3f_3447_);
v___x_3449_ = l_Lean_Syntax_isOfKind(v_motive_x3f_3447_, v___x_3448_);
if (v___x_3449_ == 0)
{
lean_object* v___x_3450_; lean_object* v___x_3451_; 
lean_dec(v_motive_x3f_3447_);
lean_dec(v_generalizingParam_x3f_3438_);
lean_dec(v___y_3437_);
lean_dec(v_matchTk_3404_);
lean_dec(v_x_3292_);
v___x_3450_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3451_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3451_, 0, v___x_3450_);
lean_ctor_set(v___x_3451_, 1, v___y_3440_);
return v___x_3451_;
}
else
{
lean_object* v___x_3452_; 
v___x_3452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3452_, 0, v_motive_x3f_3447_);
v___y_3406_ = v___y_3437_;
v___y_3407_ = v_generalizingParam_x3f_3438_;
v_motive_x3f_3408_ = v___x_3452_;
v___y_3409_ = v___y_3439_;
v___y_3410_ = v___y_3440_;
goto v___jp_3405_;
}
}
}
else
{
lean_object* v___x_3453_; 
lean_dec(v___x_3442_);
v___x_3453_ = lean_box(0);
v___y_3406_ = v___y_3437_;
v___y_3407_ = v_generalizingParam_x3f_3438_;
v_motive_x3f_3408_ = v___x_3453_;
v___y_3409_ = v___y_3439_;
v___y_3410_ = v___y_3440_;
goto v___jp_3405_;
}
}
v___jp_3454_:
{
lean_object* v___x_3458_; lean_object* v___x_3459_; uint8_t v___x_3460_; 
v___x_3458_ = lean_unsigned_to_nat(2u);
v___x_3459_ = l_Lean_Syntax_getArg(v_x_3292_, v___x_3458_);
v___x_3460_ = l_Lean_Syntax_isNone(v___x_3459_);
if (v___x_3460_ == 0)
{
uint8_t v___x_3461_; 
lean_inc(v___x_3459_);
v___x_3461_ = l_Lean_Syntax_matchesNull(v___x_3459_, v___x_3435_);
if (v___x_3461_ == 0)
{
lean_object* v___x_3462_; lean_object* v___x_3463_; 
lean_dec(v___x_3459_);
lean_dec(v_dependentParam_x3f_3455_);
lean_dec(v_matchTk_3404_);
lean_dec(v_x_3292_);
v___x_3462_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3463_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3463_, 0, v___x_3462_);
lean_ctor_set(v___x_3463_, 1, v___y_3457_);
return v___x_3463_;
}
else
{
lean_object* v_generalizingParam_x3f_3464_; lean_object* v___x_3465_; uint8_t v___x_3466_; 
v_generalizingParam_x3f_3464_ = l_Lean_Syntax_getArg(v___x_3459_, v___x_3403_);
lean_dec(v___x_3459_);
v___x_3465_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatch___closed__8));
lean_inc(v_generalizingParam_x3f_3464_);
v___x_3466_ = l_Lean_Syntax_isOfKind(v_generalizingParam_x3f_3464_, v___x_3465_);
if (v___x_3466_ == 0)
{
lean_object* v___x_3467_; lean_object* v___x_3468_; 
lean_dec(v_generalizingParam_x3f_3464_);
lean_dec(v_dependentParam_x3f_3455_);
lean_dec(v_matchTk_3404_);
lean_dec(v_x_3292_);
v___x_3467_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3468_, 0, v___x_3467_);
lean_ctor_set(v___x_3468_, 1, v___y_3457_);
return v___x_3468_;
}
else
{
lean_object* v___x_3469_; 
v___x_3469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3469_, 0, v_generalizingParam_x3f_3464_);
v___y_3437_ = v_dependentParam_x3f_3455_;
v_generalizingParam_x3f_3438_ = v___x_3469_;
v___y_3439_ = v___y_3456_;
v___y_3440_ = v___y_3457_;
goto v___jp_3436_;
}
}
}
else
{
lean_object* v___x_3470_; 
lean_dec(v___x_3459_);
v___x_3470_ = lean_box(0);
v___y_3437_ = v_dependentParam_x3f_3455_;
v_generalizingParam_x3f_3438_ = v___x_3470_;
v___y_3439_ = v___y_3456_;
v___y_3440_ = v___y_3457_;
goto v___jp_3436_;
}
}
}
v___jp_3297_:
{
lean_object* v___x_3309_; 
v___x_3309_ = l_Lean_Fmt_fmt_x3f(v___y_3308_, v___y_3298_, v___y_3300_);
if (lean_ptr_tag(v___x_3309_) == 0)
{
lean_object* v_a_3310_; lean_object* v_a_3311_; uint8_t v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; 
v_a_3310_ = lean_ctor_get(v___x_3309_, 0);
lean_inc(v_a_3310_);
v_a_3311_ = lean_ctor_get(v___x_3309_, 1);
lean_inc(v_a_3311_);
lean_dec_ref_known(v___x_3309_, 2);
v___x_3312_ = 0;
v___x_3313_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3313_, 0, v___x_3296_);
lean_ctor_set_uint8(v___x_3313_, 1, v___x_3312_);
lean_ctor_set_uint8(v___x_3313_, 2, v___x_3312_);
lean_ctor_set_uint8(v___x_3313_, 3, v___x_3312_);
v___x_3314_ = l_Lean_Fmt_fmtTSepArray___redArg(v___y_3303_, v___y_3298_, v_a_3311_);
if (lean_ptr_tag(v___x_3314_) == 0)
{
lean_object* v_a_3315_; lean_object* v_a_3316_; lean_object* v___x_3317_; 
v_a_3315_ = lean_ctor_get(v___x_3314_, 0);
lean_inc(v_a_3315_);
v_a_3316_ = lean_ctor_get(v___x_3314_, 1);
lean_inc(v_a_3316_);
lean_dec_ref_known(v___x_3314_, 2);
v___x_3317_ = l_Lean_Fmt_fmt(v___y_3299_, v___y_3298_, v_a_3316_);
if (lean_ptr_tag(v___x_3317_) == 0)
{
lean_object* v_a_3318_; lean_object* v_a_3319_; lean_object* v___x_3320_; 
v_a_3318_ = lean_ctor_get(v___x_3317_, 0);
lean_inc(v_a_3318_);
v_a_3319_ = lean_ctor_get(v___x_3317_, 1);
lean_inc(v_a_3319_);
lean_dec_ref_known(v___x_3317_, 2);
v___x_3320_ = l_Lean_Fmt_fmt(v___y_3305_, v___y_3298_, v_a_3319_);
if (lean_ptr_tag(v___x_3320_) == 0)
{
lean_object* v_a_3321_; lean_object* v_a_3322_; lean_object* v___x_3324_; uint8_t v_isShared_3325_; uint8_t v_isSharedCheck_3339_; 
v_a_3321_ = lean_ctor_get(v___x_3320_, 0);
v_a_3322_ = lean_ctor_get(v___x_3320_, 1);
v_isSharedCheck_3339_ = !lean_is_exclusive(v___x_3320_);
if (v_isSharedCheck_3339_ == 0)
{
v___x_3324_ = v___x_3320_;
v_isShared_3325_ = v_isSharedCheck_3339_;
goto v_resetjp_3323_;
}
else
{
lean_inc(v_a_3322_);
lean_inc(v_a_3321_);
lean_dec(v___x_3320_);
v___x_3324_ = lean_box(0);
v_isShared_3325_ = v_isSharedCheck_3339_;
goto v_resetjp_3323_;
}
v_resetjp_3323_:
{
lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; uint8_t v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3337_; 
v___x_3326_ = lean_mk_empty_array_with_capacity(v___y_3301_);
v___x_3327_ = lean_array_push(v___x_3326_, v___y_3307_);
v___x_3328_ = lean_array_push(v___x_3327_, v___y_3304_);
v___x_3329_ = lean_array_push(v___x_3328_, v___y_3302_);
v___x_3330_ = lean_array_push(v___x_3329_, v_a_3310_);
v___x_3331_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3330_, v___x_3313_);
v___x_3332_ = 1;
lean_inc_ref(v___y_3306_);
v___x_3333_ = l_Lean_Fmt_Layouts_keywordPrefixedSepFill(v___y_3306_, v___x_3331_, v_a_3315_, v___x_3332_);
lean_dec(v_a_3315_);
v___x_3334_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatch___closed__2));
v___x_3335_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_3333_, v_a_3318_, v_a_3321_, v___x_3334_);
if (v_isShared_3325_ == 0)
{
lean_ctor_set(v___x_3324_, 0, v___x_3335_);
v___x_3337_ = v___x_3324_;
goto v_reusejp_3336_;
}
else
{
lean_object* v_reuseFailAlloc_3338_; 
v_reuseFailAlloc_3338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3338_, 0, v___x_3335_);
lean_ctor_set(v_reuseFailAlloc_3338_, 1, v_a_3322_);
v___x_3337_ = v_reuseFailAlloc_3338_;
goto v_reusejp_3336_;
}
v_reusejp_3336_:
{
return v___x_3337_;
}
}
}
else
{
lean_dec(v_a_3318_);
lean_dec(v_a_3315_);
lean_dec_ref_known(v___x_3313_, 0);
lean_dec(v_a_3310_);
lean_dec_ref(v___y_3307_);
lean_dec_ref(v___y_3304_);
lean_dec_ref(v___y_3302_);
return v___x_3320_;
}
}
else
{
lean_dec(v_a_3315_);
lean_dec_ref_known(v___x_3313_, 0);
lean_dec(v_a_3310_);
lean_dec_ref(v___y_3307_);
lean_dec(v___y_3305_);
lean_dec_ref(v___y_3304_);
lean_dec_ref(v___y_3302_);
return v___x_3317_;
}
}
else
{
lean_object* v_a_3340_; lean_object* v_a_3341_; lean_object* v___x_3343_; uint8_t v_isShared_3344_; uint8_t v_isSharedCheck_3348_; 
lean_dec_ref_known(v___x_3313_, 0);
lean_dec(v_a_3310_);
lean_dec_ref(v___y_3307_);
lean_dec(v___y_3305_);
lean_dec_ref(v___y_3304_);
lean_dec_ref(v___y_3302_);
lean_dec(v___y_3299_);
v_a_3340_ = lean_ctor_get(v___x_3314_, 0);
v_a_3341_ = lean_ctor_get(v___x_3314_, 1);
v_isSharedCheck_3348_ = !lean_is_exclusive(v___x_3314_);
if (v_isSharedCheck_3348_ == 0)
{
v___x_3343_ = v___x_3314_;
v_isShared_3344_ = v_isSharedCheck_3348_;
goto v_resetjp_3342_;
}
else
{
lean_inc(v_a_3341_);
lean_inc(v_a_3340_);
lean_dec(v___x_3314_);
v___x_3343_ = lean_box(0);
v_isShared_3344_ = v_isSharedCheck_3348_;
goto v_resetjp_3342_;
}
v_resetjp_3342_:
{
lean_object* v___x_3346_; 
if (v_isShared_3344_ == 0)
{
v___x_3346_ = v___x_3343_;
goto v_reusejp_3345_;
}
else
{
lean_object* v_reuseFailAlloc_3347_; 
v_reuseFailAlloc_3347_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3347_, 0, v_a_3340_);
lean_ctor_set(v_reuseFailAlloc_3347_, 1, v_a_3341_);
v___x_3346_ = v_reuseFailAlloc_3347_;
goto v_reusejp_3345_;
}
v_reusejp_3345_:
{
return v___x_3346_;
}
}
}
}
else
{
lean_dec_ref(v___y_3307_);
lean_dec(v___y_3305_);
lean_dec_ref(v___y_3304_);
lean_dec_ref(v___y_3303_);
lean_dec_ref(v___y_3302_);
lean_dec(v___y_3299_);
return v___x_3309_;
}
}
v___jp_3349_:
{
lean_object* v___x_3361_; 
v___x_3361_ = l_Lean_Fmt_fmt_x3f(v___y_3360_, v___y_3350_, v___y_3353_);
if (lean_ptr_tag(v___x_3361_) == 0)
{
if (!lean_is_scalar(v___y_3351_))
{
lean_object* v_a_3365_; lean_object* v_a_3366_; lean_object* v_val_3367_; lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3374_; 
v_a_3365_ = lean_ctor_get(v___x_3361_, 0);
lean_inc(v_a_3365_);
v_a_3366_ = lean_ctor_get(v___x_3361_, 1);
lean_inc(v_a_3366_);
lean_dec_ref_known(v___x_3361_, 2);
v_val_3367_ = lean_ctor_get(v___y_3351_, 0);
v_isSharedCheck_3374_ = !lean_is_exclusive(v___y_3351_);
if (v_isSharedCheck_3374_ == 0)
{
v___x_3369_ = v___y_3351_;
v_isShared_3370_ = v_isSharedCheck_3374_;
goto v_resetjp_3368_;
}
else
{
lean_inc(v_val_3367_);
lean_dec(v___y_3351_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3374_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
lean_object* v___x_3372_; 
if (v_isShared_3370_ == 0)
{
v___x_3372_ = v___x_3369_;
goto v_reusejp_3371_;
}
else
{
lean_object* v_reuseFailAlloc_3373_; 
v_reuseFailAlloc_3373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3373_, 0, v_val_3367_);
v___x_3372_ = v_reuseFailAlloc_3373_;
goto v_reusejp_3371_;
}
v_reusejp_3371_:
{
v___y_3298_ = v___y_3350_;
v___y_3299_ = v___y_3352_;
v___y_3300_ = v_a_3366_;
v___y_3301_ = v___y_3354_;
v___y_3302_ = v_a_3365_;
v___y_3303_ = v___y_3355_;
v___y_3304_ = v___y_3357_;
v___y_3305_ = v___y_3356_;
v___y_3306_ = v___y_3359_;
v___y_3307_ = v___y_3358_;
v___y_3308_ = v___x_3372_;
goto v___jp_3297_;
}
}
}
else
{
lean_object* v_a_3362_; lean_object* v_a_3363_; lean_object* v___x_3364_; 
v_a_3362_ = lean_ctor_get(v___x_3361_, 0);
lean_inc(v_a_3362_);
v_a_3363_ = lean_ctor_get(v___x_3361_, 1);
lean_inc(v_a_3363_);
lean_dec_ref_known(v___x_3361_, 2);
v___x_3364_ = lean_box(0);
v___y_3298_ = v___y_3350_;
v___y_3299_ = v___y_3352_;
v___y_3300_ = v_a_3363_;
v___y_3301_ = v___y_3354_;
v___y_3302_ = v_a_3362_;
v___y_3303_ = v___y_3355_;
v___y_3304_ = v___y_3357_;
v___y_3305_ = v___y_3356_;
v___y_3306_ = v___y_3359_;
v___y_3307_ = v___y_3358_;
v___y_3308_ = v___x_3364_;
goto v___jp_3297_;
}
}
else
{
lean_dec_ref(v___y_3358_);
lean_dec_ref(v___y_3357_);
lean_dec(v___y_3356_);
lean_dec_ref(v___y_3355_);
lean_dec(v___y_3352_);
lean_dec(v___y_3351_);
return v___x_3361_;
}
}
v___jp_3375_:
{
lean_object* v___x_3387_; 
v___x_3387_ = l_Lean_Fmt_fmt_x3f(v___y_3386_, v___y_3376_, v___y_3383_);
if (lean_ptr_tag(v___x_3387_) == 0)
{
if (!lean_is_scalar(v___y_3381_))
{
lean_object* v_a_3391_; lean_object* v_a_3392_; lean_object* v_val_3393_; lean_object* v___x_3395_; uint8_t v_isShared_3396_; uint8_t v_isSharedCheck_3400_; 
v_a_3391_ = lean_ctor_get(v___x_3387_, 0);
lean_inc(v_a_3391_);
v_a_3392_ = lean_ctor_get(v___x_3387_, 1);
lean_inc(v_a_3392_);
lean_dec_ref_known(v___x_3387_, 2);
v_val_3393_ = lean_ctor_get(v___y_3381_, 0);
v_isSharedCheck_3400_ = !lean_is_exclusive(v___y_3381_);
if (v_isSharedCheck_3400_ == 0)
{
v___x_3395_ = v___y_3381_;
v_isShared_3396_ = v_isSharedCheck_3400_;
goto v_resetjp_3394_;
}
else
{
lean_inc(v_val_3393_);
lean_dec(v___y_3381_);
v___x_3395_ = lean_box(0);
v_isShared_3396_ = v_isSharedCheck_3400_;
goto v_resetjp_3394_;
}
v_resetjp_3394_:
{
lean_object* v___x_3398_; 
if (v_isShared_3396_ == 0)
{
v___x_3398_ = v___x_3395_;
goto v_reusejp_3397_;
}
else
{
lean_object* v_reuseFailAlloc_3399_; 
v_reuseFailAlloc_3399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3399_, 0, v_val_3393_);
v___x_3398_ = v_reuseFailAlloc_3399_;
goto v_reusejp_3397_;
}
v_reusejp_3397_:
{
v___y_3350_ = v___y_3376_;
v___y_3351_ = v___y_3377_;
v___y_3352_ = v___y_3378_;
v___y_3353_ = v_a_3392_;
v___y_3354_ = v___y_3379_;
v___y_3355_ = v___y_3380_;
v___y_3356_ = v___y_3382_;
v___y_3357_ = v_a_3391_;
v___y_3358_ = v___y_3385_;
v___y_3359_ = v___y_3384_;
v___y_3360_ = v___x_3398_;
goto v___jp_3349_;
}
}
}
else
{
lean_object* v_a_3388_; lean_object* v_a_3389_; lean_object* v___x_3390_; 
v_a_3388_ = lean_ctor_get(v___x_3387_, 0);
lean_inc(v_a_3388_);
v_a_3389_ = lean_ctor_get(v___x_3387_, 1);
lean_inc(v_a_3389_);
lean_dec_ref_known(v___x_3387_, 2);
v___x_3390_ = lean_box(0);
v___y_3350_ = v___y_3376_;
v___y_3351_ = v___y_3377_;
v___y_3352_ = v___y_3378_;
v___y_3353_ = v_a_3389_;
v___y_3354_ = v___y_3379_;
v___y_3355_ = v___y_3380_;
v___y_3356_ = v___y_3382_;
v___y_3357_ = v_a_3388_;
v___y_3358_ = v___y_3385_;
v___y_3359_ = v___y_3384_;
v___y_3360_ = v___x_3390_;
goto v___jp_3349_;
}
}
else
{
lean_dec_ref(v___y_3385_);
lean_dec(v___y_3382_);
lean_dec(v___y_3381_);
lean_dec_ref(v___y_3380_);
lean_dec(v___y_3378_);
lean_dec(v___y_3377_);
return v___x_3387_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoMatch___boxed(lean_object* v_x_3483_, lean_object* v_a_3484_, lean_object* v_a_3485_){
_start:
{
lean_object* v_res_3486_; 
v_res_3486_ = l_Lean_Fmt_fmtDoMatch(v_x_3483_, v_a_3484_, v_a_3485_);
lean_dec_ref(v_a_3484_);
return v_res_3486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1(){
_start:
{
lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; 
v___x_3493_ = l_Lean_Fmt_fmtAttribute;
v___x_3494_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatch___closed__1));
v___x_3495_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___closed__1));
v___x_3496_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoMatch___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3493_, v___x_3494_, v___x_3495_, v___x_3496_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___boxed(lean_object* v_a_3499_){
_start:
{
lean_object* v_res_3500_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1();
v_res_3500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3500_, 0, _res.v0);
}
return v_res_3500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoMatchExpr(lean_object* v_x_3513_, lean_object* v_a_3514_, lean_object* v_a_3515_){
_start:
{
lean_object* v___x_3516_; uint8_t v___x_3517_; 
v___x_3516_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatchExpr___closed__1));
lean_inc(v_x_3513_);
v___x_3517_ = l_Lean_Syntax_isOfKind(v_x_3513_, v___x_3516_);
if (v___x_3517_ == 0)
{
lean_object* v___x_3518_; lean_object* v___x_3519_; 
lean_dec(v_x_3513_);
v___x_3518_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3519_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3519_, 0, v___x_3518_);
lean_ctor_set(v___x_3519_, 1, v_a_3515_);
return v___x_3519_;
}
else
{
lean_object* v___x_3520_; lean_object* v_matchExprTk_3521_; lean_object* v_lbTk_x3f_3523_; lean_object* v_metaTk_x3f_3524_; lean_object* v_metaColonEqTk_x3f_3525_; lean_object* v_falseTk_x3f_3526_; lean_object* v_rbTk_x3f_3527_; lean_object* v___y_3528_; lean_object* v___y_3529_; lean_object* v___x_3573_; lean_object* v___x_3574_; uint8_t v___x_3575_; 
v___x_3520_ = lean_unsigned_to_nat(0u);
v_matchExprTk_3521_ = l_Lean_Syntax_getArg(v_x_3513_, v___x_3520_);
v___x_3573_ = lean_unsigned_to_nat(1u);
v___x_3574_ = l_Lean_Syntax_getArg(v_x_3513_, v___x_3573_);
v___x_3575_ = l_Lean_Syntax_isNone(v___x_3574_);
if (v___x_3575_ == 0)
{
lean_object* v___x_3576_; uint8_t v___x_3577_; 
v___x_3576_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_3574_);
v___x_3577_ = l_Lean_Syntax_matchesNull(v___x_3574_, v___x_3576_);
if (v___x_3577_ == 0)
{
lean_object* v___x_3578_; lean_object* v___x_3579_; 
lean_dec(v___x_3574_);
lean_dec(v_matchExprTk_3521_);
lean_dec(v_x_3513_);
v___x_3578_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3579_, 0, v___x_3578_);
lean_ctor_set(v___x_3579_, 1, v_a_3515_);
return v___x_3579_;
}
else
{
lean_object* v_lbTk_x3f_3580_; lean_object* v_metaTk_x3f_3581_; lean_object* v___x_3582_; lean_object* v_metaColonEqTk_x3f_3583_; lean_object* v___x_3584_; lean_object* v_falseTk_x3f_3585_; lean_object* v___x_3586_; lean_object* v_rbTk_x3f_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; 
v_lbTk_x3f_3580_ = l_Lean_Syntax_getArg(v___x_3574_, v___x_3520_);
v_metaTk_x3f_3581_ = l_Lean_Syntax_getArg(v___x_3574_, v___x_3573_);
v___x_3582_ = lean_unsigned_to_nat(2u);
v_metaColonEqTk_x3f_3583_ = l_Lean_Syntax_getArg(v___x_3574_, v___x_3582_);
v___x_3584_ = lean_unsigned_to_nat(3u);
v_falseTk_x3f_3585_ = l_Lean_Syntax_getArg(v___x_3574_, v___x_3584_);
v___x_3586_ = lean_unsigned_to_nat(4u);
v_rbTk_x3f_3587_ = l_Lean_Syntax_getArg(v___x_3574_, v___x_3586_);
lean_dec(v___x_3574_);
v___x_3588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3588_, 0, v_lbTk_x3f_3580_);
v___x_3589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3589_, 0, v_metaTk_x3f_3581_);
v___x_3590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3590_, 0, v_metaColonEqTk_x3f_3583_);
v___x_3591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3591_, 0, v_falseTk_x3f_3585_);
v___x_3592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3592_, 0, v_rbTk_x3f_3587_);
v_lbTk_x3f_3523_ = v___x_3588_;
v_metaTk_x3f_3524_ = v___x_3589_;
v_metaColonEqTk_x3f_3525_ = v___x_3590_;
v_falseTk_x3f_3526_ = v___x_3591_;
v_rbTk_x3f_3527_ = v___x_3592_;
v___y_3528_ = v_a_3514_;
v___y_3529_ = v_a_3515_;
goto v___jp_3522_;
}
}
else
{
lean_object* v___x_3593_; 
lean_dec(v___x_3574_);
v___x_3593_ = lean_box(0);
v_lbTk_x3f_3523_ = v___x_3593_;
v_metaTk_x3f_3524_ = v___x_3593_;
v_metaColonEqTk_x3f_3525_ = v___x_3593_;
v_falseTk_x3f_3526_ = v___x_3593_;
v_rbTk_x3f_3527_ = v___x_3593_;
v___y_3528_ = v_a_3514_;
v___y_3529_ = v_a_3515_;
goto v___jp_3522_;
}
v___jp_3522_:
{
lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; uint8_t v___x_3533_; 
v___x_3530_ = lean_unsigned_to_nat(4u);
v___x_3531_ = l_Lean_Syntax_getArg(v_x_3513_, v___x_3530_);
v___x_3532_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatchExpr___closed__3));
lean_inc(v___x_3531_);
v___x_3533_ = l_Lean_Syntax_isOfKind(v___x_3531_, v___x_3532_);
if (v___x_3533_ == 0)
{
lean_object* v___x_3534_; lean_object* v___x_3535_; 
lean_dec(v___x_3531_);
lean_dec(v_rbTk_x3f_3527_);
lean_dec(v_falseTk_x3f_3526_);
lean_dec(v_metaColonEqTk_x3f_3525_);
lean_dec(v_metaTk_x3f_3524_);
lean_dec(v_lbTk_x3f_3523_);
lean_dec(v_matchExprTk_3521_);
lean_dec(v_x_3513_);
v___x_3534_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3535_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3535_, 0, v___x_3534_);
lean_ctor_set(v___x_3535_, 1, v___y_3529_);
return v___x_3535_;
}
else
{
lean_object* v___x_3536_; 
v___x_3536_ = l_Lean_Fmt_fmt(v_matchExprTk_3521_, v___y_3528_, v___y_3529_);
if (lean_ptr_tag(v___x_3536_) == 0)
{
lean_object* v_a_3537_; lean_object* v_a_3538_; lean_object* v___x_3539_; 
v_a_3537_ = lean_ctor_get(v___x_3536_, 0);
lean_inc(v_a_3537_);
v_a_3538_ = lean_ctor_get(v___x_3536_, 1);
lean_inc(v_a_3538_);
lean_dec_ref_known(v___x_3536_, 2);
v___x_3539_ = l_Lean_Fmt_fmtNamedArgumentTerm_x3f(v_lbTk_x3f_3523_, v_metaTk_x3f_3524_, v_metaColonEqTk_x3f_3525_, v_falseTk_x3f_3526_, v_rbTk_x3f_3527_, v___y_3528_, v_a_3538_);
if (lean_ptr_tag(v___x_3539_) == 0)
{
lean_object* v_a_3540_; lean_object* v_a_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; uint8_t v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; 
v_a_3540_ = lean_ctor_get(v___x_3539_, 0);
lean_inc(v_a_3540_);
v_a_3541_ = lean_ctor_get(v___x_3539_, 1);
lean_inc(v_a_3541_);
lean_dec_ref_known(v___x_3539_, 2);
v___x_3542_ = lean_unsigned_to_nat(2u);
v___x_3543_ = l_Lean_Syntax_getArg(v_x_3513_, v___x_3542_);
v___x_3544_ = 0;
v___x_3545_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3545_, 0, v___x_3517_);
lean_ctor_set_uint8(v___x_3545_, 1, v___x_3544_);
lean_ctor_set_uint8(v___x_3545_, 2, v___x_3544_);
lean_ctor_set_uint8(v___x_3545_, 3, v___x_3544_);
v___x_3546_ = l_Lean_Fmt_fmt(v___x_3543_, v___y_3528_, v_a_3541_);
if (lean_ptr_tag(v___x_3546_) == 0)
{
lean_object* v_a_3547_; lean_object* v_a_3548_; lean_object* v___x_3549_; lean_object* v_withTk_3550_; lean_object* v___x_3551_; 
v_a_3547_ = lean_ctor_get(v___x_3546_, 0);
lean_inc(v_a_3547_);
v_a_3548_ = lean_ctor_get(v___x_3546_, 1);
lean_inc(v_a_3548_);
lean_dec_ref_known(v___x_3546_, 2);
v___x_3549_ = lean_unsigned_to_nat(3u);
v_withTk_3550_ = l_Lean_Syntax_getArg(v_x_3513_, v___x_3549_);
lean_dec(v_x_3513_);
v___x_3551_ = l_Lean_Fmt_fmt(v_withTk_3550_, v___y_3528_, v_a_3548_);
if (lean_ptr_tag(v___x_3551_) == 0)
{
lean_object* v_a_3552_; lean_object* v_a_3553_; lean_object* v___x_3554_; 
v_a_3552_ = lean_ctor_get(v___x_3551_, 0);
lean_inc(v_a_3552_);
v_a_3553_ = lean_ctor_get(v___x_3551_, 1);
lean_inc(v_a_3553_);
lean_dec_ref_known(v___x_3551_, 2);
v___x_3554_ = l_Lean_Fmt_fmt(v___x_3531_, v___y_3528_, v_a_3553_);
if (lean_ptr_tag(v___x_3554_) == 0)
{
lean_object* v_a_3555_; lean_object* v_a_3556_; lean_object* v___x_3558_; uint8_t v_isShared_3559_; uint8_t v_isSharedCheck_3572_; 
v_a_3555_ = lean_ctor_get(v___x_3554_, 0);
v_a_3556_ = lean_ctor_get(v___x_3554_, 1);
v_isSharedCheck_3572_ = !lean_is_exclusive(v___x_3554_);
if (v_isSharedCheck_3572_ == 0)
{
v___x_3558_ = v___x_3554_;
v_isShared_3559_ = v_isSharedCheck_3572_;
goto v_resetjp_3557_;
}
else
{
lean_inc(v_a_3556_);
lean_inc(v_a_3555_);
lean_dec(v___x_3554_);
v___x_3558_ = lean_box(0);
v_isShared_3559_ = v_isSharedCheck_3572_;
goto v_resetjp_3557_;
}
v_resetjp_3557_:
{
lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3570_; 
v___x_3560_ = lean_mk_empty_array_with_capacity(v___x_3542_);
lean_inc_ref(v___x_3560_);
v___x_3561_ = lean_array_push(v___x_3560_, v_a_3537_);
v___x_3562_ = lean_array_push(v___x_3561_, v_a_3540_);
lean_inc_ref(v___x_3545_);
v___x_3563_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3562_, v___x_3545_);
v___x_3564_ = lean_array_push(v___x_3560_, v___x_3563_);
v___x_3565_ = lean_array_push(v___x_3564_, v_a_3547_);
v___x_3566_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3565_, v___x_3545_);
v___x_3567_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatch___closed__2));
v___x_3568_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_3566_, v_a_3552_, v_a_3555_, v___x_3567_);
if (v_isShared_3559_ == 0)
{
lean_ctor_set(v___x_3558_, 0, v___x_3568_);
v___x_3570_ = v___x_3558_;
goto v_reusejp_3569_;
}
else
{
lean_object* v_reuseFailAlloc_3571_; 
v_reuseFailAlloc_3571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3571_, 0, v___x_3568_);
lean_ctor_set(v_reuseFailAlloc_3571_, 1, v_a_3556_);
v___x_3570_ = v_reuseFailAlloc_3571_;
goto v_reusejp_3569_;
}
v_reusejp_3569_:
{
return v___x_3570_;
}
}
}
else
{
lean_dec(v_a_3552_);
lean_dec(v_a_3547_);
lean_dec_ref_known(v___x_3545_, 0);
lean_dec(v_a_3540_);
lean_dec(v_a_3537_);
return v___x_3554_;
}
}
else
{
lean_dec(v_a_3547_);
lean_dec_ref_known(v___x_3545_, 0);
lean_dec(v_a_3540_);
lean_dec(v_a_3537_);
lean_dec(v___x_3531_);
return v___x_3551_;
}
}
else
{
lean_dec_ref_known(v___x_3545_, 0);
lean_dec(v_a_3540_);
lean_dec(v_a_3537_);
lean_dec(v___x_3531_);
lean_dec(v_x_3513_);
return v___x_3546_;
}
}
else
{
lean_dec(v_a_3537_);
lean_dec(v___x_3531_);
lean_dec(v_x_3513_);
return v___x_3539_;
}
}
else
{
lean_dec(v___x_3531_);
lean_dec(v_rbTk_x3f_3527_);
lean_dec(v_falseTk_x3f_3526_);
lean_dec(v_metaColonEqTk_x3f_3525_);
lean_dec(v_metaTk_x3f_3524_);
lean_dec(v_lbTk_x3f_3523_);
lean_dec(v_x_3513_);
return v___x_3536_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoMatchExpr___boxed(lean_object* v_x_3594_, lean_object* v_a_3595_, lean_object* v_a_3596_){
_start:
{
lean_object* v_res_3597_; 
v_res_3597_ = l_Lean_Fmt_fmtDoMatchExpr(v_x_3594_, v_a_3595_, v_a_3596_);
lean_dec_ref(v_a_3595_);
return v_res_3597_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1(){
_start:
{
lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
v___x_3604_ = l_Lean_Fmt_fmtAttribute;
v___x_3605_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatchExpr___closed__1));
v___x_3606_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___closed__1));
v___x_3607_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoMatchExpr___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_3604_, v___x_3605_, v___x_3606_, v___x_3607_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___boxed(lean_object* v_a_3610_){
_start:
{
lean_object* v_res_3611_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1();
v_res_3611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3611_, 0, _res.v0);
}
return v_res_3611_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorIdx___impl(lean_object* v_x_3612_){
_start:
{
lean_object* v___x_3613_; 
v___x_3613_ = lean_obj_tag_nat(v_x_3612_);
return v___x_3613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorIdx___impl___boxed(lean_object* v_x_3614_){
_start:
{
lean_object* v_res_3615_; 
v_res_3615_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorIdx___impl(v_x_3614_);
lean_dec_ref(v_x_3614_);
return v_res_3615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim___redArg(lean_object* v_t_3616_, lean_object* v_k_3617_){
_start:
{
if (lean_ptr_tag(v_t_3616_) == 0)
{
lean_object* v_lhsWithArrow_3618_; lean_object* v_seq_3619_; lean_object* v___x_3620_; 
v_lhsWithArrow_3618_ = lean_ctor_get(v_t_3616_, 0);
lean_inc_ref(v_lhsWithArrow_3618_);
v_seq_3619_ = lean_ctor_get(v_t_3616_, 1);
lean_inc_ref(v_seq_3619_);
lean_dec_ref_known(v_t_3616_, 2);
v___x_3620_ = lean_apply_2(v_k_3617_, v_lhsWithArrow_3618_, v_seq_3619_);
return v___x_3620_;
}
else
{
lean_object* v_doc_3621_; lean_object* v___x_3622_; 
v_doc_3621_ = lean_ctor_get(v_t_3616_, 0);
lean_inc_ref(v_doc_3621_);
lean_dec_ref_known(v_t_3616_, 1);
v___x_3622_ = lean_apply_1(v_k_3617_, v_doc_3621_);
return v___x_3622_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim(lean_object* v_motive_3623_, lean_object* v_ctorIdx_3624_, lean_object* v_t_3625_, lean_object* v_h_3626_, lean_object* v_k_3627_){
_start:
{
lean_object* v___x_3628_; 
v___x_3628_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim___redArg(v_t_3625_, v_k_3627_);
return v___x_3628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim___boxed(lean_object* v_motive_3629_, lean_object* v_ctorIdx_3630_, lean_object* v_t_3631_, lean_object* v_h_3632_, lean_object* v_k_3633_){
_start:
{
lean_object* v_res_3634_; 
v_res_3634_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim(v_motive_3629_, v_ctorIdx_3630_, v_t_3631_, v_h_3632_, v_k_3633_);
lean_dec(v_ctorIdx_3630_);
return v_res_3634_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_doCatch_elim___redArg(lean_object* v_t_3635_, lean_object* v_doCatch_3636_){
_start:
{
lean_object* v___x_3637_; 
v___x_3637_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim___redArg(v_t_3635_, v_doCatch_3636_);
return v___x_3637_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_doCatch_elim(lean_object* v_motive_3638_, lean_object* v_t_3639_, lean_object* v_h_3640_, lean_object* v_doCatch_3641_){
_start:
{
lean_object* v___x_3642_; 
v___x_3642_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim___redArg(v_t_3639_, v_doCatch_3641_);
return v___x_3642_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_doCatchMatch_elim___redArg(lean_object* v_t_3643_, lean_object* v_doCatchMatch_3644_){
_start:
{
lean_object* v___x_3645_; 
v___x_3645_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim___redArg(v_t_3643_, v_doCatchMatch_3644_);
return v___x_3645_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_doCatchMatch_elim(lean_object* v_motive_3646_, lean_object* v_t_3647_, lean_object* v_h_3648_, lean_object* v_doCatchMatch_3649_){
_start:
{
lean_object* v___x_3650_; 
v___x_3650_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_Handler_ctorElim___redArg(v_t_3647_, v_doCatchMatch_3649_);
return v___x_3650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_hasNewline(lean_object* v_stx_3651_, lean_object* v_a_3652_, lean_object* v_a_3653_){
_start:
{
uint8_t v___x_3654_; lean_object* v___x_3655_; 
v___x_3654_ = 0;
v___x_3655_ = l_Lean_Syntax_getPos_x3f(v_stx_3651_, v___x_3654_);
if (lean_obj_tag(v___x_3655_) == 1)
{
lean_object* v_val_3656_; lean_object* v___x_3657_; 
v_val_3656_ = lean_ctor_get(v___x_3655_, 0);
lean_inc(v_val_3656_);
lean_dec_ref_known(v___x_3655_, 1);
v___x_3657_ = l_Lean_Syntax_getTailPos_x3f(v_stx_3651_, v___x_3654_);
if (lean_obj_tag(v___x_3657_) == 1)
{
lean_object* v_val_3658_; lean_object* v___x_3659_; 
v_val_3658_ = lean_ctor_get(v___x_3657_, 0);
lean_inc(v_val_3658_);
lean_dec_ref_known(v___x_3657_, 1);
v___x_3659_ = l_Lean_Fmt_getLineInfos(v_val_3656_, v_val_3658_, v_a_3652_, v_a_3653_);
if (lean_ptr_tag(v___x_3659_) == 0)
{
lean_object* v_a_3660_; lean_object* v_a_3661_; lean_object* v___x_3663_; uint8_t v_isShared_3664_; uint8_t v_isSharedCheck_3672_; 
v_a_3660_ = lean_ctor_get(v___x_3659_, 0);
v_a_3661_ = lean_ctor_get(v___x_3659_, 1);
v_isSharedCheck_3672_ = !lean_is_exclusive(v___x_3659_);
if (v_isSharedCheck_3672_ == 0)
{
v___x_3663_ = v___x_3659_;
v_isShared_3664_ = v_isSharedCheck_3672_;
goto v_resetjp_3662_;
}
else
{
lean_inc(v_a_3661_);
lean_inc(v_a_3660_);
lean_dec(v___x_3659_);
v___x_3663_ = lean_box(0);
v_isShared_3664_ = v_isSharedCheck_3672_;
goto v_resetjp_3662_;
}
v_resetjp_3662_:
{
lean_object* v___x_3665_; lean_object* v___x_3666_; uint8_t v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3670_; 
v___x_3665_ = lean_unsigned_to_nat(1u);
v___x_3666_ = lean_array_get_size(v_a_3660_);
lean_dec(v_a_3660_);
v___x_3667_ = lean_nat_dec_lt(v___x_3665_, v___x_3666_);
v___x_3668_ = lean_box(v___x_3667_);
if (v_isShared_3664_ == 0)
{
lean_ctor_set(v___x_3663_, 0, v___x_3668_);
v___x_3670_ = v___x_3663_;
goto v_reusejp_3669_;
}
else
{
lean_object* v_reuseFailAlloc_3671_; 
v_reuseFailAlloc_3671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3671_, 0, v___x_3668_);
lean_ctor_set(v_reuseFailAlloc_3671_, 1, v_a_3661_);
v___x_3670_ = v_reuseFailAlloc_3671_;
goto v_reusejp_3669_;
}
v_reusejp_3669_:
{
return v___x_3670_;
}
}
}
else
{
lean_object* v_a_3673_; lean_object* v_a_3674_; lean_object* v___x_3676_; uint8_t v_isShared_3677_; uint8_t v_isSharedCheck_3681_; 
v_a_3673_ = lean_ctor_get(v___x_3659_, 0);
v_a_3674_ = lean_ctor_get(v___x_3659_, 1);
v_isSharedCheck_3681_ = !lean_is_exclusive(v___x_3659_);
if (v_isSharedCheck_3681_ == 0)
{
v___x_3676_ = v___x_3659_;
v_isShared_3677_ = v_isSharedCheck_3681_;
goto v_resetjp_3675_;
}
else
{
lean_inc(v_a_3674_);
lean_inc(v_a_3673_);
lean_dec(v___x_3659_);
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
lean_object* v___x_3682_; lean_object* v___x_3683_; 
lean_dec(v___x_3657_);
lean_dec(v_val_3656_);
v___x_3682_ = lean_box(v___x_3654_);
v___x_3683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3683_, 0, v___x_3682_);
lean_ctor_set(v___x_3683_, 1, v_a_3653_);
return v___x_3683_;
}
}
else
{
lean_object* v___x_3684_; lean_object* v___x_3685_; 
lean_dec(v___x_3655_);
v___x_3684_ = lean_box(v___x_3654_);
v___x_3685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3685_, 0, v___x_3684_);
lean_ctor_set(v___x_3685_, 1, v_a_3653_);
return v___x_3685_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_hasNewline___boxed(lean_object* v_stx_3686_, lean_object* v_a_3687_, lean_object* v_a_3688_){
_start:
{
lean_object* v_res_3689_; 
v_res_3689_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_hasNewline(v_stx_3686_, v_a_3687_, v_a_3688_);
lean_dec_ref(v_a_3687_);
lean_dec(v_stx_3686_);
return v_res_3689_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__1(void){
_start:
{
lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; 
v___x_3691_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__0));
v___x_3692_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_3693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3693_, 0, v___x_3692_);
lean_ctor_set(v___x_3693_, 1, v___x_3691_);
return v___x_3693_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0(uint8_t v_allowFlattening_3694_, size_t v_sz_3695_, size_t v_i_3696_, lean_object* v_bs_3697_){
_start:
{
uint8_t v___x_3698_; 
v___x_3698_ = lean_usize_dec_lt(v_i_3696_, v_sz_3695_);
if (v___x_3698_ == 0)
{
return v_bs_3697_;
}
else
{
lean_object* v_v_3699_; lean_object* v___x_3700_; lean_object* v_bs_x27_3701_; lean_object* v___y_3703_; 
v_v_3699_ = lean_array_uget(v_bs_3697_, v_i_3696_);
v___x_3700_ = lean_unsigned_to_nat(0u);
v_bs_x27_3701_ = lean_array_uset(v_bs_3697_, v_i_3696_, v___x_3700_);
if (lean_obj_tag(v_v_3699_) == 0)
{
lean_object* v_lhsWithArrow_3708_; lean_object* v_seq_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; 
v_lhsWithArrow_3708_ = lean_ctor_get(v_v_3699_, 0);
lean_inc_ref(v_lhsWithArrow_3708_);
v_seq_3709_ = lean_ctor_get(v_v_3699_, 1);
lean_inc_ref(v_seq_3709_);
lean_dec_ref_known(v_v_3699_, 2);
v___x_3710_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__1);
v___x_3711_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_lhsWithArrow_3708_, v___x_3710_, v_seq_3709_, v_allowFlattening_3694_);
v___y_3703_ = v___x_3711_;
goto v___jp_3702_;
}
else
{
lean_object* v_doc_3712_; 
v_doc_3712_ = lean_ctor_get(v_v_3699_, 0);
lean_inc_ref(v_doc_3712_);
lean_dec_ref_known(v_v_3699_, 1);
v___y_3703_ = v_doc_3712_;
goto v___jp_3702_;
}
v___jp_3702_:
{
size_t v___x_3704_; size_t v___x_3705_; lean_object* v___x_3706_; 
v___x_3704_ = ((size_t)1ULL);
v___x_3705_ = lean_usize_add(v_i_3696_, v___x_3704_);
v___x_3706_ = lean_array_uset(v_bs_x27_3701_, v_i_3696_, v___y_3703_);
v_i_3696_ = v___x_3705_;
v_bs_3697_ = v___x_3706_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___boxed(lean_object* v_allowFlattening_3713_, lean_object* v_sz_3714_, lean_object* v_i_3715_, lean_object* v_bs_3716_){
_start:
{
uint8_t v_allowFlattening_boxed_3717_; size_t v_sz_boxed_3718_; size_t v_i_boxed_3719_; lean_object* v_res_3720_; 
v_allowFlattening_boxed_3717_ = lean_unbox(v_allowFlattening_3713_);
v_sz_boxed_3718_ = lean_unbox_usize(v_sz_3714_);
lean_dec(v_sz_3714_);
v_i_boxed_3719_ = lean_unbox_usize(v_i_3715_);
lean_dec(v_i_3715_);
v_res_3720_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0(v_allowFlattening_boxed_3717_, v_sz_boxed_3718_, v_i_boxed_3719_, v_bs_3716_);
return v_res_3720_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___lam__0(lean_object* v___y_3721_){
_start:
{
lean_inc_ref(v___y_3721_);
return v___y_3721_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___lam__0___boxed(lean_object* v___y_3722_){
_start:
{
lean_object* v_res_3723_; 
v_res_3723_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___lam__0(v___y_3722_);
lean_dec_ref(v___y_3722_);
return v_res_3723_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___closed__1(void){
_start:
{
lean_object* v___f_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; 
v___f_3725_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___closed__0));
v___x_3726_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_3727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3727_, 0, v___x_3726_);
lean_ctor_set(v___x_3727_, 1, v___f_3725_);
return v___x_3727_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1(size_t v_sz_3728_, size_t v_i_3729_, lean_object* v_bs_3730_){
_start:
{
uint8_t v___x_3731_; 
v___x_3731_ = lean_usize_dec_lt(v_i_3729_, v_sz_3728_);
if (v___x_3731_ == 0)
{
return v_bs_3730_;
}
else
{
lean_object* v_v_3732_; lean_object* v___x_3733_; lean_object* v_bs_x27_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; size_t v___x_3738_; size_t v___x_3739_; lean_object* v___x_3740_; 
v_v_3732_ = lean_array_uget(v_bs_3730_, v_i_3729_);
v___x_3733_ = lean_unsigned_to_nat(0u);
v_bs_x27_3734_ = lean_array_uset(v_bs_3730_, v_i_3729_, v___x_3733_);
v___x_3735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3735_, 0, v_v_3732_);
v___x_3736_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___closed__1);
v___x_3737_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_3735_, v___x_3736_);
v___x_3738_ = ((size_t)1ULL);
v___x_3739_ = lean_usize_add(v_i_3729_, v___x_3738_);
v___x_3740_ = lean_array_uset(v_bs_x27_3734_, v_i_3729_, v___x_3737_);
v_i_3729_ = v___x_3739_;
v_bs_3730_ = v___x_3740_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1___boxed(lean_object* v_sz_3742_, lean_object* v_i_3743_, lean_object* v_bs_3744_){
_start:
{
size_t v_sz_boxed_3745_; size_t v_i_boxed_3746_; lean_object* v_res_3747_; 
v_sz_boxed_3745_ = lean_unbox_usize(v_sz_3742_);
lean_dec(v_sz_3742_);
v_i_boxed_3746_ = lean_unbox_usize(v_i_3743_);
lean_dec(v_i_3743_);
v_res_3747_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1(v_sz_boxed_3745_, v_i_boxed_3746_, v_bs_3744_);
return v_res_3747_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk(lean_object* v_tryTk_3748_, lean_object* v_trySeq_3749_, lean_object* v_handlers_3750_, lean_object* v_finallyTk_3751_, lean_object* v_finallySeq_3752_, uint8_t v_allowFlattening_3753_){
_start:
{
lean_object* v___x_3754_; lean_object* v_tryBlock_3755_; size_t v_sz_3756_; size_t v___x_3757_; lean_object* v_handlerBlocks_3758_; lean_object* v_finallyBlock_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v_blocks_3765_; size_t v_sz_3766_; lean_object* v_blocks_3767_; lean_object* v_doc_3768_; lean_object* v___x_3769_; uint8_t v___x_3770_; 
v___x_3754_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0___closed__1);
v_tryBlock_3755_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_tryTk_3748_, v___x_3754_, v_trySeq_3749_, v_allowFlattening_3753_);
v_sz_3756_ = lean_array_size(v_handlers_3750_);
v___x_3757_ = ((size_t)0ULL);
v_handlerBlocks_3758_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__0(v_allowFlattening_3753_, v_sz_3756_, v___x_3757_, v_handlers_3750_);
v_finallyBlock_3759_ = l_Lean_Fmt_TaggedDoc_stickyCombine(v_finallyTk_3751_, v___x_3754_, v_finallySeq_3752_, v_allowFlattening_3753_);
v___x_3760_ = lean_unsigned_to_nat(1u);
v___x_3761_ = lean_mk_empty_array_with_capacity(v___x_3760_);
lean_inc_ref(v___x_3761_);
v___x_3762_ = lean_array_push(v___x_3761_, v_tryBlock_3755_);
v___x_3763_ = l_Array_append___redArg(v___x_3762_, v_handlerBlocks_3758_);
lean_dec_ref(v_handlerBlocks_3758_);
v___x_3764_ = lean_array_push(v___x_3761_, v_finallyBlock_3759_);
v_blocks_3765_ = l_Array_append___redArg(v___x_3763_, v___x_3764_);
lean_dec_ref(v___x_3764_);
v_sz_3766_ = lean_array_size(v_blocks_3765_);
v_blocks_3767_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk_spec__1(v_sz_3766_, v___x_3757_, v_blocks_3765_);
v_doc_3768_ = l_Lean_Fmt_TaggedDoc_combine(v_blocks_3767_);
v___x_3769_ = lean_array_get_size(v_blocks_3767_);
lean_dec_ref(v_blocks_3767_);
v___x_3770_ = lean_nat_dec_lt(v___x_3760_, v___x_3769_);
if (v___x_3770_ == 0)
{
return v_doc_3768_;
}
else
{
lean_object* v___x_3771_; 
v___x_3771_ = l_Lean_Fmt_TaggedDoc_aligned(v_doc_3768_);
return v___x_3771_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk___boxed(lean_object* v_tryTk_3772_, lean_object* v_trySeq_3773_, lean_object* v_handlers_3774_, lean_object* v_finallyTk_3775_, lean_object* v_finallySeq_3776_, lean_object* v_allowFlattening_3777_){
_start:
{
uint8_t v_allowFlattening_boxed_3778_; lean_object* v_res_3779_; 
v_allowFlattening_boxed_3778_ = lean_unbox(v_allowFlattening_3777_);
v_res_3779_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk(v_tryTk_3772_, v_trySeq_3773_, v_handlers_3774_, v_finallyTk_3775_, v_finallySeq_3776_, v_allowFlattening_boxed_3778_);
return v_res_3779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0(size_t v_sz_3792_, size_t v_i_3793_, lean_object* v_bs_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_){
_start:
{
uint8_t v___x_3797_; 
v___x_3797_ = lean_usize_dec_lt(v_i_3793_, v_sz_3792_);
if (v___x_3797_ == 0)
{
lean_object* v___x_3798_; 
v___x_3798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3798_, 0, v_bs_3794_);
lean_ctor_set(v___x_3798_, 1, v___y_3796_);
return v___x_3798_;
}
else
{
lean_object* v___x_3799_; lean_object* v_v_3800_; lean_object* v___x_3801_; lean_object* v_bs_x27_3802_; lean_object* v_a_3804_; lean_object* v_a_3805_; lean_object* v___x_3810_; uint8_t v___x_3811_; 
v___x_3799_ = lean_unsigned_to_nat(1u);
v_v_3800_ = lean_array_uget(v_bs_3794_, v_i_3793_);
v___x_3801_ = lean_unsigned_to_nat(0u);
v_bs_x27_3802_ = lean_array_uset(v_bs_3794_, v_i_3793_, v___x_3801_);
v___x_3810_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__1));
lean_inc(v_v_3800_);
v___x_3811_ = l_Lean_Syntax_isOfKind(v_v_3800_, v___x_3810_);
if (v___x_3811_ == 0)
{
lean_object* v___x_3812_; uint8_t v___x_3813_; 
v___x_3812_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___closed__3));
lean_inc(v_v_3800_);
v___x_3813_ = l_Lean_Syntax_isOfKind(v_v_3800_, v___x_3812_);
if (v___x_3813_ == 0)
{
lean_object* v___x_3814_; lean_object* v___x_3815_; 
lean_dec_ref(v_bs_x27_3802_);
lean_dec(v_v_3800_);
v___x_3814_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3815_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3815_, 0, v___x_3814_);
lean_ctor_set(v___x_3815_, 1, v___y_3796_);
return v___x_3815_;
}
else
{
lean_object* v___x_3816_; lean_object* v___x_3817_; uint8_t v___x_3818_; 
v___x_3816_ = l_Lean_Syntax_getArg(v_v_3800_, v___x_3799_);
v___x_3817_ = ((lean_object*)(l_Lean_Fmt_fmtDoMatch___closed__4));
lean_inc(v___x_3816_);
v___x_3818_ = l_Lean_Syntax_isOfKind(v___x_3816_, v___x_3817_);
if (v___x_3818_ == 0)
{
lean_object* v___x_3819_; lean_object* v___x_3820_; 
lean_dec(v___x_3816_);
lean_dec_ref(v_bs_x27_3802_);
lean_dec(v_v_3800_);
v___x_3819_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3820_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3820_, 0, v___x_3819_);
lean_ctor_set(v___x_3820_, 1, v___y_3796_);
return v___x_3820_;
}
else
{
lean_object* v___x_3821_; lean_object* v___x_3822_; 
v___x_3821_ = l_Lean_Syntax_getArg(v_v_3800_, v___x_3801_);
lean_dec(v_v_3800_);
v___x_3822_ = l_Lean_Fmt_fmt(v___x_3821_, v___y_3795_, v___y_3796_);
if (lean_ptr_tag(v___x_3822_) == 0)
{
lean_object* v_a_3823_; lean_object* v_a_3824_; lean_object* v___x_3825_; 
v_a_3823_ = lean_ctor_get(v___x_3822_, 0);
lean_inc(v_a_3823_);
v_a_3824_ = lean_ctor_get(v___x_3822_, 1);
lean_inc(v_a_3824_);
lean_dec_ref_known(v___x_3822_, 2);
v___x_3825_ = l_Lean_Fmt_fmt(v___x_3816_, v___y_3795_, v_a_3824_);
if (lean_ptr_tag(v___x_3825_) == 0)
{
lean_object* v_a_3826_; lean_object* v_a_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; 
v_a_3826_ = lean_ctor_get(v___x_3825_, 0);
lean_inc(v_a_3826_);
v_a_3827_ = lean_ctor_get(v___x_3825_, 1);
lean_inc(v_a_3827_);
lean_dec_ref_known(v___x_3825_, 2);
v___x_3828_ = l_Lean_Fmt_Layouts_matchDeclaration(v_a_3823_, v_a_3826_);
v___x_3829_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3829_, 0, v___x_3828_);
v_a_3804_ = v___x_3829_;
v_a_3805_ = v_a_3827_;
goto v___jp_3803_;
}
else
{
lean_object* v_a_3830_; lean_object* v_a_3831_; lean_object* v___x_3833_; uint8_t v_isShared_3834_; uint8_t v_isSharedCheck_3838_; 
lean_dec(v_a_3823_);
lean_dec_ref(v_bs_x27_3802_);
v_a_3830_ = lean_ctor_get(v___x_3825_, 0);
v_a_3831_ = lean_ctor_get(v___x_3825_, 1);
v_isSharedCheck_3838_ = !lean_is_exclusive(v___x_3825_);
if (v_isSharedCheck_3838_ == 0)
{
v___x_3833_ = v___x_3825_;
v_isShared_3834_ = v_isSharedCheck_3838_;
goto v_resetjp_3832_;
}
else
{
lean_inc(v_a_3831_);
lean_inc(v_a_3830_);
lean_dec(v___x_3825_);
v___x_3833_ = lean_box(0);
v_isShared_3834_ = v_isSharedCheck_3838_;
goto v_resetjp_3832_;
}
v_resetjp_3832_:
{
lean_object* v___x_3836_; 
if (v_isShared_3834_ == 0)
{
v___x_3836_ = v___x_3833_;
goto v_reusejp_3835_;
}
else
{
lean_object* v_reuseFailAlloc_3837_; 
v_reuseFailAlloc_3837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3837_, 0, v_a_3830_);
lean_ctor_set(v_reuseFailAlloc_3837_, 1, v_a_3831_);
v___x_3836_ = v_reuseFailAlloc_3837_;
goto v_reusejp_3835_;
}
v_reusejp_3835_:
{
return v___x_3836_;
}
}
}
}
else
{
lean_object* v_a_3839_; lean_object* v_a_3840_; lean_object* v___x_3842_; uint8_t v_isShared_3843_; uint8_t v_isSharedCheck_3847_; 
lean_dec(v___x_3816_);
lean_dec_ref(v_bs_x27_3802_);
v_a_3839_ = lean_ctor_get(v___x_3822_, 0);
v_a_3840_ = lean_ctor_get(v___x_3822_, 1);
v_isSharedCheck_3847_ = !lean_is_exclusive(v___x_3822_);
if (v_isSharedCheck_3847_ == 0)
{
v___x_3842_ = v___x_3822_;
v_isShared_3843_ = v_isSharedCheck_3847_;
goto v_resetjp_3841_;
}
else
{
lean_inc(v_a_3840_);
lean_inc(v_a_3839_);
lean_dec(v___x_3822_);
v___x_3842_ = lean_box(0);
v_isShared_3843_ = v_isSharedCheck_3847_;
goto v_resetjp_3841_;
}
v_resetjp_3841_:
{
lean_object* v___x_3845_; 
if (v_isShared_3843_ == 0)
{
v___x_3845_ = v___x_3842_;
goto v_reusejp_3844_;
}
else
{
lean_object* v_reuseFailAlloc_3846_; 
v_reuseFailAlloc_3846_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3846_, 0, v_a_3839_);
lean_ctor_set(v_reuseFailAlloc_3846_, 1, v_a_3840_);
v___x_3845_ = v_reuseFailAlloc_3846_;
goto v_reusejp_3844_;
}
v_reusejp_3844_:
{
return v___x_3845_;
}
}
}
}
}
}
else
{
lean_object* v___x_3848_; lean_object* v___y_3850_; lean_object* v___y_3851_; lean_object* v___y_3852_; lean_object* v___y_3853_; lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v_colonTk_x3f_3910_; lean_object* v_type_x3f_3911_; lean_object* v___y_3912_; lean_object* v___y_3913_; lean_object* v___x_3963_; uint8_t v___x_3964_; 
v___x_3848_ = lean_unsigned_to_nat(2u);
v___x_3907_ = l_Lean_Syntax_getArg(v_v_3800_, v___x_3801_);
v___x_3908_ = l_Lean_Syntax_getArg(v_v_3800_, v___x_3799_);
v___x_3963_ = l_Lean_Syntax_getArg(v_v_3800_, v___x_3848_);
v___x_3964_ = l_Lean_Syntax_isNone(v___x_3963_);
if (v___x_3964_ == 0)
{
uint8_t v___x_3965_; 
lean_inc(v___x_3963_);
v___x_3965_ = l_Lean_Syntax_matchesNull(v___x_3963_, v___x_3848_);
if (v___x_3965_ == 0)
{
lean_object* v___x_3966_; lean_object* v___x_3967_; 
lean_dec(v___x_3963_);
lean_dec(v___x_3908_);
lean_dec(v___x_3907_);
lean_dec_ref(v_bs_x27_3802_);
lean_dec(v_v_3800_);
v___x_3966_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3967_, 0, v___x_3966_);
lean_ctor_set(v___x_3967_, 1, v___y_3796_);
return v___x_3967_;
}
else
{
lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; lean_object* v___x_3971_; 
v___x_3968_ = l_Lean_Syntax_getArg(v___x_3963_, v___x_3801_);
v___x_3969_ = l_Lean_Syntax_getArg(v___x_3963_, v___x_3799_);
lean_dec(v___x_3963_);
v___x_3970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3970_, 0, v___x_3968_);
v___x_3971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3971_, 0, v___x_3969_);
v_colonTk_x3f_3910_ = v___x_3970_;
v_type_x3f_3911_ = v___x_3971_;
v___y_3912_ = v___y_3795_;
v___y_3913_ = v___y_3796_;
goto v___jp_3909_;
}
}
else
{
lean_object* v___x_3972_; 
lean_dec(v___x_3963_);
v___x_3972_ = lean_box(0);
v_colonTk_x3f_3910_ = v___x_3972_;
v_type_x3f_3911_ = v___x_3972_;
v___y_3912_ = v___y_3795_;
v___y_3913_ = v___y_3796_;
goto v___jp_3909_;
}
v___jp_3849_:
{
lean_object* v___x_3858_; 
v___x_3858_ = l_Lean_Fmt_fmt_x3f(v___y_3857_, v___y_3855_, v___y_3852_);
if (lean_ptr_tag(v___x_3858_) == 0)
{
lean_object* v_a_3859_; lean_object* v_a_3860_; lean_object* v___x_3861_; 
v_a_3859_ = lean_ctor_get(v___x_3858_, 0);
lean_inc(v_a_3859_);
v_a_3860_ = lean_ctor_get(v___x_3858_, 1);
lean_inc(v_a_3860_);
lean_dec_ref_known(v___x_3858_, 2);
v___x_3861_ = l_Lean_Fmt_fmt(v___y_3853_, v___y_3855_, v_a_3860_);
if (lean_ptr_tag(v___x_3861_) == 0)
{
lean_object* v_a_3862_; lean_object* v_a_3863_; lean_object* v___x_3864_; 
v_a_3862_ = lean_ctor_get(v___x_3861_, 0);
lean_inc(v_a_3862_);
v_a_3863_ = lean_ctor_get(v___x_3861_, 1);
lean_inc(v_a_3863_);
lean_dec_ref_known(v___x_3861_, 2);
v___x_3864_ = l_Lean_Fmt_fmt(v___y_3854_, v___y_3855_, v_a_3863_);
if (lean_ptr_tag(v___x_3864_) == 0)
{
lean_object* v_a_3865_; lean_object* v_a_3866_; uint8_t v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; 
v_a_3865_ = lean_ctor_get(v___x_3864_, 0);
lean_inc(v_a_3865_);
v_a_3866_ = lean_ctor_get(v___x_3864_, 1);
lean_inc(v_a_3866_);
lean_dec_ref_known(v___x_3864_, 2);
v___x_3867_ = 0;
v___x_3868_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3868_, 0, v___x_3811_);
lean_ctor_set_uint8(v___x_3868_, 1, v___x_3867_);
lean_ctor_set_uint8(v___x_3868_, 2, v___x_3811_);
lean_ctor_set_uint8(v___x_3868_, 3, v___x_3811_);
v___x_3869_ = l_Lean_Fmt_Layouts_typeAscription(v___y_3851_, v___y_3850_, v_a_3859_, v___x_3868_);
lean_dec_ref_known(v___x_3868_, 0);
v___x_3870_ = lean_mk_empty_array_with_capacity(v___x_3848_);
lean_inc_ref(v___x_3870_);
v___x_3871_ = lean_array_push(v___x_3870_, v___y_3856_);
v___x_3872_ = lean_array_push(v___x_3871_, v___x_3869_);
v___x_3873_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3873_, 0, v___x_3811_);
lean_ctor_set_uint8(v___x_3873_, 1, v___x_3867_);
lean_ctor_set_uint8(v___x_3873_, 2, v___x_3867_);
lean_ctor_set_uint8(v___x_3873_, 3, v___x_3867_);
v___x_3874_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_3872_, v___x_3873_);
v___x_3875_ = l_Lean_Fmt_TaggedDoc_hardNested(v___x_3874_);
v___x_3876_ = lean_array_push(v___x_3870_, v___x_3875_);
v___x_3877_ = lean_array_push(v___x_3876_, v_a_3862_);
v___x_3878_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_3877_);
lean_dec_ref(v___x_3877_);
v___x_3879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3879_, 0, v___x_3878_);
lean_ctor_set(v___x_3879_, 1, v_a_3865_);
v_a_3804_ = v___x_3879_;
v_a_3805_ = v_a_3866_;
goto v___jp_3803_;
}
else
{
lean_object* v_a_3880_; lean_object* v_a_3881_; lean_object* v___x_3883_; uint8_t v_isShared_3884_; uint8_t v_isSharedCheck_3888_; 
lean_dec(v_a_3862_);
lean_dec(v_a_3859_);
lean_dec_ref(v___y_3856_);
lean_dec_ref(v___y_3851_);
lean_dec_ref(v___y_3850_);
lean_dec_ref(v_bs_x27_3802_);
v_a_3880_ = lean_ctor_get(v___x_3864_, 0);
v_a_3881_ = lean_ctor_get(v___x_3864_, 1);
v_isSharedCheck_3888_ = !lean_is_exclusive(v___x_3864_);
if (v_isSharedCheck_3888_ == 0)
{
v___x_3883_ = v___x_3864_;
v_isShared_3884_ = v_isSharedCheck_3888_;
goto v_resetjp_3882_;
}
else
{
lean_inc(v_a_3881_);
lean_inc(v_a_3880_);
lean_dec(v___x_3864_);
v___x_3883_ = lean_box(0);
v_isShared_3884_ = v_isSharedCheck_3888_;
goto v_resetjp_3882_;
}
v_resetjp_3882_:
{
lean_object* v___x_3886_; 
if (v_isShared_3884_ == 0)
{
v___x_3886_ = v___x_3883_;
goto v_reusejp_3885_;
}
else
{
lean_object* v_reuseFailAlloc_3887_; 
v_reuseFailAlloc_3887_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3887_, 0, v_a_3880_);
lean_ctor_set(v_reuseFailAlloc_3887_, 1, v_a_3881_);
v___x_3886_ = v_reuseFailAlloc_3887_;
goto v_reusejp_3885_;
}
v_reusejp_3885_:
{
return v___x_3886_;
}
}
}
}
else
{
lean_object* v_a_3889_; lean_object* v_a_3890_; lean_object* v___x_3892_; uint8_t v_isShared_3893_; uint8_t v_isSharedCheck_3897_; 
lean_dec(v_a_3859_);
lean_dec_ref(v___y_3856_);
lean_dec(v___y_3854_);
lean_dec_ref(v___y_3851_);
lean_dec_ref(v___y_3850_);
lean_dec_ref(v_bs_x27_3802_);
v_a_3889_ = lean_ctor_get(v___x_3861_, 0);
v_a_3890_ = lean_ctor_get(v___x_3861_, 1);
v_isSharedCheck_3897_ = !lean_is_exclusive(v___x_3861_);
if (v_isSharedCheck_3897_ == 0)
{
v___x_3892_ = v___x_3861_;
v_isShared_3893_ = v_isSharedCheck_3897_;
goto v_resetjp_3891_;
}
else
{
lean_inc(v_a_3890_);
lean_inc(v_a_3889_);
lean_dec(v___x_3861_);
v___x_3892_ = lean_box(0);
v_isShared_3893_ = v_isSharedCheck_3897_;
goto v_resetjp_3891_;
}
v_resetjp_3891_:
{
lean_object* v___x_3895_; 
if (v_isShared_3893_ == 0)
{
v___x_3895_ = v___x_3892_;
goto v_reusejp_3894_;
}
else
{
lean_object* v_reuseFailAlloc_3896_; 
v_reuseFailAlloc_3896_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3896_, 0, v_a_3889_);
lean_ctor_set(v_reuseFailAlloc_3896_, 1, v_a_3890_);
v___x_3895_ = v_reuseFailAlloc_3896_;
goto v_reusejp_3894_;
}
v_reusejp_3894_:
{
return v___x_3895_;
}
}
}
}
else
{
lean_object* v_a_3898_; lean_object* v_a_3899_; lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3906_; 
lean_dec_ref(v___y_3856_);
lean_dec(v___y_3854_);
lean_dec(v___y_3853_);
lean_dec_ref(v___y_3851_);
lean_dec_ref(v___y_3850_);
lean_dec_ref(v_bs_x27_3802_);
v_a_3898_ = lean_ctor_get(v___x_3858_, 0);
v_a_3899_ = lean_ctor_get(v___x_3858_, 1);
v_isSharedCheck_3906_ = !lean_is_exclusive(v___x_3858_);
if (v_isSharedCheck_3906_ == 0)
{
v___x_3901_ = v___x_3858_;
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
else
{
lean_inc(v_a_3899_);
lean_inc(v_a_3898_);
lean_dec(v___x_3858_);
v___x_3901_ = lean_box(0);
v_isShared_3902_ = v_isSharedCheck_3906_;
goto v_resetjp_3900_;
}
v_resetjp_3900_:
{
lean_object* v___x_3904_; 
if (v_isShared_3902_ == 0)
{
v___x_3904_ = v___x_3901_;
goto v_reusejp_3903_;
}
else
{
lean_object* v_reuseFailAlloc_3905_; 
v_reuseFailAlloc_3905_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3905_, 0, v_a_3898_);
lean_ctor_set(v_reuseFailAlloc_3905_, 1, v_a_3899_);
v___x_3904_ = v_reuseFailAlloc_3905_;
goto v_reusejp_3903_;
}
v_reusejp_3903_:
{
return v___x_3904_;
}
}
}
}
v___jp_3909_:
{
lean_object* v___x_3914_; 
v___x_3914_ = l_Lean_Fmt_fmt(v___x_3907_, v___y_3912_, v___y_3913_);
if (lean_ptr_tag(v___x_3914_) == 0)
{
lean_object* v_a_3915_; lean_object* v_a_3916_; lean_object* v___x_3917_; 
v_a_3915_ = lean_ctor_get(v___x_3914_, 0);
lean_inc(v_a_3915_);
v_a_3916_ = lean_ctor_get(v___x_3914_, 1);
lean_inc(v_a_3916_);
lean_dec_ref_known(v___x_3914_, 2);
v___x_3917_ = l_Lean_Fmt_fmt(v___x_3908_, v___y_3912_, v_a_3916_);
if (lean_ptr_tag(v___x_3917_) == 0)
{
lean_object* v_a_3918_; lean_object* v_a_3919_; lean_object* v___x_3920_; 
v_a_3918_ = lean_ctor_get(v___x_3917_, 0);
lean_inc(v_a_3918_);
v_a_3919_ = lean_ctor_get(v___x_3917_, 1);
lean_inc(v_a_3919_);
lean_dec_ref_known(v___x_3917_, 2);
v___x_3920_ = l_Lean_Fmt_fmt_x3f(v_colonTk_x3f_3910_, v___y_3912_, v_a_3919_);
if (lean_ptr_tag(v___x_3920_) == 0)
{
lean_object* v_a_3921_; lean_object* v_a_3922_; lean_object* v___x_3923_; lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v___x_3926_; 
v_a_3921_ = lean_ctor_get(v___x_3920_, 0);
lean_inc(v_a_3921_);
v_a_3922_ = lean_ctor_get(v___x_3920_, 1);
lean_inc(v_a_3922_);
lean_dec_ref_known(v___x_3920_, 2);
v___x_3923_ = lean_unsigned_to_nat(3u);
v___x_3924_ = l_Lean_Syntax_getArg(v_v_3800_, v___x_3923_);
v___x_3925_ = lean_unsigned_to_nat(4u);
v___x_3926_ = l_Lean_Syntax_getArg(v_v_3800_, v___x_3925_);
lean_dec(v_v_3800_);
if (!lean_is_scalar(v_type_x3f_3911_))
{
lean_object* v_val_3928_; lean_object* v___x_3930_; uint8_t v_isShared_3931_; uint8_t v_isSharedCheck_3935_; 
v_val_3928_ = lean_ctor_get(v_type_x3f_3911_, 0);
v_isSharedCheck_3935_ = !lean_is_exclusive(v_type_x3f_3911_);
if (v_isSharedCheck_3935_ == 0)
{
v___x_3930_ = v_type_x3f_3911_;
v_isShared_3931_ = v_isSharedCheck_3935_;
goto v_resetjp_3929_;
}
else
{
lean_inc(v_val_3928_);
lean_dec(v_type_x3f_3911_);
v___x_3930_ = lean_box(0);
v_isShared_3931_ = v_isSharedCheck_3935_;
goto v_resetjp_3929_;
}
v_resetjp_3929_:
{
lean_object* v___x_3933_; 
if (v_isShared_3931_ == 0)
{
v___x_3933_ = v___x_3930_;
goto v_reusejp_3932_;
}
else
{
lean_object* v_reuseFailAlloc_3934_; 
v_reuseFailAlloc_3934_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3934_, 0, v_val_3928_);
v___x_3933_ = v_reuseFailAlloc_3934_;
goto v_reusejp_3932_;
}
v_reusejp_3932_:
{
v___y_3850_ = v_a_3921_;
v___y_3851_ = v_a_3918_;
v___y_3852_ = v_a_3922_;
v___y_3853_ = v___x_3924_;
v___y_3854_ = v___x_3926_;
v___y_3855_ = v___y_3912_;
v___y_3856_ = v_a_3915_;
v___y_3857_ = v___x_3933_;
goto v___jp_3849_;
}
}
}
else
{
lean_object* v___x_3927_; 
v___x_3927_ = lean_box(0);
v___y_3850_ = v_a_3921_;
v___y_3851_ = v_a_3918_;
v___y_3852_ = v_a_3922_;
v___y_3853_ = v___x_3924_;
v___y_3854_ = v___x_3926_;
v___y_3855_ = v___y_3912_;
v___y_3856_ = v_a_3915_;
v___y_3857_ = v___x_3927_;
goto v___jp_3849_;
}
}
else
{
lean_object* v_a_3936_; lean_object* v_a_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3944_; 
lean_dec(v_a_3918_);
lean_dec(v_a_3915_);
lean_dec(v_type_x3f_3911_);
lean_dec_ref(v_bs_x27_3802_);
lean_dec(v_v_3800_);
v_a_3936_ = lean_ctor_get(v___x_3920_, 0);
v_a_3937_ = lean_ctor_get(v___x_3920_, 1);
v_isSharedCheck_3944_ = !lean_is_exclusive(v___x_3920_);
if (v_isSharedCheck_3944_ == 0)
{
v___x_3939_ = v___x_3920_;
v_isShared_3940_ = v_isSharedCheck_3944_;
goto v_resetjp_3938_;
}
else
{
lean_inc(v_a_3937_);
lean_inc(v_a_3936_);
lean_dec(v___x_3920_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3944_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v___x_3942_; 
if (v_isShared_3940_ == 0)
{
v___x_3942_ = v___x_3939_;
goto v_reusejp_3941_;
}
else
{
lean_object* v_reuseFailAlloc_3943_; 
v_reuseFailAlloc_3943_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3943_, 0, v_a_3936_);
lean_ctor_set(v_reuseFailAlloc_3943_, 1, v_a_3937_);
v___x_3942_ = v_reuseFailAlloc_3943_;
goto v_reusejp_3941_;
}
v_reusejp_3941_:
{
return v___x_3942_;
}
}
}
}
else
{
lean_object* v_a_3945_; lean_object* v_a_3946_; lean_object* v___x_3948_; uint8_t v_isShared_3949_; uint8_t v_isSharedCheck_3953_; 
lean_dec(v_a_3915_);
lean_dec(v_type_x3f_3911_);
lean_dec(v_colonTk_x3f_3910_);
lean_dec_ref(v_bs_x27_3802_);
lean_dec(v_v_3800_);
v_a_3945_ = lean_ctor_get(v___x_3917_, 0);
v_a_3946_ = lean_ctor_get(v___x_3917_, 1);
v_isSharedCheck_3953_ = !lean_is_exclusive(v___x_3917_);
if (v_isSharedCheck_3953_ == 0)
{
v___x_3948_ = v___x_3917_;
v_isShared_3949_ = v_isSharedCheck_3953_;
goto v_resetjp_3947_;
}
else
{
lean_inc(v_a_3946_);
lean_inc(v_a_3945_);
lean_dec(v___x_3917_);
v___x_3948_ = lean_box(0);
v_isShared_3949_ = v_isSharedCheck_3953_;
goto v_resetjp_3947_;
}
v_resetjp_3947_:
{
lean_object* v___x_3951_; 
if (v_isShared_3949_ == 0)
{
v___x_3951_ = v___x_3948_;
goto v_reusejp_3950_;
}
else
{
lean_object* v_reuseFailAlloc_3952_; 
v_reuseFailAlloc_3952_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3952_, 0, v_a_3945_);
lean_ctor_set(v_reuseFailAlloc_3952_, 1, v_a_3946_);
v___x_3951_ = v_reuseFailAlloc_3952_;
goto v_reusejp_3950_;
}
v_reusejp_3950_:
{
return v___x_3951_;
}
}
}
}
else
{
lean_object* v_a_3954_; lean_object* v_a_3955_; lean_object* v___x_3957_; uint8_t v_isShared_3958_; uint8_t v_isSharedCheck_3962_; 
lean_dec(v_type_x3f_3911_);
lean_dec(v_colonTk_x3f_3910_);
lean_dec(v___x_3908_);
lean_dec_ref(v_bs_x27_3802_);
lean_dec(v_v_3800_);
v_a_3954_ = lean_ctor_get(v___x_3914_, 0);
v_a_3955_ = lean_ctor_get(v___x_3914_, 1);
v_isSharedCheck_3962_ = !lean_is_exclusive(v___x_3914_);
if (v_isSharedCheck_3962_ == 0)
{
v___x_3957_ = v___x_3914_;
v_isShared_3958_ = v_isSharedCheck_3962_;
goto v_resetjp_3956_;
}
else
{
lean_inc(v_a_3955_);
lean_inc(v_a_3954_);
lean_dec(v___x_3914_);
v___x_3957_ = lean_box(0);
v_isShared_3958_ = v_isSharedCheck_3962_;
goto v_resetjp_3956_;
}
v_resetjp_3956_:
{
lean_object* v___x_3960_; 
if (v_isShared_3958_ == 0)
{
v___x_3960_ = v___x_3957_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3961_; 
v_reuseFailAlloc_3961_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3961_, 0, v_a_3954_);
lean_ctor_set(v_reuseFailAlloc_3961_, 1, v_a_3955_);
v___x_3960_ = v_reuseFailAlloc_3961_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
return v___x_3960_;
}
}
}
}
}
v___jp_3803_:
{
size_t v___x_3806_; size_t v___x_3807_; lean_object* v___x_3808_; 
v___x_3806_ = ((size_t)1ULL);
v___x_3807_ = lean_usize_add(v_i_3793_, v___x_3806_);
v___x_3808_ = lean_array_uset(v_bs_x27_3802_, v_i_3793_, v_a_3804_);
v_i_3793_ = v___x_3807_;
v_bs_3794_ = v___x_3808_;
v___y_3796_ = v_a_3805_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0___boxed(lean_object* v_sz_3973_, lean_object* v_i_3974_, lean_object* v_bs_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_){
_start:
{
size_t v_sz_boxed_3978_; size_t v_i_boxed_3979_; lean_object* v_res_3980_; 
v_sz_boxed_3978_ = lean_unbox_usize(v_sz_3973_);
lean_dec(v_sz_3973_);
v_i_boxed_3979_ = lean_unbox_usize(v_i_3974_);
lean_dec(v_i_3974_);
v_res_3980_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0(v_sz_boxed_3978_, v_i_boxed_3979_, v_bs_3975_, v___y_3976_, v___y_3977_);
lean_dec_ref(v___y_3976_);
return v_res_3980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryCatchFinally(lean_object* v_stx_3987_, lean_object* v_tryTk_3988_, lean_object* v_trySeq_3989_, lean_object* v_handlers_3990_, lean_object* v_finally_x3f_3991_, lean_object* v_a_3992_, lean_object* v_a_3993_){
_start:
{
lean_object* v___y_3995_; uint8_t v___y_3996_; lean_object* v___y_3997_; lean_object* v___y_3998_; lean_object* v___y_3999_; uint8_t v___y_4000_; lean_object* v_fst_4001_; lean_object* v_snd_4002_; lean_object* v___y_4003_; lean_object* v___x_4016_; lean_object* v___y_4018_; lean_object* v___y_4019_; uint8_t v___y_4020_; uint8_t v___y_4021_; lean_object* v___x_4065_; lean_object* v___x_4066_; uint8_t v___y_4068_; lean_object* v___y_4069_; 
v___x_4016_ = lean_unsigned_to_nat(1u);
v___x_4065_ = lean_array_get_size(v_handlers_3990_);
v___x_4066_ = lean_nat_add(v___x_4016_, v___x_4065_);
if (!lean_is_scalar(v_finally_x3f_3991_))
{
uint8_t v___x_4089_; 
v___x_4089_ = 1;
v___y_4068_ = v___x_4089_;
v___y_4069_ = v___x_4016_;
goto v___jp_4067_;
}
else
{
uint8_t v___x_4087_; lean_object* v___x_4088_; 
v___x_4087_ = 1;
v___x_4088_ = lean_unsigned_to_nat(0u);
v___y_4068_ = v___x_4087_;
v___y_4069_ = v___x_4088_;
goto v___jp_4067_;
}
v___jp_3994_:
{
if (v___y_3996_ == 0)
{
lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; 
v___x_4004_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk(v___y_3995_, v___y_3997_, v___y_3999_, v_fst_4001_, v_snd_4002_, v___y_3996_);
v___x_4005_ = l_Lean_Fmt_TaggedDoc_unflattenable(v___x_4004_);
v___x_4006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4006_, 0, v___x_4005_);
lean_ctor_set(v___x_4006_, 1, v___y_4003_);
return v___x_4006_;
}
else
{
lean_object* v___x_4007_; lean_object* v___x_4008_; uint8_t v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; 
lean_inc_ref(v_snd_4002_);
lean_inc_ref(v_fst_4001_);
lean_inc_ref(v___y_3999_);
lean_inc_ref(v___y_3997_);
lean_inc_ref(v___y_3995_);
v___x_4007_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk(v___y_3995_, v___y_3997_, v___y_3999_, v_fst_4001_, v_snd_4002_, v___y_4000_);
v___x_4008_ = l_Lean_Fmt_TaggedDoc_flattened(v___x_4007_);
v___x_4009_ = 0;
v___x_4010_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_mk(v___y_3995_, v___y_3997_, v___y_3999_, v_fst_4001_, v_snd_4002_, v___x_4009_);
v___x_4011_ = lean_mk_empty_array_with_capacity(v___y_3998_);
v___x_4012_ = lean_array_push(v___x_4011_, v___x_4008_);
v___x_4013_ = lean_array_push(v___x_4012_, v___x_4010_);
v___x_4014_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_4013_);
v___x_4015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4015_, 0, v___x_4014_);
lean_ctor_set(v___x_4015_, 1, v___y_4003_);
return v___x_4015_;
}
}
v___jp_4017_:
{
lean_object* v___x_4022_; 
v___x_4022_ = l_Lean_Fmt_fmt(v_tryTk_3988_, v_a_3992_, v___y_4018_);
if (lean_ptr_tag(v___x_4022_) == 0)
{
lean_object* v_a_4023_; lean_object* v_a_4024_; lean_object* v___x_4025_; 
v_a_4023_ = lean_ctor_get(v___x_4022_, 0);
lean_inc(v_a_4023_);
v_a_4024_ = lean_ctor_get(v___x_4022_, 1);
lean_inc(v_a_4024_);
lean_dec_ref_known(v___x_4022_, 2);
v___x_4025_ = l_Lean_Fmt_fmt(v_trySeq_3989_, v_a_3992_, v_a_4024_);
if (lean_ptr_tag(v___x_4025_) == 0)
{
lean_object* v_a_4026_; lean_object* v_a_4027_; size_t v_sz_4028_; size_t v___x_4029_; lean_object* v___x_4030_; 
v_a_4026_ = lean_ctor_get(v___x_4025_, 0);
lean_inc(v_a_4026_);
v_a_4027_ = lean_ctor_get(v___x_4025_, 1);
lean_inc(v_a_4027_);
lean_dec_ref_known(v___x_4025_, 2);
v_sz_4028_ = lean_array_size(v_handlers_3990_);
v___x_4029_ = ((size_t)0ULL);
v___x_4030_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTryCatchFinally_spec__0(v_sz_4028_, v___x_4029_, v_handlers_3990_, v_a_3992_, v_a_4027_);
if (lean_ptr_tag(v___x_4030_) == 0)
{
if (lean_obj_tag(v_finally_x3f_3991_) == 1)
{
lean_object* v_a_4031_; lean_object* v_a_4032_; lean_object* v___x_4034_; uint8_t v_isShared_4035_; uint8_t v_isSharedCheck_4052_; 
v_a_4031_ = lean_ctor_get(v___x_4030_, 0);
v_a_4032_ = lean_ctor_get(v___x_4030_, 1);
v_isSharedCheck_4052_ = !lean_is_exclusive(v___x_4030_);
if (v_isSharedCheck_4052_ == 0)
{
v___x_4034_ = v___x_4030_;
v_isShared_4035_ = v_isSharedCheck_4052_;
goto v_resetjp_4033_;
}
else
{
lean_inc(v_a_4032_);
lean_inc(v_a_4031_);
lean_dec(v___x_4030_);
v___x_4034_ = lean_box(0);
v_isShared_4035_ = v_isSharedCheck_4052_;
goto v_resetjp_4033_;
}
v_resetjp_4033_:
{
lean_object* v_val_4036_; lean_object* v___x_4037_; uint8_t v___x_4038_; 
v_val_4036_ = lean_ctor_get(v_finally_x3f_3991_, 0);
lean_inc_n(v_val_4036_, 2);
lean_dec_ref_known(v_finally_x3f_3991_, 1);
v___x_4037_ = ((lean_object*)(l_Lean_Fmt_fmtTryCatchFinally___closed__1));
v___x_4038_ = l_Lean_Syntax_isOfKind(v_val_4036_, v___x_4037_);
if (v___x_4038_ == 0)
{
lean_object* v___x_4039_; lean_object* v___x_4041_; 
lean_dec(v_val_4036_);
lean_dec(v_a_4031_);
lean_dec(v_a_4026_);
lean_dec(v_a_4023_);
v___x_4039_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_4035_ == 0)
{
lean_ctor_set_tag(v___x_4034_, 1);
lean_ctor_set(v___x_4034_, 0, v___x_4039_);
v___x_4041_ = v___x_4034_;
goto v_reusejp_4040_;
}
else
{
lean_object* v_reuseFailAlloc_4042_; 
v_reuseFailAlloc_4042_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4042_, 0, v___x_4039_);
lean_ctor_set(v_reuseFailAlloc_4042_, 1, v_a_4032_);
v___x_4041_ = v_reuseFailAlloc_4042_;
goto v_reusejp_4040_;
}
v_reusejp_4040_:
{
return v___x_4041_;
}
}
else
{
lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; 
lean_del_object(v___x_4034_);
v___x_4043_ = lean_unsigned_to_nat(0u);
v___x_4044_ = l_Lean_Syntax_getArg(v_val_4036_, v___x_4043_);
v___x_4045_ = l_Lean_Fmt_fmt(v___x_4044_, v_a_3992_, v_a_4032_);
if (lean_ptr_tag(v___x_4045_) == 0)
{
lean_object* v_a_4046_; lean_object* v_a_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; 
v_a_4046_ = lean_ctor_get(v___x_4045_, 0);
lean_inc(v_a_4046_);
v_a_4047_ = lean_ctor_get(v___x_4045_, 1);
lean_inc(v_a_4047_);
lean_dec_ref_known(v___x_4045_, 2);
v___x_4048_ = l_Lean_Syntax_getArg(v_val_4036_, v___x_4016_);
lean_dec(v_val_4036_);
v___x_4049_ = l_Lean_Fmt_fmt(v___x_4048_, v_a_3992_, v_a_4047_);
if (lean_ptr_tag(v___x_4049_) == 0)
{
lean_object* v_a_4050_; lean_object* v_a_4051_; 
v_a_4050_ = lean_ctor_get(v___x_4049_, 0);
lean_inc(v_a_4050_);
v_a_4051_ = lean_ctor_get(v___x_4049_, 1);
lean_inc(v_a_4051_);
lean_dec_ref_known(v___x_4049_, 2);
v___y_3995_ = v_a_4023_;
v___y_3996_ = v___y_4021_;
v___y_3997_ = v_a_4026_;
v___y_3998_ = v___y_4019_;
v___y_3999_ = v_a_4031_;
v___y_4000_ = v___y_4020_;
v_fst_4001_ = v_a_4046_;
v_snd_4002_ = v_a_4050_;
v___y_4003_ = v_a_4051_;
goto v___jp_3994_;
}
else
{
lean_dec(v_a_4046_);
lean_dec(v_a_4031_);
lean_dec(v_a_4026_);
lean_dec(v_a_4023_);
return v___x_4049_;
}
}
else
{
lean_dec(v_val_4036_);
lean_dec(v_a_4031_);
lean_dec(v_a_4026_);
lean_dec(v_a_4023_);
return v___x_4045_;
}
}
}
}
else
{
lean_object* v_a_4053_; lean_object* v_a_4054_; lean_object* v___x_4055_; 
lean_dec(v_finally_x3f_3991_);
v_a_4053_ = lean_ctor_get(v___x_4030_, 0);
lean_inc(v_a_4053_);
v_a_4054_ = lean_ctor_get(v___x_4030_, 1);
lean_inc(v_a_4054_);
lean_dec_ref_known(v___x_4030_, 2);
v___x_4055_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_3995_ = v_a_4023_;
v___y_3996_ = v___y_4021_;
v___y_3997_ = v_a_4026_;
v___y_3998_ = v___y_4019_;
v___y_3999_ = v_a_4053_;
v___y_4000_ = v___y_4020_;
v_fst_4001_ = v___x_4055_;
v_snd_4002_ = v___x_4055_;
v___y_4003_ = v_a_4054_;
goto v___jp_3994_;
}
}
else
{
lean_object* v_a_4056_; lean_object* v_a_4057_; lean_object* v___x_4059_; uint8_t v_isShared_4060_; uint8_t v_isSharedCheck_4064_; 
lean_dec(v_a_4026_);
lean_dec(v_a_4023_);
lean_dec(v_finally_x3f_3991_);
v_a_4056_ = lean_ctor_get(v___x_4030_, 0);
v_a_4057_ = lean_ctor_get(v___x_4030_, 1);
v_isSharedCheck_4064_ = !lean_is_exclusive(v___x_4030_);
if (v_isSharedCheck_4064_ == 0)
{
v___x_4059_ = v___x_4030_;
v_isShared_4060_ = v_isSharedCheck_4064_;
goto v_resetjp_4058_;
}
else
{
lean_inc(v_a_4057_);
lean_inc(v_a_4056_);
lean_dec(v___x_4030_);
v___x_4059_ = lean_box(0);
v_isShared_4060_ = v_isSharedCheck_4064_;
goto v_resetjp_4058_;
}
v_resetjp_4058_:
{
lean_object* v___x_4062_; 
if (v_isShared_4060_ == 0)
{
v___x_4062_ = v___x_4059_;
goto v_reusejp_4061_;
}
else
{
lean_object* v_reuseFailAlloc_4063_; 
v_reuseFailAlloc_4063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4063_, 0, v_a_4056_);
lean_ctor_set(v_reuseFailAlloc_4063_, 1, v_a_4057_);
v___x_4062_ = v_reuseFailAlloc_4063_;
goto v_reusejp_4061_;
}
v_reusejp_4061_:
{
return v___x_4062_;
}
}
}
}
else
{
lean_dec(v_a_4023_);
lean_dec(v_finally_x3f_3991_);
lean_dec_ref(v_handlers_3990_);
return v___x_4025_;
}
}
else
{
lean_dec(v_finally_x3f_3991_);
lean_dec_ref(v_handlers_3990_);
lean_dec(v_trySeq_3989_);
return v___x_4022_;
}
}
v___jp_4067_:
{
lean_object* v___x_4070_; 
v___x_4070_ = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTryCatchFinally_hasNewline(v_stx_3987_, v_a_3992_, v_a_3993_);
if (lean_ptr_tag(v___x_4070_) == 0)
{
lean_object* v_a_4071_; lean_object* v_a_4072_; lean_object* v_blockCount_4073_; lean_object* v___x_4074_; uint8_t v___x_4075_; 
v_a_4071_ = lean_ctor_get(v___x_4070_, 0);
lean_inc(v_a_4071_);
v_a_4072_ = lean_ctor_get(v___x_4070_, 1);
lean_inc(v_a_4072_);
lean_dec_ref_known(v___x_4070_, 2);
v_blockCount_4073_ = lean_nat_add(v___x_4066_, v___y_4069_);
lean_dec(v___x_4066_);
v___x_4074_ = lean_unsigned_to_nat(2u);
v___x_4075_ = lean_nat_dec_le(v_blockCount_4073_, v___x_4074_);
lean_dec(v_blockCount_4073_);
if (v___x_4075_ == 0)
{
lean_dec(v_a_4071_);
v___y_4018_ = v_a_4072_;
v___y_4019_ = v___x_4074_;
v___y_4020_ = v___y_4068_;
v___y_4021_ = v___x_4075_;
goto v___jp_4017_;
}
else
{
uint8_t v___x_4076_; 
v___x_4076_ = lean_unbox(v_a_4071_);
lean_dec(v_a_4071_);
if (v___x_4076_ == 0)
{
v___y_4018_ = v_a_4072_;
v___y_4019_ = v___x_4074_;
v___y_4020_ = v___y_4068_;
v___y_4021_ = v___x_4075_;
goto v___jp_4017_;
}
else
{
uint8_t v___x_4077_; 
v___x_4077_ = 0;
v___y_4018_ = v_a_4072_;
v___y_4019_ = v___x_4074_;
v___y_4020_ = v___y_4068_;
v___y_4021_ = v___x_4077_;
goto v___jp_4017_;
}
}
}
else
{
lean_object* v_a_4078_; lean_object* v_a_4079_; lean_object* v___x_4081_; uint8_t v_isShared_4082_; uint8_t v_isSharedCheck_4086_; 
lean_dec(v___x_4066_);
lean_dec(v_finally_x3f_3991_);
lean_dec_ref(v_handlers_3990_);
lean_dec(v_trySeq_3989_);
lean_dec(v_tryTk_3988_);
v_a_4078_ = lean_ctor_get(v___x_4070_, 0);
v_a_4079_ = lean_ctor_get(v___x_4070_, 1);
v_isSharedCheck_4086_ = !lean_is_exclusive(v___x_4070_);
if (v_isSharedCheck_4086_ == 0)
{
v___x_4081_ = v___x_4070_;
v_isShared_4082_ = v_isSharedCheck_4086_;
goto v_resetjp_4080_;
}
else
{
lean_inc(v_a_4079_);
lean_inc(v_a_4078_);
lean_dec(v___x_4070_);
v___x_4081_ = lean_box(0);
v_isShared_4082_ = v_isSharedCheck_4086_;
goto v_resetjp_4080_;
}
v_resetjp_4080_:
{
lean_object* v___x_4084_; 
if (v_isShared_4082_ == 0)
{
v___x_4084_ = v___x_4081_;
goto v_reusejp_4083_;
}
else
{
lean_object* v_reuseFailAlloc_4085_; 
v_reuseFailAlloc_4085_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4085_, 0, v_a_4078_);
lean_ctor_set(v_reuseFailAlloc_4085_, 1, v_a_4079_);
v___x_4084_ = v_reuseFailAlloc_4085_;
goto v_reusejp_4083_;
}
v_reusejp_4083_:
{
return v___x_4084_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTryCatchFinally___boxed(lean_object* v_stx_4090_, lean_object* v_tryTk_4091_, lean_object* v_trySeq_4092_, lean_object* v_handlers_4093_, lean_object* v_finally_x3f_4094_, lean_object* v_a_4095_, lean_object* v_a_4096_){
_start:
{
lean_object* v_res_4097_; 
v_res_4097_ = l_Lean_Fmt_fmtTryCatchFinally(v_stx_4090_, v_tryTk_4091_, v_trySeq_4092_, v_handlers_4093_, v_finally_x3f_4094_, v_a_4095_, v_a_4096_);
lean_dec_ref(v_a_4095_);
lean_dec(v_stx_4090_);
return v_res_4097_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoTry_spec__0(size_t v_sz_4098_, size_t v_i_4099_, lean_object* v_bs_4100_){
_start:
{
uint8_t v___x_4101_; 
v___x_4101_ = lean_usize_dec_lt(v_i_4099_, v_sz_4098_);
if (v___x_4101_ == 0)
{
lean_object* v___x_4102_; 
v___x_4102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4102_, 0, v_bs_4100_);
return v___x_4102_;
}
else
{
lean_object* v_v_4103_; lean_object* v___x_4104_; lean_object* v_bs_x27_4105_; size_t v___x_4106_; size_t v___x_4107_; lean_object* v___x_4108_; 
v_v_4103_ = lean_array_uget(v_bs_4100_, v_i_4099_);
v___x_4104_ = lean_unsigned_to_nat(0u);
v_bs_x27_4105_ = lean_array_uset(v_bs_4100_, v_i_4099_, v___x_4104_);
v___x_4106_ = ((size_t)1ULL);
v___x_4107_ = lean_usize_add(v_i_4099_, v___x_4106_);
v___x_4108_ = lean_array_uset(v_bs_x27_4105_, v_i_4099_, v_v_4103_);
v_i_4099_ = v___x_4107_;
v_bs_4100_ = v___x_4108_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoTry_spec__0___boxed(lean_object* v_sz_4110_, lean_object* v_i_4111_, lean_object* v_bs_4112_){
_start:
{
size_t v_sz_boxed_4113_; size_t v_i_boxed_4114_; lean_object* v_res_4115_; 
v_sz_boxed_4113_ = lean_unbox_usize(v_sz_4110_);
lean_dec(v_sz_4110_);
v_i_boxed_4114_ = lean_unbox_usize(v_i_4111_);
lean_dec(v_i_4111_);
v_res_4115_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoTry_spec__0(v_sz_boxed_4113_, v_i_boxed_4114_, v_bs_4112_);
return v_res_4115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoTry(lean_object* v_x_4122_, lean_object* v_a_4123_, lean_object* v_a_4124_){
_start:
{
lean_object* v___x_4125_; uint8_t v___x_4126_; 
v___x_4125_ = ((lean_object*)(l_Lean_Fmt_fmtDoTry___closed__1));
lean_inc(v_x_4122_);
v___x_4126_ = l_Lean_Syntax_isOfKind(v_x_4122_, v___x_4125_);
if (v___x_4126_ == 0)
{
lean_object* v___x_4127_; lean_object* v___x_4128_; 
lean_dec(v_x_4122_);
v___x_4127_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4128_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4128_, 0, v___x_4127_);
lean_ctor_set(v___x_4128_, 1, v_a_4124_);
return v___x_4128_;
}
else
{
lean_object* v___x_4129_; lean_object* v___x_4130_; lean_object* v___x_4131_; size_t v_sz_4132_; size_t v___x_4133_; lean_object* v___x_4134_; 
v___x_4129_ = lean_unsigned_to_nat(2u);
v___x_4130_ = l_Lean_Syntax_getArg(v_x_4122_, v___x_4129_);
v___x_4131_ = l_Lean_Syntax_getArgs(v___x_4130_);
lean_dec(v___x_4130_);
v_sz_4132_ = lean_array_size(v___x_4131_);
v___x_4133_ = ((size_t)0ULL);
v___x_4134_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoTry_spec__0(v_sz_4132_, v___x_4133_, v___x_4131_);
if (!lean_is_scalar(v___x_4134_))
{
lean_object* v_val_4137_; lean_object* v___x_4139_; uint8_t v_isShared_4140_; uint8_t v_isSharedCheck_4162_; 
v_val_4137_ = lean_ctor_get(v___x_4134_, 0);
v_isSharedCheck_4162_ = !lean_is_exclusive(v___x_4134_);
if (v_isSharedCheck_4162_ == 0)
{
v___x_4139_ = v___x_4134_;
v_isShared_4140_ = v_isSharedCheck_4162_;
goto v_resetjp_4138_;
}
else
{
lean_inc(v_val_4137_);
lean_dec(v___x_4134_);
v___x_4139_ = lean_box(0);
v_isShared_4140_ = v_isSharedCheck_4162_;
goto v_resetjp_4138_;
}
v_resetjp_4138_:
{
lean_object* v___x_4141_; lean_object* v_tryTk_4142_; lean_object* v___x_4143_; lean_object* v_seq_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; uint8_t v___x_4147_; 
v___x_4141_ = lean_unsigned_to_nat(0u);
v_tryTk_4142_ = l_Lean_Syntax_getArg(v_x_4122_, v___x_4141_);
v___x_4143_ = lean_unsigned_to_nat(1u);
v_seq_4144_ = l_Lean_Syntax_getArg(v_x_4122_, v___x_4143_);
v___x_4145_ = lean_unsigned_to_nat(3u);
v___x_4146_ = l_Lean_Syntax_getArg(v_x_4122_, v___x_4145_);
v___x_4147_ = l_Lean_Syntax_isNone(v___x_4146_);
if (v___x_4147_ == 0)
{
uint8_t v___x_4148_; 
lean_inc(v___x_4146_);
v___x_4148_ = l_Lean_Syntax_matchesNull(v___x_4146_, v___x_4143_);
if (v___x_4148_ == 0)
{
lean_object* v___x_4149_; lean_object* v___x_4150_; 
lean_dec(v___x_4146_);
lean_dec(v_seq_4144_);
lean_dec(v_tryTk_4142_);
lean_del_object(v___x_4139_);
lean_dec(v_val_4137_);
lean_dec(v_x_4122_);
v___x_4149_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4150_, 0, v___x_4149_);
lean_ctor_set(v___x_4150_, 1, v_a_4124_);
return v___x_4150_;
}
else
{
lean_object* v_finally_x3f_4151_; lean_object* v___x_4152_; uint8_t v___x_4153_; 
v_finally_x3f_4151_ = l_Lean_Syntax_getArg(v___x_4146_, v___x_4141_);
lean_dec(v___x_4146_);
v___x_4152_ = ((lean_object*)(l_Lean_Fmt_fmtTryCatchFinally___closed__1));
lean_inc(v_finally_x3f_4151_);
v___x_4153_ = l_Lean_Syntax_isOfKind(v_finally_x3f_4151_, v___x_4152_);
if (v___x_4153_ == 0)
{
lean_object* v___x_4154_; lean_object* v___x_4155_; 
lean_dec(v_finally_x3f_4151_);
lean_dec(v_seq_4144_);
lean_dec(v_tryTk_4142_);
lean_del_object(v___x_4139_);
lean_dec(v_val_4137_);
lean_dec(v_x_4122_);
v___x_4154_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4155_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4155_, 0, v___x_4154_);
lean_ctor_set(v___x_4155_, 1, v_a_4124_);
return v___x_4155_;
}
else
{
lean_object* v___x_4157_; 
if (v_isShared_4140_ == 0)
{
lean_ctor_set(v___x_4139_, 0, v_finally_x3f_4151_);
v___x_4157_ = v___x_4139_;
goto v_reusejp_4156_;
}
else
{
lean_object* v_reuseFailAlloc_4159_; 
v_reuseFailAlloc_4159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4159_, 0, v_finally_x3f_4151_);
v___x_4157_ = v_reuseFailAlloc_4159_;
goto v_reusejp_4156_;
}
v_reusejp_4156_:
{
lean_object* v___x_4158_; 
v___x_4158_ = l_Lean_Fmt_fmtTryCatchFinally(v_x_4122_, v_tryTk_4142_, v_seq_4144_, v_val_4137_, v___x_4157_, v_a_4123_, v_a_4124_);
lean_dec(v_x_4122_);
return v___x_4158_;
}
}
}
}
else
{
lean_object* v___x_4160_; lean_object* v___x_4161_; 
lean_dec(v___x_4146_);
lean_del_object(v___x_4139_);
v___x_4160_ = lean_box(0);
v___x_4161_ = l_Lean_Fmt_fmtTryCatchFinally(v_x_4122_, v_tryTk_4142_, v_seq_4144_, v_val_4137_, v___x_4160_, v_a_4123_, v_a_4124_);
lean_dec(v_x_4122_);
return v___x_4161_;
}
}
}
else
{
lean_object* v___x_4135_; lean_object* v___x_4136_; 
lean_dec(v_x_4122_);
v___x_4135_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4136_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4136_, 0, v___x_4135_);
lean_ctor_set(v___x_4136_, 1, v_a_4124_);
return v___x_4136_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoTry___boxed(lean_object* v_x_4163_, lean_object* v_a_4164_, lean_object* v_a_4165_){
_start:
{
lean_object* v_res_4166_; 
v_res_4166_ = l_Lean_Fmt_fmtDoTry(v_x_4163_, v_a_4164_, v_a_4165_);
lean_dec_ref(v_a_4164_);
return v_res_4166_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1(){
_start:
{
lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; 
v___x_4173_ = l_Lean_Fmt_fmtAttribute;
v___x_4174_ = ((lean_object*)(l_Lean_Fmt_fmtDoTry___closed__1));
v___x_4175_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___closed__1));
v___x_4176_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoTry___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4173_, v___x_4174_, v___x_4175_, v___x_4176_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___boxed(lean_object* v_a_4179_){
_start:
{
lean_object* v_res_4180_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1();
v_res_4180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4180_, 0, _res.v0);
}
return v_res_4180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermTry(lean_object* v_x_4187_, lean_object* v_a_4188_, lean_object* v_a_4189_){
_start:
{
lean_object* v___x_4190_; uint8_t v___x_4191_; 
v___x_4190_ = ((lean_object*)(l_Lean_Fmt_fmtTermTry___closed__1));
lean_inc(v_x_4187_);
v___x_4191_ = l_Lean_Syntax_isOfKind(v_x_4187_, v___x_4190_);
if (v___x_4191_ == 0)
{
lean_object* v___x_4192_; lean_object* v___x_4193_; 
lean_dec(v_x_4187_);
v___x_4192_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4193_, 0, v___x_4192_);
lean_ctor_set(v___x_4193_, 1, v_a_4189_);
return v___x_4193_;
}
else
{
lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; size_t v_sz_4197_; size_t v___x_4198_; lean_object* v___x_4199_; 
v___x_4194_ = lean_unsigned_to_nat(2u);
v___x_4195_ = l_Lean_Syntax_getArg(v_x_4187_, v___x_4194_);
v___x_4196_ = l_Lean_Syntax_getArgs(v___x_4195_);
lean_dec(v___x_4195_);
v_sz_4197_ = lean_array_size(v___x_4196_);
v___x_4198_ = ((size_t)0ULL);
v___x_4199_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtDoTry_spec__0(v_sz_4197_, v___x_4198_, v___x_4196_);
if (!lean_is_scalar(v___x_4199_))
{
lean_object* v_val_4202_; lean_object* v___x_4204_; uint8_t v_isShared_4205_; uint8_t v_isSharedCheck_4227_; 
v_val_4202_ = lean_ctor_get(v___x_4199_, 0);
v_isSharedCheck_4227_ = !lean_is_exclusive(v___x_4199_);
if (v_isSharedCheck_4227_ == 0)
{
v___x_4204_ = v___x_4199_;
v_isShared_4205_ = v_isSharedCheck_4227_;
goto v_resetjp_4203_;
}
else
{
lean_inc(v_val_4202_);
lean_dec(v___x_4199_);
v___x_4204_ = lean_box(0);
v_isShared_4205_ = v_isSharedCheck_4227_;
goto v_resetjp_4203_;
}
v_resetjp_4203_:
{
lean_object* v___x_4206_; lean_object* v_tryTk_4207_; lean_object* v___x_4208_; lean_object* v_seq_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; uint8_t v___x_4212_; 
v___x_4206_ = lean_unsigned_to_nat(0u);
v_tryTk_4207_ = l_Lean_Syntax_getArg(v_x_4187_, v___x_4206_);
v___x_4208_ = lean_unsigned_to_nat(1u);
v_seq_4209_ = l_Lean_Syntax_getArg(v_x_4187_, v___x_4208_);
v___x_4210_ = lean_unsigned_to_nat(3u);
v___x_4211_ = l_Lean_Syntax_getArg(v_x_4187_, v___x_4210_);
v___x_4212_ = l_Lean_Syntax_isNone(v___x_4211_);
if (v___x_4212_ == 0)
{
uint8_t v___x_4213_; 
lean_inc(v___x_4211_);
v___x_4213_ = l_Lean_Syntax_matchesNull(v___x_4211_, v___x_4208_);
if (v___x_4213_ == 0)
{
lean_object* v___x_4214_; lean_object* v___x_4215_; 
lean_dec(v___x_4211_);
lean_dec(v_seq_4209_);
lean_dec(v_tryTk_4207_);
lean_del_object(v___x_4204_);
lean_dec(v_val_4202_);
lean_dec(v_x_4187_);
v___x_4214_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4215_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4215_, 0, v___x_4214_);
lean_ctor_set(v___x_4215_, 1, v_a_4189_);
return v___x_4215_;
}
else
{
lean_object* v_finally_x3f_4216_; lean_object* v___x_4217_; uint8_t v___x_4218_; 
v_finally_x3f_4216_ = l_Lean_Syntax_getArg(v___x_4211_, v___x_4206_);
lean_dec(v___x_4211_);
v___x_4217_ = ((lean_object*)(l_Lean_Fmt_fmtTryCatchFinally___closed__1));
lean_inc(v_finally_x3f_4216_);
v___x_4218_ = l_Lean_Syntax_isOfKind(v_finally_x3f_4216_, v___x_4217_);
if (v___x_4218_ == 0)
{
lean_object* v___x_4219_; lean_object* v___x_4220_; 
lean_dec(v_finally_x3f_4216_);
lean_dec(v_seq_4209_);
lean_dec(v_tryTk_4207_);
lean_del_object(v___x_4204_);
lean_dec(v_val_4202_);
lean_dec(v_x_4187_);
v___x_4219_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4220_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4220_, 0, v___x_4219_);
lean_ctor_set(v___x_4220_, 1, v_a_4189_);
return v___x_4220_;
}
else
{
lean_object* v___x_4222_; 
if (v_isShared_4205_ == 0)
{
lean_ctor_set(v___x_4204_, 0, v_finally_x3f_4216_);
v___x_4222_ = v___x_4204_;
goto v_reusejp_4221_;
}
else
{
lean_object* v_reuseFailAlloc_4224_; 
v_reuseFailAlloc_4224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4224_, 0, v_finally_x3f_4216_);
v___x_4222_ = v_reuseFailAlloc_4224_;
goto v_reusejp_4221_;
}
v_reusejp_4221_:
{
lean_object* v___x_4223_; 
v___x_4223_ = l_Lean_Fmt_fmtTryCatchFinally(v_x_4187_, v_tryTk_4207_, v_seq_4209_, v_val_4202_, v___x_4222_, v_a_4188_, v_a_4189_);
lean_dec(v_x_4187_);
return v___x_4223_;
}
}
}
}
else
{
lean_object* v___x_4225_; lean_object* v___x_4226_; 
lean_dec(v___x_4211_);
lean_del_object(v___x_4204_);
v___x_4225_ = lean_box(0);
v___x_4226_ = l_Lean_Fmt_fmtTryCatchFinally(v_x_4187_, v_tryTk_4207_, v_seq_4209_, v_val_4202_, v___x_4225_, v_a_4188_, v_a_4189_);
lean_dec(v_x_4187_);
return v___x_4226_;
}
}
}
else
{
lean_object* v___x_4200_; lean_object* v___x_4201_; 
lean_dec(v_x_4187_);
v___x_4200_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4201_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4201_, 0, v___x_4200_);
lean_ctor_set(v___x_4201_, 1, v_a_4189_);
return v___x_4201_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermTry___boxed(lean_object* v_x_4228_, lean_object* v_a_4229_, lean_object* v_a_4230_){
_start:
{
lean_object* v_res_4231_; 
v_res_4231_ = l_Lean_Fmt_fmtTermTry(v_x_4228_, v_a_4229_, v_a_4230_);
lean_dec_ref(v_a_4229_);
return v_res_4231_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1(){
_start:
{
lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; 
v___x_4238_ = l_Lean_Fmt_fmtAttribute;
v___x_4239_ = ((lean_object*)(l_Lean_Fmt_fmtTermTry___closed__1));
v___x_4240_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___closed__1));
v___x_4241_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermTry___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4238_, v___x_4239_, v___x_4240_, v___x_4241_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___boxed(lean_object* v_a_4244_){
_start:
{
lean_object* v_res_4245_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1();
v_res_4245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4245_, 0, _res.v0);
}
return v_res_4245_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoForward(lean_object* v_x_4252_, lean_object* v_a_4253_, lean_object* v_a_4254_){
_start:
{
lean_object* v___x_4255_; uint8_t v___x_4256_; 
v___x_4255_ = ((lean_object*)(l_Lean_Fmt_fmtDoForward___closed__1));
lean_inc(v_x_4252_);
v___x_4256_ = l_Lean_Syntax_isOfKind(v_x_4252_, v___x_4255_);
if (v___x_4256_ == 0)
{
lean_object* v___x_4257_; lean_object* v___x_4258_; 
lean_dec(v_x_4252_);
v___x_4257_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4258_, 0, v___x_4257_);
lean_ctor_set(v___x_4258_, 1, v_a_4254_);
return v___x_4258_;
}
else
{
lean_object* v___x_4259_; lean_object* v_doTk_4260_; lean_object* v___x_4261_; 
v___x_4259_ = lean_unsigned_to_nat(0u);
v_doTk_4260_ = l_Lean_Syntax_getArg(v_x_4252_, v___x_4259_);
v___x_4261_ = l_Lean_Fmt_fmt(v_doTk_4260_, v_a_4253_, v_a_4254_);
if (lean_ptr_tag(v___x_4261_) == 0)
{
lean_object* v_a_4262_; lean_object* v_a_4263_; lean_object* v___x_4264_; lean_object* v_leftArrowTk_4265_; lean_object* v___x_4266_; 
v_a_4262_ = lean_ctor_get(v___x_4261_, 0);
lean_inc(v_a_4262_);
v_a_4263_ = lean_ctor_get(v___x_4261_, 1);
lean_inc(v_a_4263_);
lean_dec_ref_known(v___x_4261_, 2);
v___x_4264_ = lean_unsigned_to_nat(1u);
v_leftArrowTk_4265_ = l_Lean_Syntax_getArg(v_x_4252_, v___x_4264_);
v___x_4266_ = l_Lean_Fmt_fmt(v_leftArrowTk_4265_, v_a_4253_, v_a_4263_);
if (lean_ptr_tag(v___x_4266_) == 0)
{
lean_object* v_a_4267_; lean_object* v_a_4268_; lean_object* v___x_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; 
v_a_4267_ = lean_ctor_get(v___x_4266_, 0);
lean_inc(v_a_4267_);
v_a_4268_ = lean_ctor_get(v___x_4266_, 1);
lean_inc(v_a_4268_);
lean_dec_ref_known(v___x_4266_, 2);
v___x_4269_ = lean_unsigned_to_nat(2u);
v___x_4270_ = l_Lean_Syntax_getArg(v_x_4252_, v___x_4269_);
lean_dec(v_x_4252_);
v___x_4271_ = l_Lean_Fmt_fmt(v___x_4270_, v_a_4253_, v_a_4268_);
if (lean_ptr_tag(v___x_4271_) == 0)
{
lean_object* v_a_4272_; lean_object* v_a_4273_; lean_object* v___x_4275_; uint8_t v_isShared_4276_; uint8_t v_isSharedCheck_4286_; 
v_a_4272_ = lean_ctor_get(v___x_4271_, 0);
v_a_4273_ = lean_ctor_get(v___x_4271_, 1);
v_isSharedCheck_4286_ = !lean_is_exclusive(v___x_4271_);
if (v_isSharedCheck_4286_ == 0)
{
v___x_4275_ = v___x_4271_;
v_isShared_4276_ = v_isSharedCheck_4286_;
goto v_resetjp_4274_;
}
else
{
lean_inc(v_a_4273_);
lean_inc(v_a_4272_);
lean_dec(v___x_4271_);
v___x_4275_ = lean_box(0);
v_isShared_4276_ = v_isSharedCheck_4286_;
goto v_resetjp_4274_;
}
v_resetjp_4274_:
{
lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; uint8_t v___x_4281_; lean_object* v___x_4282_; lean_object* v___x_4284_; 
v___x_4277_ = lean_mk_empty_array_with_capacity(v___x_4269_);
v___x_4278_ = lean_array_push(v___x_4277_, v_a_4262_);
v___x_4279_ = lean_array_push(v___x_4278_, v_a_4267_);
v___x_4280_ = l_Lean_Fmt_Layouts_atomic(v___x_4279_);
lean_dec_ref(v___x_4279_);
v___x_4281_ = 0;
v___x_4282_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v___x_4280_, v_a_4272_, v___x_4281_);
if (v_isShared_4276_ == 0)
{
lean_ctor_set(v___x_4275_, 0, v___x_4282_);
v___x_4284_ = v___x_4275_;
goto v_reusejp_4283_;
}
else
{
lean_object* v_reuseFailAlloc_4285_; 
v_reuseFailAlloc_4285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4285_, 0, v___x_4282_);
lean_ctor_set(v_reuseFailAlloc_4285_, 1, v_a_4273_);
v___x_4284_ = v_reuseFailAlloc_4285_;
goto v_reusejp_4283_;
}
v_reusejp_4283_:
{
return v___x_4284_;
}
}
}
else
{
lean_dec(v_a_4267_);
lean_dec(v_a_4262_);
return v___x_4271_;
}
}
else
{
lean_dec(v_a_4262_);
lean_dec(v_x_4252_);
return v___x_4266_;
}
}
else
{
lean_dec(v_x_4252_);
return v___x_4261_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoForward___boxed(lean_object* v_x_4287_, lean_object* v_a_4288_, lean_object* v_a_4289_){
_start:
{
lean_object* v_res_4290_; 
v_res_4290_ = l_Lean_Fmt_fmtDoForward(v_x_4287_, v_a_4288_, v_a_4289_);
lean_dec_ref(v_a_4288_);
return v_res_4290_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1(){
_start:
{
lean_object* v___x_4297_; lean_object* v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; 
v___x_4297_ = l_Lean_Fmt_fmtAttribute;
v___x_4298_ = ((lean_object*)(l_Lean_Fmt_fmtDoForward___closed__1));
v___x_4299_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___closed__1));
v___x_4300_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoForward___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4297_, v___x_4298_, v___x_4299_, v___x_4300_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___boxed(lean_object* v_a_4303_){
_start:
{
lean_object* v_res_4304_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1();
v_res_4304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4304_, 0, _res.v0);
}
return v_res_4304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoWhile(lean_object* v_x_4311_, lean_object* v_a_4312_, lean_object* v_a_4313_){
_start:
{
lean_object* v___x_4314_; uint8_t v___x_4315_; 
v___x_4314_ = ((lean_object*)(l_Lean_Fmt_fmtDoWhile___closed__1));
lean_inc(v_x_4311_);
v___x_4315_ = l_Lean_Syntax_isOfKind(v_x_4311_, v___x_4314_);
if (v___x_4315_ == 0)
{
lean_object* v___x_4316_; lean_object* v___x_4317_; 
lean_dec(v_x_4311_);
v___x_4316_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4317_, 0, v___x_4316_);
lean_ctor_set(v___x_4317_, 1, v_a_4313_);
return v___x_4317_;
}
else
{
lean_object* v___x_4318_; lean_object* v___x_4319_; lean_object* v___x_4320_; uint8_t v___x_4321_; 
v___x_4318_ = lean_unsigned_to_nat(0u);
v___x_4319_ = lean_unsigned_to_nat(2u);
v___x_4320_ = l_Lean_Syntax_getArg(v_x_4311_, v___x_4319_);
v___x_4321_ = l_Lean_Syntax_matchesNull(v___x_4320_, v___x_4318_);
if (v___x_4321_ == 0)
{
lean_object* v___x_4322_; lean_object* v___x_4323_; 
lean_dec(v_x_4311_);
v___x_4322_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4323_, 0, v___x_4322_);
lean_ctor_set(v___x_4323_, 1, v_a_4313_);
return v___x_4323_;
}
else
{
lean_object* v___x_4324_; lean_object* v___x_4325_; uint8_t v___x_4326_; 
v___x_4324_ = lean_unsigned_to_nat(3u);
v___x_4325_ = l_Lean_Syntax_getArg(v_x_4311_, v___x_4324_);
v___x_4326_ = l_Lean_Syntax_matchesNull(v___x_4325_, v___x_4318_);
if (v___x_4326_ == 0)
{
lean_object* v___x_4327_; lean_object* v___x_4328_; 
lean_dec(v_x_4311_);
v___x_4327_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4328_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4328_, 0, v___x_4327_);
lean_ctor_set(v___x_4328_, 1, v_a_4313_);
return v___x_4328_;
}
else
{
lean_object* v_whileTk_4329_; lean_object* v___x_4330_; 
v_whileTk_4329_ = l_Lean_Syntax_getArg(v_x_4311_, v___x_4318_);
v___x_4330_ = l_Lean_Fmt_fmt(v_whileTk_4329_, v_a_4312_, v_a_4313_);
if (lean_ptr_tag(v___x_4330_) == 0)
{
lean_object* v_a_4331_; lean_object* v_a_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; 
v_a_4331_ = lean_ctor_get(v___x_4330_, 0);
lean_inc(v_a_4331_);
v_a_4332_ = lean_ctor_get(v___x_4330_, 1);
lean_inc(v_a_4332_);
lean_dec_ref_known(v___x_4330_, 2);
v___x_4333_ = lean_unsigned_to_nat(1u);
v___x_4334_ = l_Lean_Syntax_getArg(v_x_4311_, v___x_4333_);
v___x_4335_ = l_Lean_Fmt_fmt(v___x_4334_, v_a_4312_, v_a_4332_);
if (lean_ptr_tag(v___x_4335_) == 0)
{
lean_object* v_a_4336_; lean_object* v_a_4337_; lean_object* v___x_4338_; lean_object* v_doTk_4339_; uint8_t v___x_4340_; lean_object* v___x_4341_; lean_object* v___x_4342_; 
v_a_4336_ = lean_ctor_get(v___x_4335_, 0);
lean_inc(v_a_4336_);
v_a_4337_ = lean_ctor_get(v___x_4335_, 1);
lean_inc(v_a_4337_);
lean_dec_ref_known(v___x_4335_, 2);
v___x_4338_ = lean_unsigned_to_nat(4u);
v_doTk_4339_ = l_Lean_Syntax_getArg(v_x_4311_, v___x_4338_);
v___x_4340_ = 0;
v___x_4341_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4341_, 0, v___x_4326_);
lean_ctor_set_uint8(v___x_4341_, 1, v___x_4340_);
lean_ctor_set_uint8(v___x_4341_, 2, v___x_4340_);
lean_ctor_set_uint8(v___x_4341_, 3, v___x_4340_);
v___x_4342_ = l_Lean_Fmt_fmt(v_doTk_4339_, v_a_4312_, v_a_4337_);
if (lean_ptr_tag(v___x_4342_) == 0)
{
lean_object* v_a_4343_; lean_object* v_a_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; 
v_a_4343_ = lean_ctor_get(v___x_4342_, 0);
lean_inc(v_a_4343_);
v_a_4344_ = lean_ctor_get(v___x_4342_, 1);
lean_inc(v_a_4344_);
lean_dec_ref_known(v___x_4342_, 2);
v___x_4345_ = lean_unsigned_to_nat(5u);
v___x_4346_ = l_Lean_Syntax_getArg(v_x_4311_, v___x_4345_);
lean_dec(v_x_4311_);
v___x_4347_ = l_Lean_Fmt_fmt(v___x_4346_, v_a_4312_, v_a_4344_);
if (lean_ptr_tag(v___x_4347_) == 0)
{
lean_object* v_a_4348_; lean_object* v_a_4349_; lean_object* v___x_4351_; uint8_t v_isShared_4352_; uint8_t v_isSharedCheck_4362_; 
v_a_4348_ = lean_ctor_get(v___x_4347_, 0);
v_a_4349_ = lean_ctor_get(v___x_4347_, 1);
v_isSharedCheck_4362_ = !lean_is_exclusive(v___x_4347_);
if (v_isSharedCheck_4362_ == 0)
{
v___x_4351_ = v___x_4347_;
v_isShared_4352_ = v_isSharedCheck_4362_;
goto v_resetjp_4350_;
}
else
{
lean_inc(v_a_4349_);
lean_inc(v_a_4348_);
lean_dec(v___x_4347_);
v___x_4351_ = lean_box(0);
v_isShared_4352_ = v_isSharedCheck_4362_;
goto v_resetjp_4350_;
}
v_resetjp_4350_:
{
lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4360_; 
v___x_4353_ = lean_mk_empty_array_with_capacity(v___x_4319_);
v___x_4354_ = lean_array_push(v___x_4353_, v_a_4331_);
v___x_4355_ = lean_array_push(v___x_4354_, v_a_4336_);
v___x_4356_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4355_, v___x_4341_);
v___x_4357_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_4357_, 0, v___x_4340_);
lean_ctor_set_uint8(v___x_4357_, 1, v___x_4326_);
v___x_4358_ = l_Lean_Fmt_Layouts_keywordSeparated(v___x_4356_, v_a_4343_, v_a_4348_, v___x_4357_);
if (v_isShared_4352_ == 0)
{
lean_ctor_set(v___x_4351_, 0, v___x_4358_);
v___x_4360_ = v___x_4351_;
goto v_reusejp_4359_;
}
else
{
lean_object* v_reuseFailAlloc_4361_; 
v_reuseFailAlloc_4361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4361_, 0, v___x_4358_);
lean_ctor_set(v_reuseFailAlloc_4361_, 1, v_a_4349_);
v___x_4360_ = v_reuseFailAlloc_4361_;
goto v_reusejp_4359_;
}
v_reusejp_4359_:
{
return v___x_4360_;
}
}
}
else
{
lean_dec(v_a_4343_);
lean_dec_ref_known(v___x_4341_, 0);
lean_dec(v_a_4336_);
lean_dec(v_a_4331_);
return v___x_4347_;
}
}
else
{
lean_dec_ref_known(v___x_4341_, 0);
lean_dec(v_a_4336_);
lean_dec(v_a_4331_);
lean_dec(v_x_4311_);
return v___x_4342_;
}
}
else
{
lean_dec(v_a_4331_);
lean_dec(v_x_4311_);
return v___x_4335_;
}
}
else
{
lean_dec(v_x_4311_);
return v___x_4330_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoWhile___boxed(lean_object* v_x_4363_, lean_object* v_a_4364_, lean_object* v_a_4365_){
_start:
{
lean_object* v_res_4366_; 
v_res_4366_ = l_Lean_Fmt_fmtDoWhile(v_x_4363_, v_a_4364_, v_a_4365_);
lean_dec_ref(v_a_4364_);
return v_res_4366_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1(){
_start:
{
lean_object* v___x_4373_; lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; 
v___x_4373_ = l_Lean_Fmt_fmtAttribute;
v___x_4374_ = ((lean_object*)(l_Lean_Fmt_fmtDoWhile___closed__1));
v___x_4375_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___closed__1));
v___x_4376_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoWhile___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4373_, v___x_4374_, v___x_4375_, v___x_4376_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___boxed(lean_object* v_a_4379_){
_start:
{
lean_object* v_res_4380_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1();
v_res_4380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4380_, 0, _res.v0);
}
return v_res_4380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoRepeatUntil(lean_object* v_x_4387_, lean_object* v_a_4388_, lean_object* v_a_4389_){
_start:
{
lean_object* v___x_4390_; uint8_t v___x_4391_; 
v___x_4390_ = ((lean_object*)(l_Lean_Fmt_fmtDoRepeatUntil___closed__1));
lean_inc(v_x_4387_);
v___x_4391_ = l_Lean_Syntax_isOfKind(v_x_4387_, v___x_4390_);
if (v___x_4391_ == 0)
{
lean_object* v___x_4392_; lean_object* v___x_4393_; 
lean_dec(v_x_4387_);
v___x_4392_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4393_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4393_, 0, v___x_4392_);
lean_ctor_set(v___x_4393_, 1, v_a_4389_);
return v___x_4393_;
}
else
{
lean_object* v___x_4394_; lean_object* v___x_4395_; lean_object* v___x_4396_; uint8_t v___x_4397_; 
v___x_4394_ = lean_unsigned_to_nat(0u);
v___x_4395_ = lean_unsigned_to_nat(1u);
v___x_4396_ = l_Lean_Syntax_getArg(v_x_4387_, v___x_4395_);
v___x_4397_ = l_Lean_Syntax_matchesNull(v___x_4396_, v___x_4394_);
if (v___x_4397_ == 0)
{
lean_object* v___x_4398_; lean_object* v___x_4399_; 
lean_dec(v_x_4387_);
v___x_4398_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4399_, 0, v___x_4398_);
lean_ctor_set(v___x_4399_, 1, v_a_4389_);
return v___x_4399_;
}
else
{
lean_object* v___x_4400_; lean_object* v___x_4401_; uint8_t v___x_4402_; 
v___x_4400_ = lean_unsigned_to_nat(2u);
v___x_4401_ = l_Lean_Syntax_getArg(v_x_4387_, v___x_4400_);
v___x_4402_ = l_Lean_Syntax_matchesNull(v___x_4401_, v___x_4394_);
if (v___x_4402_ == 0)
{
lean_object* v___x_4403_; lean_object* v___x_4404_; 
lean_dec(v_x_4387_);
v___x_4403_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4404_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4404_, 0, v___x_4403_);
lean_ctor_set(v___x_4404_, 1, v_a_4389_);
return v___x_4404_;
}
else
{
lean_object* v_repeatTk_4405_; lean_object* v___x_4406_; 
v_repeatTk_4405_ = l_Lean_Syntax_getArg(v_x_4387_, v___x_4394_);
v___x_4406_ = l_Lean_Fmt_fmt(v_repeatTk_4405_, v_a_4388_, v_a_4389_);
if (lean_ptr_tag(v___x_4406_) == 0)
{
lean_object* v_a_4407_; lean_object* v_a_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; 
v_a_4407_ = lean_ctor_get(v___x_4406_, 0);
lean_inc(v_a_4407_);
v_a_4408_ = lean_ctor_get(v___x_4406_, 1);
lean_inc(v_a_4408_);
lean_dec_ref_known(v___x_4406_, 2);
v___x_4409_ = lean_unsigned_to_nat(3u);
v___x_4410_ = l_Lean_Syntax_getArg(v_x_4387_, v___x_4409_);
v___x_4411_ = l_Lean_Fmt_fmt(v___x_4410_, v_a_4388_, v_a_4408_);
if (lean_ptr_tag(v___x_4411_) == 0)
{
lean_object* v_a_4412_; lean_object* v_a_4413_; lean_object* v___x_4414_; lean_object* v_untilTk_4415_; lean_object* v___x_4416_; 
v_a_4412_ = lean_ctor_get(v___x_4411_, 0);
lean_inc(v_a_4412_);
v_a_4413_ = lean_ctor_get(v___x_4411_, 1);
lean_inc(v_a_4413_);
lean_dec_ref_known(v___x_4411_, 2);
v___x_4414_ = lean_unsigned_to_nat(4u);
v_untilTk_4415_ = l_Lean_Syntax_getArg(v_x_4387_, v___x_4414_);
v___x_4416_ = l_Lean_Fmt_fmt(v_untilTk_4415_, v_a_4388_, v_a_4413_);
if (lean_ptr_tag(v___x_4416_) == 0)
{
lean_object* v_a_4417_; lean_object* v_a_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; 
v_a_4417_ = lean_ctor_get(v___x_4416_, 0);
lean_inc(v_a_4417_);
v_a_4418_ = lean_ctor_get(v___x_4416_, 1);
lean_inc(v_a_4418_);
lean_dec_ref_known(v___x_4416_, 2);
v___x_4419_ = lean_unsigned_to_nat(5u);
v___x_4420_ = l_Lean_Syntax_getArg(v_x_4387_, v___x_4419_);
lean_dec(v_x_4387_);
v___x_4421_ = l_Lean_Fmt_fmt(v___x_4420_, v_a_4388_, v_a_4418_);
if (lean_ptr_tag(v___x_4421_) == 0)
{
lean_object* v_a_4422_; lean_object* v_a_4423_; lean_object* v___x_4425_; uint8_t v_isShared_4426_; uint8_t v_isSharedCheck_4443_; 
v_a_4422_ = lean_ctor_get(v___x_4421_, 0);
v_a_4423_ = lean_ctor_get(v___x_4421_, 1);
v_isSharedCheck_4443_ = !lean_is_exclusive(v___x_4421_);
if (v_isSharedCheck_4443_ == 0)
{
v___x_4425_ = v___x_4421_;
v_isShared_4426_ = v_isSharedCheck_4443_;
goto v_resetjp_4424_;
}
else
{
lean_inc(v_a_4423_);
lean_inc(v_a_4422_);
lean_dec(v___x_4421_);
v___x_4425_ = lean_box(0);
v_isShared_4426_ = v_isSharedCheck_4443_;
goto v_resetjp_4424_;
}
v_resetjp_4424_:
{
lean_object* v___x_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; uint8_t v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4441_; 
v___x_4427_ = lean_mk_empty_array_with_capacity(v___x_4400_);
lean_inc_ref_n(v___x_4427_, 2);
v___x_4428_ = lean_array_push(v___x_4427_, v_a_4417_);
v___x_4429_ = lean_array_push(v___x_4428_, v_a_4422_);
v___x_4430_ = 0;
v___x_4431_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_4431_, 0, v___x_4402_);
lean_ctor_set_uint8(v___x_4431_, 1, v___x_4430_);
lean_ctor_set_uint8(v___x_4431_, 2, v___x_4430_);
lean_ctor_set_uint8(v___x_4431_, 3, v___x_4430_);
v___x_4432_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_4429_, v___x_4431_);
v___x_4433_ = lean_array_push(v___x_4427_, v_a_4407_);
v___x_4434_ = lean_array_push(v___x_4433_, v_a_4412_);
v___x_4435_ = l_Lean_Fmt_Layouts_lines(v___x_4434_);
lean_dec_ref(v___x_4434_);
v___x_4436_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4435_);
v___x_4437_ = lean_array_push(v___x_4427_, v___x_4436_);
v___x_4438_ = lean_array_push(v___x_4437_, v___x_4432_);
v___x_4439_ = l_Lean_Fmt_Layouts_lines(v___x_4438_);
lean_dec_ref(v___x_4438_);
if (v_isShared_4426_ == 0)
{
lean_ctor_set(v___x_4425_, 0, v___x_4439_);
v___x_4441_ = v___x_4425_;
goto v_reusejp_4440_;
}
else
{
lean_object* v_reuseFailAlloc_4442_; 
v_reuseFailAlloc_4442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4442_, 0, v___x_4439_);
lean_ctor_set(v_reuseFailAlloc_4442_, 1, v_a_4423_);
v___x_4441_ = v_reuseFailAlloc_4442_;
goto v_reusejp_4440_;
}
v_reusejp_4440_:
{
return v___x_4441_;
}
}
}
else
{
lean_dec(v_a_4417_);
lean_dec(v_a_4412_);
lean_dec(v_a_4407_);
return v___x_4421_;
}
}
else
{
lean_dec(v_a_4412_);
lean_dec(v_a_4407_);
lean_dec(v_x_4387_);
return v___x_4416_;
}
}
else
{
lean_dec(v_a_4407_);
lean_dec(v_x_4387_);
return v___x_4411_;
}
}
else
{
lean_dec(v_x_4387_);
return v___x_4406_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoRepeatUntil___boxed(lean_object* v_x_4444_, lean_object* v_a_4445_, lean_object* v_a_4446_){
_start:
{
lean_object* v_res_4447_; 
v_res_4447_ = l_Lean_Fmt_fmtDoRepeatUntil(v_x_4444_, v_a_4445_, v_a_4446_);
lean_dec_ref(v_a_4445_);
return v_res_4447_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1(){
_start:
{
lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; lean_object* v___x_4457_; 
v___x_4454_ = l_Lean_Fmt_fmtAttribute;
v___x_4455_ = ((lean_object*)(l_Lean_Fmt_fmtDoRepeatUntil___closed__1));
v___x_4456_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___closed__1));
v___x_4457_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoRepeatUntil___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4454_, v___x_4455_, v___x_4456_, v___x_4457_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___boxed(lean_object* v_a_4460_){
_start:
{
lean_object* v_res_4461_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1();
v_res_4461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4461_, 0, _res.v0);
}
return v_res_4461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoNested(lean_object* v_x_4462_, lean_object* v_a_4463_, lean_object* v_a_4464_){
_start:
{
lean_object* v___x_4465_; uint8_t v___x_4466_; 
v___x_4465_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqItems___closed__2));
lean_inc(v_x_4462_);
v___x_4466_ = l_Lean_Syntax_isOfKind(v_x_4462_, v___x_4465_);
if (v___x_4466_ == 0)
{
lean_object* v___x_4467_; lean_object* v___x_4468_; 
lean_dec(v_x_4462_);
v___x_4467_ = l_Lean_Fmt_Error_partialFormatter;
v___x_4468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4468_, 0, v___x_4467_);
lean_ctor_set(v___x_4468_, 1, v_a_4464_);
return v___x_4468_;
}
else
{
lean_object* v___x_4469_; lean_object* v_doTk_4470_; lean_object* v___x_4471_; 
v___x_4469_ = lean_unsigned_to_nat(0u);
v_doTk_4470_ = l_Lean_Syntax_getArg(v_x_4462_, v___x_4469_);
v___x_4471_ = l_Lean_Fmt_fmt(v_doTk_4470_, v_a_4463_, v_a_4464_);
if (lean_ptr_tag(v___x_4471_) == 0)
{
lean_object* v_a_4472_; lean_object* v_a_4473_; lean_object* v___x_4474_; lean_object* v___x_4475_; lean_object* v___x_4476_; 
v_a_4472_ = lean_ctor_get(v___x_4471_, 0);
lean_inc(v_a_4472_);
v_a_4473_ = lean_ctor_get(v___x_4471_, 1);
lean_inc(v_a_4473_);
lean_dec_ref_known(v___x_4471_, 2);
v___x_4474_ = lean_unsigned_to_nat(1u);
v___x_4475_ = l_Lean_Syntax_getArg(v_x_4462_, v___x_4474_);
lean_dec(v_x_4462_);
v___x_4476_ = l_Lean_Fmt_fmt(v___x_4475_, v_a_4463_, v_a_4473_);
if (lean_ptr_tag(v___x_4476_) == 0)
{
lean_object* v_a_4477_; lean_object* v_a_4478_; lean_object* v___x_4480_; uint8_t v_isShared_4481_; uint8_t v_isSharedCheck_4487_; 
v_a_4477_ = lean_ctor_get(v___x_4476_, 0);
v_a_4478_ = lean_ctor_get(v___x_4476_, 1);
v_isSharedCheck_4487_ = !lean_is_exclusive(v___x_4476_);
if (v_isSharedCheck_4487_ == 0)
{
v___x_4480_ = v___x_4476_;
v_isShared_4481_ = v_isSharedCheck_4487_;
goto v_resetjp_4479_;
}
else
{
lean_inc(v_a_4478_);
lean_inc(v_a_4477_);
lean_dec(v___x_4476_);
v___x_4480_ = lean_box(0);
v_isShared_4481_ = v_isSharedCheck_4487_;
goto v_resetjp_4479_;
}
v_resetjp_4479_:
{
uint8_t v___x_4482_; lean_object* v___x_4483_; lean_object* v___x_4485_; 
v___x_4482_ = 0;
v___x_4483_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_4472_, v_a_4477_, v___x_4482_);
if (v_isShared_4481_ == 0)
{
lean_ctor_set(v___x_4480_, 0, v___x_4483_);
v___x_4485_ = v___x_4480_;
goto v_reusejp_4484_;
}
else
{
lean_object* v_reuseFailAlloc_4486_; 
v_reuseFailAlloc_4486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4486_, 0, v___x_4483_);
lean_ctor_set(v_reuseFailAlloc_4486_, 1, v_a_4478_);
v___x_4485_ = v_reuseFailAlloc_4486_;
goto v_reusejp_4484_;
}
v_reusejp_4484_:
{
return v___x_4485_;
}
}
}
else
{
lean_dec(v_a_4472_);
return v___x_4476_;
}
}
else
{
lean_dec(v_x_4462_);
return v___x_4471_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtDoNested___boxed(lean_object* v_x_4488_, lean_object* v_a_4489_, lean_object* v_a_4490_){
_start:
{
lean_object* v_res_4491_; 
v_res_4491_ = l_Lean_Fmt_fmtDoNested(v_x_4488_, v_a_4489_, v_a_4490_);
lean_dec_ref(v_a_4489_);
return v_res_4491_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1(){
_start:
{
lean_object* v___x_4498_; lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; 
v___x_4498_ = l_Lean_Fmt_fmtAttribute;
v___x_4499_ = ((lean_object*)(l_Lean_Fmt_fmtDoSeqItems___closed__2));
v___x_4500_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___closed__1));
v___x_4501_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtDoNested___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4498_, v___x_4499_, v___x_4500_, v___x_4501_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___boxed(lean_object* v_a_4504_){
_start:
{
lean_object* v_res_4505_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1();
v_res_4505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4505_, 0, _res.v0);
}
return v_res_4505_;
}
}
lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Do(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term(builtin);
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
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtNestedAction___regBuiltin_Lean_Fmt_fmtNestedAction__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoExpr___regBuiltin_Lean_Fmt_fmtDoExpr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqIndent___regBuiltin_Lean_Fmt_fmtDoSeqIndent__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoSeqBracketed___regBuiltin_Lean_Fmt_fmtDoSeqBracketed__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDo___regBuiltin_Lean_Fmt_fmtDo__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermReturn___regBuiltin_Lean_Fmt_fmtTermReturn__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoBreak___regBuiltin_Lean_Fmt_fmtDoBreak__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoContinue___regBuiltin_Lean_Fmt_fmtDoContinue__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReturn___regBuiltin_Lean_Fmt_fmtDoReturn__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDbgTrace___regBuiltin_Lean_Fmt_fmtDoDbgTrace__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoAssert___regBuiltin_Lean_Fmt_fmtDoAssert__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoDebugAssert___regBuiltin_Lean_Fmt_fmtDoDebugAssert__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeat___regBuiltin_Lean_Fmt_fmtDoRepeat__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLet___regBuiltin_Lean_Fmt_fmtDoLet__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoHave___regBuiltin_Lean_Fmt_fmtDoHave__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetArrow___regBuiltin_Lean_Fmt_fmtDoLetArrow__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetElse___regBuiltin_Lean_Fmt_fmtDoLetElse__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetExpr___regBuiltin_Lean_Fmt_fmtDoLetExpr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetMetaExpr___regBuiltin_Lean_Fmt_fmtDoLetMetaExpr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoLetRec___regBuiltin_Lean_Fmt_fmtDoLetRec__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtLetIdDeclNoBinders___regBuiltin_Lean_Fmt_fmtLetIdDeclNoBinders__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassign___regBuiltin_Lean_Fmt_fmtDoReassign__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoReassignArrow___regBuiltin_Lean_Fmt_fmtDoReassignArrow__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfProp___regBuiltin_Lean_Fmt_fmtDoIfProp__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIfLet___regBuiltin_Lean_Fmt_fmtDoIfLet__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoIf___regBuiltin_Lean_Fmt_fmtDoIf__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoUnless___regBuiltin_Lean_Fmt_fmtDoUnless__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermUnless___regBuiltin_Lean_Fmt_fmtTermUnless__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForDecl___regBuiltin_Lean_Fmt_fmtDoForDecl__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoFor___regBuiltin_Lean_Fmt_fmtDoFor__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermFor___regBuiltin_Lean_Fmt_fmtTermFor__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDependentParam___regBuiltin_Lean_Fmt_fmtDependentParam__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatch___regBuiltin_Lean_Fmt_fmtDoMatch__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoMatchExpr___regBuiltin_Lean_Fmt_fmtDoMatchExpr__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoTry___regBuiltin_Lean_Fmt_fmtDoTry__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtTermTry___regBuiltin_Lean_Fmt_fmtTermTry__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoForward___regBuiltin_Lean_Fmt_fmtDoForward__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoWhile___regBuiltin_Lean_Fmt_fmtDoWhile__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoRepeatUntil___regBuiltin_Lean_Fmt_fmtDoRepeatUntil__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Lean_Parser_Do_0__Lean_Fmt_fmtDoNested___regBuiltin_Lean_Fmt_fmtDoNested__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Do(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Do(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Term(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Parser_Do(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Do(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_Formatters_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Lean_Parser_Do(builtin);
}
#ifdef __cplusplus
}
#endif
