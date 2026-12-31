// Lean compiler output
// Module: Lean.Fmt.Formatters.Init.NotationExtra
// Imports: public import Lean.Fmt.FmtM.Basic public import Lean.Fmt.Formatters.Lean.Parser.Term meta import Init.NotationExtra meta import Init.Notation import Lean.Fmt.FmtM.CommonFormatters import Init.Data import Init.While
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_lines(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_withPosition(lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordPrefixedSeq(lean_object*, lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_infixFmtAttribute;
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
extern lean_object* l_Lean_Fmt_TaggedDoc_nl;
lean_object* l_Lean_Fmt_TaggedDoc_Component_withSepAfter(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_quantifierFmtAttribute;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAltsTactic___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_assignmentDeclaration(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_TaggedDoc_flattened(lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_space;
lean_object* l_Lean_Fmt_TaggedDoc_combine(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_fallbackOnOverflow(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtDeclarationSignature(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_zip___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_sepFill(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtDeclWithDeclModifiers(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_pseudoApplication(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_instInhabitedTaggedDoc_default;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_softSpacedAtomic(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_oneOf(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_maybeFlattened(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_hardNested(lean_object*);
lean_object* l_Lean_Fmt_Layouts_spacedAtomic(lean_object*);
lean_object* l_Lean_Fmt_Layouts_keywordSeparated(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_pseudoAligned(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_fmtArrayLit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_sepLines(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_whereDeclaration(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__2_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___closed__0_value)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermMatches___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermMatches___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtTermMatches_spec__0___redArg(lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTermMatches___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Fmt_fmtTermMatches___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtTermMatches___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "term_Matches_|"};
static const lean_object* l_Lean_Fmt_fmtTermMatches___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__1_value;
static const lean_ctor_object l_Lean_Fmt_fmtTermMatches___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtTermMatches___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__2_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__1_value),LEAN_SCALAR_PTR_LITERAL(30, 90, 108, 139, 70, 136, 238, 145)}};
static const lean_object* l_Lean_Fmt_fmtTermMatches___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__2_value;
static const lean_closure_object l_Lean_Fmt_fmtTermMatches___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtTermMatches___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_fmtTermMatches___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__3_value;
static lean_once_cell_t l_Lean_Fmt_fmtTermMatches___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTermMatches___closed__4;
static const lean_closure_object l_Lean_Fmt_fmtTermMatches___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_TaggedDoc_nested, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_fmtTermMatches___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__5_value;
static lean_once_cell_t l_Lean_Fmt_fmtTermMatches___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTermMatches___closed__6;
static lean_once_cell_t l_Lean_Fmt_fmtTermMatches___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTermMatches___closed__7;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermMatches(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermMatches___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtTermMatches_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtTermMatches"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(50, 253, 249, 123, 147, 209, 144, 242)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "unbracketedExplicitBinders"};
static const lean_object* l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 220, 119, 82, 242, 112, 119, 200)}};
static const lean_object* l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1_value;
static const lean_array_object l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnbracketedExplicitBinders(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnbracketedExplicitBinders___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "fmtUnbracketedExplicitBinders"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(126, 212, 153, 225, 208, 198, 136, 97)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtBracketedExplicitBinders___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "bracketedExplicitBinders"};
static const lean_object* l_Lean_Fmt_fmtBracketedExplicitBinders___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtBracketedExplicitBinders___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtBracketedExplicitBinders___closed__0_value),LEAN_SCALAR_PTR_LITERAL(22, 65, 7, 186, 44, 89, 152, 79)}};
static const lean_object* l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBracketedExplicitBinders(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBracketedExplicitBinders___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "fmtBracketedExplicitBinders"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(229, 138, 53, 123, 45, 130, 67, 91)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_explicitBindersToGroup_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_explicitBindersToGroup_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_explicitBindersToGroup___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "explicitBinders"};
static const lean_object* l_Lean_Fmt_explicitBindersToGroup___closed__0 = (const lean_object*)&l_Lean_Fmt_explicitBindersToGroup___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_explicitBindersToGroup___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_explicitBindersToGroup___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_explicitBindersToGroup___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_explicitBindersToGroup___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 149, 127, 13, 202, 239, 226, 94)}};
static const lean_object* l_Lean_Fmt_explicitBindersToGroup___closed__1 = (const lean_object*)&l_Lean_Fmt_explicitBindersToGroup___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_explicitBindersToGroup(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExists___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 8, .m_data = "term∃_,_"};
static const lean_object* l_Lean_Fmt_fmtExists___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExists___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtExists___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExists___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 105, 219, 112, 166, 139, 167, 161)}};
static const lean_object* l_Lean_Fmt_fmtExists___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExists___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExists(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtExists"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(172, 135, 2, 117, 224, 164, 198, 125)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtExistsKeyword___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "termExists_,_"};
static const lean_object* l_Lean_Fmt_fmtExistsKeyword___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtExistsKeyword___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtExistsKeyword___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtExistsKeyword___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 28, 246, 22, 86, 216, 86, 26)}};
static const lean_object* l_Lean_Fmt_fmtExistsKeyword___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtExistsKeyword___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExistsKeyword(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtExistsKeyword"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(179, 40, 7, 182, 83, 236, 253, 158)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSigma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 8, .m_data = "termΣ_,_"};
static const lean_object* l_Lean_Fmt_fmtSigma___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSigma___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSigma___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSigma___closed__0_value),LEAN_SCALAR_PTR_LITERAL(12, 61, 86, 48, 13, 47, 85, 120)}};
static const lean_object* l_Lean_Fmt_fmtSigma___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSigma___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSigma(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtSigma"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(8, 96, 36, 12, 158, 60, 77, 110)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtPSigma___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 9, .m_data = "termΣ'_,_"};
static const lean_object* l_Lean_Fmt_fmtPSigma___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtPSigma___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtPSigma___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtPSigma___closed__0_value),LEAN_SCALAR_PTR_LITERAL(149, 244, 129, 9, 43, 224, 237, 22)}};
static const lean_object* l_Lean_Fmt_fmtPSigma___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtPSigma___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPSigma(lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtPSigma"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(122, 91, 118, 44, 0, 181, 49, 77)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtTimes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(35) << 1) | 1)),((lean_object*)(((size_t)(36) << 1) | 1)),((lean_object*)(((size_t)(35) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtTimes___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTimes___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTimes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTimes___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtTimes___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTimes___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtTimes___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 9, .m_data = "term_×__1"};
static const lean_object* l_Lean_Fmt_fmtTimes___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtTimes___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtTimes___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTimes___closed__2_value),LEAN_SCALAR_PTR_LITERAL(114, 66, 226, 190, 84, 185, 148, 180)}};
static const lean_object* l_Lean_Fmt_fmtTimes___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtTimes___closed__3_value;
static lean_once_cell_t l_Lean_Fmt_fmtTimes___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTimes___closed__4;
static lean_once_cell_t l_Lean_Fmt_fmtTimes___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTimes___closed__5;
static lean_once_cell_t l_Lean_Fmt_fmtTimes___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTimes___closed__6;
static lean_once_cell_t l_Lean_Fmt_fmtTimes___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTimes___closed__7;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimes;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 7, .m_data = "term_×_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(45, 89, 233, 57, 172, 127, 134, 63)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtTimes"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(20, 122, 254, 196, 36, 189, 208, 115)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtSigmaTimes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(35) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(35) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtSigmaTimes___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSigmaTimes___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSigmaTimes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSigmaTimes___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtSigmaTimes___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSigmaTimes___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtSigmaTimes___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtSigmaTimes___closed__2;
static lean_once_cell_t l_Lean_Fmt_fmtSigmaTimes___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtSigmaTimes___closed__3;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSigmaTimes;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtSigmaTimes"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(8, 94, 81, 110, 130, 140, 105, 55)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtTimes_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 10, .m_data = "term_×'__1"};
static const lean_object* l_Lean_Fmt_fmtTimes_x27___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTimes_x27___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTimes_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTimes_x27___closed__0_value),LEAN_SCALAR_PTR_LITERAL(107, 58, 119, 129, 26, 229, 143, 92)}};
static const lean_object* l_Lean_Fmt_fmtTimes_x27___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTimes_x27___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtTimes_x27___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTimes_x27___closed__2;
static lean_once_cell_t l_Lean_Fmt_fmtTimes_x27___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtTimes_x27___closed__3;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTimes_x27;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 8, .m_data = "term_×'_"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 48, 59, 85, 121, 154, 128, 216)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtTimes'"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(200, 116, 254, 47, 45, 23, 6, 224)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___boxed(lean_object*);
static lean_once_cell_t l_Lean_Fmt_fmtPSigmaTimes___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtPSigmaTimes___closed__0;
static lean_once_cell_t l_Lean_Fmt_fmtPSigmaTimes___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtPSigmaTimes___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPSigmaTimes;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtPSigmaTimes"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(119, 156, 230, 70, 19, 67, 219, 236)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSetNotation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "term{_}"};
static const lean_object* l_Lean_Fmt_fmtSetNotation___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSetNotation___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSetNotation___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtSetNotation___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 26, 220, 95, 138, 254, 219, 101)}};
static const lean_object* l_Lean_Fmt_fmtSetNotation___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSetNotation___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSetNotation(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSetNotation___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtSetNotation"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 161, 159, 170, 45, 15, 108, 58)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___boxed(lean_object*);
static const lean_ctor_object l_Lean_Fmt_fmtUnifConstraint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_fmtUnifConstraint___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtUnifConstraint___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtUnifConstraint___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnifConstraint___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtUnifConstraint___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtUnifConstraint___closed__1_value;
static lean_once_cell_t l_Lean_Fmt_fmtUnifConstraint___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtUnifConstraint___closed__2;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnifConstraint;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "unifConstraint"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 40, 39, 182, 219, 40, 214, 56)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtUnifConstraint"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__2 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(12, 238, 168, 235, 193, 135, 71, 253)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__3 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "unifConstraintElem"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(154, 160, 61, 144, 137, 134, 194, 47)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtUnifHint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 34, .m_data = "command__Unif_hint____Where_|_-⊢__"};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 81, 240, 79, 209, 199, 153, 255)}};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtUnifHint___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__2_value;
static const lean_string_object l_Lean_Fmt_fmtUnifHint___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtUnifHint___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtUnifHint___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__4_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__6_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__5_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__6_value;
static const lean_string_object l_Lean_Fmt_fmtUnifHint___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__7 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__7_value;
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__7_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__8 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__8_value;
static const lean_string_object l_Lean_Fmt_fmtUnifHint___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__9 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__9_value;
static const lean_string_object l_Lean_Fmt_fmtUnifHint___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "docComment"};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__10 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__10_value;
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__11_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__11_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__9_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtUnifHint___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__11_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__10_value),LEAN_SCALAR_PTR_LITERAL(44, 76, 179, 33, 27, 4, 201, 125)}};
static const lean_object* l_Lean_Fmt_fmtUnifHint___closed__11 = (const lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnifHint(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnifHint___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtUnifHint"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 170, 27, 183, 217, 207, 95, 254)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___boxed(lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtClassAbbrev___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "classAbbrev"};
static const lean_object* l_Lean_Fmt_fmtClassAbbrev___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__1_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__9_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__1_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 112, 139, 141, 120, 66, 29, 3)}};
static const lean_object* l_Lean_Fmt_fmtClassAbbrev___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtClassAbbrev___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declModifiers"};
static const lean_object* l_Lean_Fmt_fmtClassAbbrev___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__3_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__9_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__3_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__2_value),LEAN_SCALAR_PTR_LITERAL(0, 165, 146, 53, 36, 89, 7, 202)}};
static const lean_object* l_Lean_Fmt_fmtClassAbbrev___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtClassAbbrev___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "declId"};
static const lean_object* l_Lean_Fmt_fmtClassAbbrev___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__4_value;
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__5_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__5_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__9_value),LEAN_SCALAR_PTR_LITERAL(214, 208, 105, 11, 221, 56, 173, 240)}};
static const lean_ctor_object l_Lean_Fmt_fmtClassAbbrev___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__5_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__4_value),LEAN_SCALAR_PTR_LITERAL(243, 92, 136, 33, 216, 98, 92, 25)}};
static const lean_object* l_Lean_Fmt_fmtClassAbbrev___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtClassAbbrev___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtClassAbbrev(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtClassAbbrev___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "fmtClassAbbrev"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(159, 250, 97, 155, 144, 109, 67, 139)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtFunext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "tacticFunext___"};
static const lean_object* l_Lean_Fmt_fmtFunext___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtFunext___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtFunext___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtFunext___closed__0_value),LEAN_SCALAR_PTR_LITERAL(33, 155, 131, 24, 73, 26, 166, 240)}};
static const lean_object* l_Lean_Fmt_fmtFunext___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtFunext___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFunext(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFunext___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtFunext"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 123, 39, 44, 141, 185, 110, 93)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCdotTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cdot"};
static const lean_object* l_Lean_Fmt_fmtCdotTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCdotTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCdotTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(238, 151, 138, 49, 249, 18, 254, 242)}};
static const lean_object* l_Lean_Fmt_fmtCdotTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtCdotTactic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "cdotTk"};
static const lean_object* l_Lean_Fmt_fmtCdotTactic___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtCdotTactic___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCdotTactic___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__2_value),LEAN_SCALAR_PTR_LITERAL(117, 126, 44, 217, 38, 3, 69, 145)}};
static const lean_object* l_Lean_Fmt_fmtCdotTactic___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__3_value;
static const lean_string_object l_Lean_Fmt_fmtCdotTactic___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Fmt_fmtCdotTactic___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__4_value;
static const lean_string_object l_Lean_Fmt_fmtCdotTactic___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Fmt_fmtCdotTactic___closed__5 = (const lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__5_value;
static const lean_ctor_object l_Lean_Fmt_fmtCdotTactic___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCdotTactic___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__6_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtUnifHint___closed__3_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Fmt_fmtCdotTactic___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__6_value_aux_1),((lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__4_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Fmt_fmtCdotTactic___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__6_value_aux_2),((lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Fmt_fmtCdotTactic___closed__6 = (const lean_object*)&l_Lean_Fmt_fmtCdotTactic___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCdotTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCdotTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtCdotTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(217, 119, 198, 12, 175, 9, 227, 96)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtSolve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "solveTactic"};
static const lean_object* l_Lean_Fmt_fmtSolve___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtSolve___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtSolve___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtSolve___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtSolve___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtSolve___closed__0_value),LEAN_SCALAR_PTR_LITERAL(203, 93, 240, 221, 8, 79, 216, 244)}};
static const lean_object* l_Lean_Fmt_fmtSolve___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtSolve___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSolve(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSolve___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fmtSolve"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(189, 107, 45, 234, 188, 59, 6, 115)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStepLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStepLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCalcFirstStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "calcFirstStep"};
static const lean_object* l_Lean_Fmt_fmtCalcFirstStep___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCalcFirstStep___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCalcFirstStep___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCalcFirstStep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCalcFirstStep___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCalcFirstStep___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 79, 246, 49, 58, 153, 94, 105)}};
static const lean_object* l_Lean_Fmt_fmtCalcFirstStep___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCalcFirstStep___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcFirstStep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcFirstStep___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtCalcFirstStep"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 195, 231, 117, 163, 183, 214, 96)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCalcStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "calcStep"};
static const lean_object* l_Lean_Fmt_fmtCalcStep___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCalcStep___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCalcStep___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCalcStep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCalcStep___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCalcStep___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 3, 210, 123, 188, 211, 75, 180)}};
static const lean_object* l_Lean_Fmt_fmtCalcStep___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCalcStep___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStep___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtCalcStep"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 184, 133, 234, 211, 108, 119, 232)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCalcSteps_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCalcSteps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcSteps(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcSteps___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalc(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalc___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCalcTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "calc"};
static const lean_object* l_Lean_Fmt_fmtCalcTerm___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCalcTerm___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCalcTerm___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCalcTerm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCalcTerm___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCalcTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 46, 171, 201, 40, 237, 174, 33)}};
static const lean_object* l_Lean_Fmt_fmtCalcTerm___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCalcTerm___closed__1_value;
static const lean_string_object l_Lean_Fmt_fmtCalcTerm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "calcSteps"};
static const lean_object* l_Lean_Fmt_fmtCalcTerm___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtCalcTerm___closed__2_value;
static const lean_ctor_object l_Lean_Fmt_fmtCalcTerm___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCalcTerm___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCalcTerm___closed__3_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCalcTerm___closed__2_value),LEAN_SCALAR_PTR_LITERAL(115, 10, 254, 10, 206, 238, 242, 161)}};
static const lean_object* l_Lean_Fmt_fmtCalcTerm___closed__3 = (const lean_object*)&l_Lean_Fmt_fmtCalcTerm___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTerm(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTerm___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtCalcTerm"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(9, 252, 122, 212, 11, 76, 43, 246)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtCalcTactic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "calcTactic"};
static const lean_object* l_Lean_Fmt_fmtCalcTactic___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtCalcTactic___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtCalcTactic___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtCalcTactic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtCalcTactic___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtCalcTactic___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 188, 49, 237, 47, 139, 25, 127)}};
static const lean_object* l_Lean_Fmt_fmtCalcTactic___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtCalcTactic___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTactic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTactic___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtCalcTactic"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(134, 39, 87, 9, 193, 245, 2, 36)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_fmtConvCalc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "convCalc_"};
static const lean_object* l_Lean_Fmt_fmtConvCalc___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtConvCalc___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtConvCalc___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Fmt_fmtConvCalc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtConvCalc___closed__1_value_aux_0),((lean_object*)&l_Lean_Fmt_fmtConvCalc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(175, 82, 111, 111, 95, 3, 213, 249)}};
static const lean_object* l_Lean_Fmt_fmtConvCalc___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtConvCalc___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCalc(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCalc___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "fmtConvCalc"};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__0 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Fmt_fmtTermMatches___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(190, 207, 144, 201, 48, 189, 71, 16)}};
static const lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__1 = (const lean_object*)&l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0(lean_object* v_as_10_, size_t v_i_11_, size_t v_stop_12_, lean_object* v_b_13_){
_start:
{
uint8_t v___x_14_; 
v___x_14_ = lean_usize_dec_eq(v_i_11_, v_stop_12_);
if (v___x_14_ == 0)
{
lean_object* v___x_15_; lean_object* v_fst_16_; lean_object* v_snd_17_; lean_object* v___y_19_; 
v___x_15_ = lean_array_uget_borrowed(v_as_10_, v_i_11_);
v_fst_16_ = lean_ctor_get(v___x_15_, 0);
v_snd_17_ = lean_ctor_get(v___x_15_, 1);
if (!lean_is_scalar(v_snd_17_))
{
lean_object* v_val_29_; 
v_val_29_ = lean_ctor_get(v_snd_17_, 0);
lean_inc(v_val_29_);
v___y_19_ = v_val_29_;
goto v___jp_18_;
}
else
{
lean_object* v___x_28_; 
v___x_28_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__3));
v___y_19_ = v___x_28_;
goto v___jp_18_;
}
v___jp_18_:
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; size_t v___x_25_; size_t v___x_26_; 
v___x_20_ = lean_unsigned_to_nat(2u);
v___x_21_ = lean_mk_empty_array_with_capacity(v___x_20_);
lean_inc(v_fst_16_);
v___x_22_ = lean_array_push(v___x_21_, v_fst_16_);
v___x_23_ = lean_array_push(v___x_22_, v___y_19_);
v___x_24_ = l_Array_append___redArg(v_b_13_, v___x_23_);
lean_dec_ref(v___x_23_);
v___x_25_ = ((size_t)1ULL);
v___x_26_ = lean_usize_add(v_i_11_, v___x_25_);
v_i_11_ = v___x_26_;
v_b_13_ = v___x_24_;
goto _start;
}
}
else
{
return v_b_13_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___boxed(lean_object* v_as_30_, lean_object* v_i_31_, lean_object* v_stop_32_, lean_object* v_b_33_){
_start:
{
size_t v_i_boxed_34_; size_t v_stop_boxed_35_; lean_object* v_res_36_; 
v_i_boxed_34_ = lean_unbox_usize(v_i_31_);
lean_dec(v_i_31_);
v_stop_boxed_35_ = lean_unbox_usize(v_stop_32_);
lean_dec(v_stop_32_);
v_res_36_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0(v_as_30_, v_i_boxed_34_, v_stop_boxed_35_, v_b_33_);
lean_dec_ref(v_as_30_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___redArg(lean_object* v_elems_37_, lean_object* v_seps_38_){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; uint8_t v___x_43_; 
v___x_39_ = l_Array_zip___redArg(v_elems_37_, v_seps_38_);
v___x_40_ = lean_unsigned_to_nat(0u);
v___x_41_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0___closed__0));
v___x_42_ = lean_array_get_size(v___x_39_);
v___x_43_ = lean_nat_dec_lt(v___x_40_, v___x_42_);
if (v___x_43_ == 0)
{
lean_dec_ref(v___x_39_);
return v___x_41_;
}
else
{
size_t v___x_44_; size_t v___x_45_; lean_object* v___x_46_; 
v___x_44_ = ((size_t)0ULL);
v___x_45_ = lean_usize_of_nat(v___x_42_);
v___x_46_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps_spec__0(v___x_39_, v___x_44_, v___x_45_, v___x_41_);
lean_dec_ref(v___x_39_);
return v___x_46_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___redArg___boxed(lean_object* v_elems_47_, lean_object* v_seps_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___redArg(v_elems_47_, v_seps_48_);
lean_dec_ref(v_seps_48_);
lean_dec_ref(v_elems_47_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps(lean_object* v_kinds_50_, lean_object* v_elems_51_, lean_object* v_seps_52_, lean_object* v_sep_53_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___redArg(v_elems_51_, v_seps_52_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___boxed(lean_object* v_kinds_55_, lean_object* v_elems_56_, lean_object* v_seps_57_, lean_object* v_sep_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps(v_kinds_55_, v_elems_56_, v_seps_57_, v_sep_58_);
lean_dec_ref(v_sep_58_);
lean_dec_ref(v_seps_57_);
lean_dec_ref(v_elems_56_);
lean_dec(v_kinds_55_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0___redArg(lean_object* v_secondaryPats_60_, lean_object* v_a_61_){
_start:
{
lean_object* v_fst_62_; lean_object* v_snd_63_; lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_89_; 
v_fst_62_ = lean_ctor_get(v_a_61_, 0);
v_snd_63_ = lean_ctor_get(v_a_61_, 1);
v_isSharedCheck_89_ = !lean_is_exclusive(v_a_61_);
if (v_isSharedCheck_89_ == 0)
{
v___x_65_ = v_a_61_;
v_isShared_66_ = v_isSharedCheck_89_;
goto v_resetjp_64_;
}
else
{
lean_inc(v_snd_63_);
lean_inc(v_fst_62_);
lean_dec(v_a_61_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_89_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v___x_67_; uint8_t v___x_68_; 
v___x_67_ = lean_array_get_size(v_secondaryPats_60_);
v___x_68_ = lean_nat_dec_lt(v_fst_62_, v___x_67_);
if (v___x_68_ == 0)
{
lean_object* v___x_70_; 
if (v_isShared_66_ == 0)
{
v___x_70_ = v___x_65_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_71_; 
v_reuseFailAlloc_71_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_71_, 0, v_fst_62_);
lean_ctor_set(v_reuseFailAlloc_71_, 1, v_snd_63_);
v___x_70_ = v_reuseFailAlloc_71_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
return v___x_70_;
}
}
else
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_86_; 
v___x_72_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_73_ = lean_array_get_borrowed(v___x_72_, v_secondaryPats_60_, v_fst_62_);
v___x_74_ = lean_unsigned_to_nat(1u);
v___x_75_ = lean_nat_add(v_fst_62_, v___x_74_);
v___x_76_ = lean_array_get_borrowed(v___x_72_, v_secondaryPats_60_, v___x_75_);
lean_dec(v___x_75_);
v___x_77_ = lean_unsigned_to_nat(2u);
v___x_78_ = lean_mk_empty_array_with_capacity(v___x_77_);
lean_inc(v___x_73_);
v___x_79_ = lean_array_push(v___x_78_, v___x_73_);
lean_inc(v___x_76_);
v___x_80_ = lean_array_push(v___x_79_, v___x_76_);
v___x_81_ = l_Lean_Fmt_Layouts_softSpacedAtomic(v___x_80_);
lean_dec_ref(v___x_80_);
v___x_82_ = l_Lean_Fmt_TaggedDoc_nested(v___x_81_);
v___x_83_ = lean_array_push(v_snd_63_, v___x_82_);
v___x_84_ = lean_nat_add(v_fst_62_, v___x_77_);
lean_dec(v_fst_62_);
if (v_isShared_66_ == 0)
{
lean_ctor_set(v___x_65_, 1, v___x_83_);
lean_ctor_set(v___x_65_, 0, v___x_84_);
v___x_86_ = v___x_65_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v___x_84_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v___x_83_);
v___x_86_ = v_reuseFailAlloc_88_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
v_a_61_ = v___x_86_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0___redArg___boxed(lean_object* v_secondaryPats_90_, lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0___redArg(v_secondaryPats_90_, v_a_91_);
lean_dec_ref(v_secondaryPats_90_);
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___lam__0(lean_object* v___y_93_){
_start:
{
lean_inc_ref(v___y_93_);
return v___y_93_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___lam__0___boxed(lean_object* v___y_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___lam__0(v___y_94_);
lean_dec_ref(v___y_94_);
return v_res_95_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___closed__1(void){
_start:
{
lean_object* v___f_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___f_97_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___closed__0));
v___x_98_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v___f_97_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1(size_t v_sz_100_, size_t v_i_101_, lean_object* v_bs_102_){
_start:
{
uint8_t v___x_103_; 
v___x_103_ = lean_usize_dec_lt(v_i_101_, v_sz_100_);
if (v___x_103_ == 0)
{
return v_bs_102_;
}
else
{
lean_object* v_v_104_; lean_object* v___x_105_; lean_object* v_bs_x27_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; size_t v___x_110_; size_t v___x_111_; lean_object* v___x_112_; 
v_v_104_ = lean_array_uget(v_bs_102_, v_i_101_);
v___x_105_ = lean_unsigned_to_nat(0u);
v_bs_x27_106_ = lean_array_uset(v_bs_102_, v_i_101_, v___x_105_);
v___x_107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_107_, 0, v_v_104_);
v___x_108_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___closed__1);
v___x_109_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_107_, v___x_108_);
v___x_110_ = ((size_t)1ULL);
v___x_111_ = lean_usize_add(v_i_101_, v___x_110_);
v___x_112_ = lean_array_uset(v_bs_x27_106_, v_i_101_, v___x_109_);
v_i_101_ = v___x_111_;
v_bs_102_ = v___x_112_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1___boxed(lean_object* v_sz_114_, lean_object* v_i_115_, lean_object* v_bs_116_){
_start:
{
size_t v_sz_boxed_117_; size_t v_i_boxed_118_; lean_object* v_res_119_; 
v_sz_boxed_117_ = lean_unbox_usize(v_sz_114_);
lean_dec(v_sz_114_);
v_i_boxed_118_ = lean_unbox_usize(v_i_115_);
lean_dec(v_i_115_);
v_res_119_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1(v_sz_boxed_117_, v_i_boxed_118_, v_bs_116_);
return v_res_119_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats(lean_object* v_secondaryPats_125_){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v_snd_128_; size_t v_sz_129_; size_t v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_126_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___closed__1));
v___x_127_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0___redArg(v_secondaryPats_125_, v___x_126_);
v_snd_128_ = lean_ctor_get(v___x_127_, 1);
lean_inc(v_snd_128_);
lean_dec_ref(v___x_127_);
v_sz_129_ = lean_array_size(v_snd_128_);
v___x_130_ = ((size_t)0ULL);
v___x_131_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__1(v_sz_129_, v___x_130_, v_snd_128_);
v___x_132_ = l_Lean_Fmt_TaggedDoc_combine(v___x_131_);
lean_dec_ref(v___x_131_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___boxed(lean_object* v_secondaryPats_133_){
_start:
{
lean_object* v_res_134_; 
v_res_134_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats(v_secondaryPats_133_);
lean_dec_ref(v_secondaryPats_133_);
return v_res_134_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0(lean_object* v_secondaryPats_135_, lean_object* v_inst_136_, lean_object* v_a_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0___redArg(v_secondaryPats_135_, v_a_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0___boxed(lean_object* v_secondaryPats_139_, lean_object* v_inst_140_, lean_object* v_a_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats_spec__0(v_secondaryPats_139_, v_inst_140_, v_a_141_);
lean_dec_ref(v_secondaryPats_139_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermMatches___lam__0(lean_object* v___y_143_){
_start:
{
lean_inc_ref(v___y_143_);
return v___y_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermMatches___lam__0___boxed(lean_object* v___y_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l_Lean_Fmt_fmtTermMatches___lam__0(v___y_144_);
lean_dec_ref(v___y_144_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtTermMatches_spec__0___redArg(lean_object* v_a_146_, lean_object* v_b_147_){
_start:
{
lean_object* v_array_148_; lean_object* v_start_149_; lean_object* v_stop_150_; lean_object* v___x_152_; uint8_t v_isShared_153_; uint8_t v_isSharedCheck_163_; 
v_array_148_ = lean_ctor_get(v_a_146_, 0);
v_start_149_ = lean_ctor_get(v_a_146_, 1);
v_stop_150_ = lean_ctor_get(v_a_146_, 2);
v_isSharedCheck_163_ = !lean_is_exclusive(v_a_146_);
if (v_isSharedCheck_163_ == 0)
{
v___x_152_ = v_a_146_;
v_isShared_153_ = v_isSharedCheck_163_;
goto v_resetjp_151_;
}
else
{
lean_inc(v_stop_150_);
lean_inc(v_start_149_);
lean_inc(v_array_148_);
lean_dec(v_a_146_);
v___x_152_ = lean_box(0);
v_isShared_153_ = v_isSharedCheck_163_;
goto v_resetjp_151_;
}
v_resetjp_151_:
{
uint8_t v___x_154_; 
v___x_154_ = lean_nat_dec_lt(v_start_149_, v_stop_150_);
if (v___x_154_ == 0)
{
lean_del_object(v___x_152_);
lean_dec(v_stop_150_);
lean_dec(v_start_149_);
lean_dec_ref(v_array_148_);
return v_b_147_;
}
else
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_158_; 
v___x_155_ = lean_unsigned_to_nat(1u);
v___x_156_ = lean_nat_add(v_start_149_, v___x_155_);
lean_inc_ref(v_array_148_);
if (v_isShared_153_ == 0)
{
lean_ctor_set(v___x_152_, 1, v___x_156_);
v___x_158_ = v___x_152_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_array_148_);
lean_ctor_set(v_reuseFailAlloc_162_, 1, v___x_156_);
lean_ctor_set(v_reuseFailAlloc_162_, 2, v_stop_150_);
v___x_158_ = v_reuseFailAlloc_162_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_159_ = lean_array_fget(v_array_148_, v_start_149_);
lean_dec(v_start_149_);
lean_dec_ref(v_array_148_);
v___x_160_ = lean_array_push(v_b_147_, v___x_159_);
v_a_146_ = v___x_158_;
v_b_147_ = v___x_160_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermMatches___closed__4(void){
_start:
{
lean_object* v___f_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v___f_170_ = ((lean_object*)(l_Lean_Fmt_fmtTermMatches___closed__3));
v___x_171_ = l_Lean_Fmt_TaggedDoc_space;
v___x_172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_172_, 0, v___x_171_);
lean_ctor_set(v___x_172_, 1, v___f_170_);
return v___x_172_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermMatches___closed__6(void){
_start:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_174_ = ((lean_object*)(l_Lean_Fmt_fmtTermMatches___closed__5));
v___x_175_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
lean_ctor_set(v___x_176_, 1, v___x_174_);
return v___x_176_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTermMatches___closed__7(void){
_start:
{
lean_object* v___f_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___f_177_ = ((lean_object*)(l_Lean_Fmt_fmtTermMatches___closed__3));
v___x_178_ = l_Lean_Fmt_TaggedDoc_nl;
v___x_179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_179_, 0, v___x_178_);
lean_ctor_set(v___x_179_, 1, v___f_177_);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermMatches(lean_object* v_x_180_, lean_object* v_a_181_, lean_object* v_a_182_){
_start:
{
lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_183_ = ((lean_object*)(l_Lean_Fmt_fmtTermMatches___closed__2));
lean_inc(v_x_180_);
v___x_184_ = l_Lean_Syntax_isOfKind(v_x_180_, v___x_183_);
if (v___x_184_ == 0)
{
lean_object* v___x_185_; lean_object* v___x_186_; 
lean_dec(v_x_180_);
v___x_185_ = l_Lean_Fmt_Error_partialFormatter;
v___x_186_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_186_, 0, v___x_185_);
lean_ctor_set(v___x_186_, 1, v_a_182_);
return v___x_186_;
}
else
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_187_ = lean_unsigned_to_nat(0u);
v___x_188_ = l_Lean_Syntax_getArg(v_x_180_, v___x_187_);
v___x_189_ = l_Lean_Fmt_fmt(v___x_188_, v_a_181_, v_a_182_);
if (lean_ptr_tag(v___x_189_) == 0)
{
lean_object* v_a_190_; lean_object* v_a_191_; lean_object* v___x_192_; lean_object* v_matchesTk_193_; lean_object* v___x_194_; 
v_a_190_ = lean_ctor_get(v___x_189_, 0);
lean_inc(v_a_190_);
v_a_191_ = lean_ctor_get(v___x_189_, 1);
lean_inc(v_a_191_);
lean_dec_ref_known(v___x_189_, 2);
v___x_192_ = lean_unsigned_to_nat(1u);
v_matchesTk_193_ = l_Lean_Syntax_getArg(v_x_180_, v___x_192_);
v___x_194_ = l_Lean_Fmt_fmt(v_matchesTk_193_, v_a_181_, v_a_191_);
if (lean_ptr_tag(v___x_194_) == 0)
{
lean_object* v_a_195_; lean_object* v_a_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v_pats_199_; lean_object* v___x_200_; 
v_a_195_ = lean_ctor_get(v___x_194_, 0);
lean_inc(v_a_195_);
v_a_196_ = lean_ctor_get(v___x_194_, 1);
lean_inc(v_a_196_);
lean_dec_ref_known(v___x_194_, 2);
v___x_197_ = lean_unsigned_to_nat(2u);
v___x_198_ = l_Lean_Syntax_getArg(v_x_180_, v___x_197_);
lean_dec(v_x_180_);
v_pats_199_ = l_Lean_Syntax_getArgs(v___x_198_);
lean_dec(v___x_198_);
v___x_200_ = l_Lean_Fmt_fmtTSepArray___redArg(v_pats_199_, v_a_181_, v_a_196_);
if (lean_ptr_tag(v___x_200_) == 0)
{
lean_object* v_a_201_; lean_object* v_a_202_; lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_257_; 
v_a_201_ = lean_ctor_get(v___x_200_, 0);
v_a_202_ = lean_ctor_get(v___x_200_, 1);
v_isSharedCheck_257_ = !lean_is_exclusive(v___x_200_);
if (v_isSharedCheck_257_ == 0)
{
v___x_204_ = v___x_200_;
v_isShared_205_ = v_isSharedCheck_257_;
goto v_resetjp_203_;
}
else
{
lean_inc(v_a_202_);
lean_inc(v_a_201_);
lean_dec(v___x_200_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_257_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
lean_object* v___x_206_; uint8_t v___x_207_; 
v___x_206_ = lean_array_get_size(v_a_201_);
v___x_207_ = lean_nat_dec_eq(v___x_206_, v___x_192_);
if (v___x_207_ == 0)
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_249_; 
v___x_208_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_209_ = lean_array_get_borrowed(v___x_208_, v_a_201_, v___x_187_);
lean_inc(v___x_209_);
v___x_210_ = l_Lean_Fmt_TaggedDoc_nested(v___x_209_);
v___x_211_ = l_Array_toSubarray___redArg(v_a_201_, v___x_192_, v___x_206_);
v___x_212_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats___closed__0));
v___x_213_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtTermMatches_spec__0___redArg(v___x_211_, v___x_212_);
v___x_214_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches_fmtSecondaryPats(v___x_213_);
lean_dec_ref(v___x_213_);
v___x_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_215_, 0, v_a_195_);
v___x_216_ = lean_obj_once(&l_Lean_Fmt_fmtTermMatches___closed__4, &l_Lean_Fmt_fmtTermMatches___closed__4_once, _init_l_Lean_Fmt_fmtTermMatches___closed__4);
lean_inc_ref(v___x_215_);
v___x_217_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_215_, v___x_216_);
lean_inc_ref(v___x_210_);
v___x_218_ = l_Lean_Fmt_TaggedDoc_flattened(v___x_210_);
v___x_219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
v___x_220_ = lean_obj_once(&l_Lean_Fmt_fmtTermMatches___closed__6, &l_Lean_Fmt_fmtTermMatches___closed__6_once, _init_l_Lean_Fmt_fmtTermMatches___closed__6);
v___x_221_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_219_, v___x_220_);
v___x_222_ = lean_box(0);
v___x_223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_223_, 0, v___x_214_);
v___x_224_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_224_, 0, v___x_222_);
lean_ctor_set(v___x_224_, 1, v___x_223_);
lean_ctor_set(v___x_224_, 2, v___x_222_);
v___x_225_ = lean_unsigned_to_nat(3u);
v___x_226_ = lean_mk_empty_array_with_capacity(v___x_225_);
lean_inc_ref(v___x_226_);
v___x_227_ = lean_array_push(v___x_226_, v___x_217_);
v___x_228_ = lean_array_push(v___x_227_, v___x_221_);
lean_inc_ref(v___x_224_);
v___x_229_ = lean_array_push(v___x_228_, v___x_224_);
v___x_230_ = l_Lean_Fmt_TaggedDoc_combine(v___x_229_);
lean_dec_ref(v___x_229_);
v___x_231_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_215_, v___x_220_);
v___x_232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_232_, 0, v___x_210_);
v___x_233_ = lean_obj_once(&l_Lean_Fmt_fmtTermMatches___closed__7, &l_Lean_Fmt_fmtTermMatches___closed__7_once, _init_l_Lean_Fmt_fmtTermMatches___closed__7);
v___x_234_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_232_, v___x_233_);
v___x_235_ = lean_array_push(v___x_226_, v___x_231_);
v___x_236_ = lean_array_push(v___x_235_, v___x_234_);
v___x_237_ = lean_array_push(v___x_236_, v___x_224_);
v___x_238_ = l_Lean_Fmt_TaggedDoc_combine(v___x_237_);
lean_dec_ref(v___x_237_);
v___x_239_ = lean_mk_empty_array_with_capacity(v___x_197_);
lean_inc_ref(v___x_239_);
v___x_240_ = lean_array_push(v___x_239_, v___x_230_);
v___x_241_ = lean_array_push(v___x_240_, v___x_238_);
v___x_242_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_241_);
v___x_243_ = l_Lean_Fmt_TaggedDoc_maybeFlattened(v___x_242_);
v___x_244_ = l_Lean_Fmt_TaggedDoc_hardNested(v_a_190_);
v___x_245_ = lean_array_push(v___x_239_, v___x_244_);
v___x_246_ = lean_array_push(v___x_245_, v___x_243_);
v___x_247_ = l_Lean_Fmt_Layouts_spacedAtomic(v___x_246_);
lean_dec_ref(v___x_246_);
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 0, v___x_247_);
v___x_249_ = v___x_204_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v___x_247_);
lean_ctor_set(v_reuseFailAlloc_250_, 1, v_a_202_);
v___x_249_ = v_reuseFailAlloc_250_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
return v___x_249_;
}
}
else
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_255_; 
v___x_251_ = lean_array_fget(v_a_201_, v___x_187_);
lean_dec(v_a_201_);
v___x_252_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_252_, 0, v___x_207_);
lean_ctor_set_uint8(v___x_252_, 1, v___x_207_);
v___x_253_ = l_Lean_Fmt_Layouts_keywordSeparated(v_a_190_, v_a_195_, v___x_251_, v___x_252_);
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 0, v___x_253_);
v___x_255_ = v___x_204_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v___x_253_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_a_202_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
}
}
else
{
lean_object* v_a_258_; lean_object* v_a_259_; lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_266_; 
lean_dec(v_a_195_);
lean_dec(v_a_190_);
v_a_258_ = lean_ctor_get(v___x_200_, 0);
v_a_259_ = lean_ctor_get(v___x_200_, 1);
v_isSharedCheck_266_ = !lean_is_exclusive(v___x_200_);
if (v_isSharedCheck_266_ == 0)
{
v___x_261_ = v___x_200_;
v_isShared_262_ = v_isSharedCheck_266_;
goto v_resetjp_260_;
}
else
{
lean_inc(v_a_259_);
lean_inc(v_a_258_);
lean_dec(v___x_200_);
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
v_reuseFailAlloc_265_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_a_258_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_a_259_);
v___x_264_ = v_reuseFailAlloc_265_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
return v___x_264_;
}
}
}
}
else
{
lean_dec(v_a_190_);
lean_dec(v_x_180_);
return v___x_194_;
}
}
else
{
lean_dec(v_x_180_);
return v___x_189_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTermMatches___boxed(lean_object* v_x_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_Lean_Fmt_fmtTermMatches(v_x_267_, v_a_268_, v_a_269_);
lean_dec_ref(v_a_268_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtTermMatches_spec__0(lean_object* v_inst_271_, lean_object* v_R_272_, lean_object* v_a_273_, lean_object* v_b_274_){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtTermMatches_spec__0___redArg(v_a_273_, v_b_274_);
return v___x_275_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1(){
_start:
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_283_ = l_Lean_Fmt_fmtAttribute;
v___x_284_ = ((lean_object*)(l_Lean_Fmt_fmtTermMatches___closed__2));
v___x_285_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__2));
v___x_286_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermMatches___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_283_, v___x_284_, v___x_285_, v___x_286_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___boxed(lean_object* v_a_289_){
_start:
{
lean_object* v_res_290_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1();
v_res_290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_290_, 0, _res.v0);
}
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnbracketedExplicitBinders(lean_object* v_x_299_, lean_object* v_a_300_, lean_object* v_a_301_){
_start:
{
lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_302_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1));
lean_inc(v_x_299_);
v___x_303_ = l_Lean_Syntax_isOfKind(v_x_299_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___x_304_; lean_object* v___x_305_; 
lean_dec(v_x_299_);
v___x_304_ = l_Lean_Fmt_Error_partialFormatter;
v___x_305_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
lean_ctor_set(v___x_305_, 1, v_a_301_);
return v___x_305_;
}
else
{
lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v_typeAscriptionTk_x3f_309_; lean_object* v_type_x3f_310_; lean_object* v___y_311_; lean_object* v___y_312_; lean_object* v___x_318_; lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_306_ = lean_unsigned_to_nat(0u);
v___x_307_ = l_Lean_Syntax_getArg(v_x_299_, v___x_306_);
v___x_318_ = lean_unsigned_to_nat(1u);
v___x_319_ = l_Lean_Syntax_getArg(v_x_299_, v___x_318_);
lean_dec(v_x_299_);
v___x_320_ = l_Lean_Syntax_isNone(v___x_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_321_; uint8_t v___x_322_; 
v___x_321_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_319_);
v___x_322_ = l_Lean_Syntax_matchesNull(v___x_319_, v___x_321_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; lean_object* v___x_324_; 
lean_dec(v___x_319_);
lean_dec(v___x_307_);
v___x_323_ = l_Lean_Fmt_Error_partialFormatter;
v___x_324_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
lean_ctor_set(v___x_324_, 1, v_a_301_);
return v___x_324_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_325_; lean_object* v_type_x3f_326_; lean_object* v___x_327_; lean_object* v___x_328_; 
v_typeAscriptionTk_x3f_325_ = l_Lean_Syntax_getArg(v___x_319_, v___x_306_);
v_type_x3f_326_ = l_Lean_Syntax_getArg(v___x_319_, v___x_318_);
lean_dec(v___x_319_);
v___x_327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_327_, 0, v_typeAscriptionTk_x3f_325_);
v___x_328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_328_, 0, v_type_x3f_326_);
v_typeAscriptionTk_x3f_309_ = v___x_327_;
v_type_x3f_310_ = v___x_328_;
v___y_311_ = v_a_300_;
v___y_312_ = v_a_301_;
goto v___jp_308_;
}
}
else
{
lean_object* v___x_329_; 
lean_dec(v___x_319_);
v___x_329_ = lean_box(0);
v_typeAscriptionTk_x3f_309_ = v___x_329_;
v_type_x3f_310_ = v___x_329_;
v___y_311_ = v_a_300_;
v___y_312_ = v_a_301_;
goto v___jp_308_;
}
v___jp_308_:
{
lean_object* v_ids_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v_ids_313_ = l_Lean_Syntax_getArgs(v___x_307_);
lean_dec(v___x_307_);
v___x_314_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2));
v___x_315_ = lean_box(0);
v___x_316_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__3));
v___x_317_ = l_Lean_Fmt_fmtBinder(v___x_314_, v_ids_313_, v___x_314_, v_typeAscriptionTk_x3f_309_, v_type_x3f_310_, v___x_315_, v___x_314_, v___x_316_, v___y_311_, v___y_312_);
return v___x_317_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnbracketedExplicitBinders___boxed(lean_object* v_x_330_, lean_object* v_a_331_, lean_object* v_a_332_){
_start:
{
lean_object* v_res_333_; 
v_res_333_ = l_Lean_Fmt_fmtUnbracketedExplicitBinders(v_x_330_, v_a_331_, v_a_332_);
lean_dec_ref(v_a_331_);
return v_res_333_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1(){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_340_ = l_Lean_Fmt_fmtAttribute;
v___x_341_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1));
v___x_342_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__1));
v___x_343_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_340_, v___x_341_, v___x_342_, v___x_343_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___boxed(lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1();
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBracketedExplicitBinders(lean_object* v_x_352_, lean_object* v_a_353_, lean_object* v_a_354_){
_start:
{
lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_355_ = ((lean_object*)(l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1));
lean_inc(v_x_352_);
v___x_356_ = l_Lean_Syntax_isOfKind(v_x_352_, v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; lean_object* v___x_358_; 
lean_dec(v_x_352_);
v___x_357_ = l_Lean_Fmt_Error_partialFormatter;
v___x_358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_357_);
lean_ctor_set(v___x_358_, 1, v_a_354_);
return v___x_358_;
}
else
{
lean_object* v___x_359_; lean_object* v_lbTk_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v_typeAscriptionTk_364_; lean_object* v___x_365_; lean_object* v_type_366_; lean_object* v___x_367_; lean_object* v_rbTk_368_; lean_object* v_ids_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_359_ = lean_unsigned_to_nat(0u);
v_lbTk_360_ = l_Lean_Syntax_getArg(v_x_352_, v___x_359_);
v___x_361_ = lean_unsigned_to_nat(1u);
v___x_362_ = l_Lean_Syntax_getArg(v_x_352_, v___x_361_);
v___x_363_ = lean_unsigned_to_nat(2u);
v_typeAscriptionTk_364_ = l_Lean_Syntax_getArg(v_x_352_, v___x_363_);
v___x_365_ = lean_unsigned_to_nat(3u);
v_type_366_ = l_Lean_Syntax_getArg(v_x_352_, v___x_365_);
v___x_367_ = lean_unsigned_to_nat(4u);
v_rbTk_368_ = l_Lean_Syntax_getArg(v_x_352_, v___x_367_);
lean_dec(v_x_352_);
v_ids_369_ = l_Lean_Syntax_getArgs(v___x_362_);
lean_dec(v___x_362_);
v___x_370_ = lean_mk_empty_array_with_capacity(v___x_361_);
lean_inc_ref(v___x_370_);
v___x_371_ = lean_array_push(v___x_370_, v_lbTk_360_);
v___x_372_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2));
v___x_373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_373_, 0, v_typeAscriptionTk_364_);
v___x_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_374_, 0, v_type_366_);
v___x_375_ = lean_box(0);
v___x_376_ = lean_array_push(v___x_370_, v_rbTk_368_);
v___x_377_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__3));
v___x_378_ = l_Lean_Fmt_fmtBinder(v___x_371_, v_ids_369_, v___x_372_, v___x_373_, v___x_374_, v___x_375_, v___x_376_, v___x_377_, v_a_353_, v_a_354_);
return v___x_378_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBracketedExplicitBinders___boxed(lean_object* v_x_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Lean_Fmt_fmtBracketedExplicitBinders(v_x_379_, v_a_380_, v_a_381_);
lean_dec_ref(v_a_380_);
return v_res_382_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1(){
_start:
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; 
v___x_389_ = l_Lean_Fmt_fmtAttribute;
v___x_390_ = ((lean_object*)(l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1));
v___x_391_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__1));
v___x_392_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBracketedExplicitBinders___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_389_, v___x_390_, v___x_391_, v___x_392_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___boxed(lean_object* v_a_395_){
_start:
{
lean_object* v_res_396_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1();
v_res_396_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_396_, 0, _res.v0);
}
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_explicitBindersToGroup_spec__0(size_t v_sz_397_, size_t v_i_398_, lean_object* v_bs_399_){
_start:
{
uint8_t v___x_400_; 
v___x_400_ = lean_usize_dec_lt(v_i_398_, v_sz_397_);
if (v___x_400_ == 0)
{
lean_object* v___x_401_; 
v___x_401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_401_, 0, v_bs_399_);
return v___x_401_;
}
else
{
lean_object* v_v_402_; lean_object* v___x_403_; uint8_t v___x_404_; 
v_v_402_ = lean_array_uget(v_bs_399_, v_i_398_);
v___x_403_ = ((lean_object*)(l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1));
lean_inc(v_v_402_);
v___x_404_ = l_Lean_Syntax_isOfKind(v_v_402_, v___x_403_);
if (v___x_404_ == 0)
{
lean_object* v___x_405_; 
lean_dec(v_v_402_);
lean_dec_ref(v_bs_399_);
v___x_405_ = lean_box(0);
return v___x_405_;
}
else
{
lean_object* v___x_406_; lean_object* v_bs_x27_407_; size_t v___x_408_; size_t v___x_409_; lean_object* v___x_410_; 
v___x_406_ = lean_unsigned_to_nat(0u);
v_bs_x27_407_ = lean_array_uset(v_bs_399_, v_i_398_, v___x_406_);
v___x_408_ = ((size_t)1ULL);
v___x_409_ = lean_usize_add(v_i_398_, v___x_408_);
v___x_410_ = lean_array_uset(v_bs_x27_407_, v_i_398_, v_v_402_);
v_i_398_ = v___x_409_;
v_bs_399_ = v___x_410_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_explicitBindersToGroup_spec__0___boxed(lean_object* v_sz_412_, lean_object* v_i_413_, lean_object* v_bs_414_){
_start:
{
size_t v_sz_boxed_415_; size_t v_i_boxed_416_; lean_object* v_res_417_; 
v_sz_boxed_415_ = lean_unbox_usize(v_sz_412_);
lean_dec(v_sz_412_);
v_i_boxed_416_ = lean_unbox_usize(v_i_413_);
lean_dec(v_i_413_);
v_res_417_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_explicitBindersToGroup_spec__0(v_sz_boxed_415_, v_i_boxed_416_, v_bs_414_);
return v_res_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_explicitBindersToGroup(lean_object* v_bs_422_){
_start:
{
lean_object* v___x_423_; uint8_t v___x_424_; 
v___x_423_ = ((lean_object*)(l_Lean_Fmt_explicitBindersToGroup___closed__1));
lean_inc(v_bs_422_);
v___x_424_ = l_Lean_Syntax_isOfKind(v_bs_422_, v___x_423_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; 
lean_dec(v_bs_422_);
v___x_425_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2));
return v___x_425_;
}
else
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v___x_426_ = lean_unsigned_to_nat(0u);
v___x_427_ = l_Lean_Syntax_getArg(v_bs_422_, v___x_426_);
lean_dec(v_bs_422_);
v___x_428_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1));
lean_inc(v___x_427_);
v___x_429_ = l_Lean_Syntax_isOfKind(v___x_427_, v___x_428_);
if (v___x_429_ == 0)
{
lean_object* v___x_430_; size_t v_sz_431_; size_t v___x_432_; lean_object* v___x_433_; 
v___x_430_ = l_Lean_Syntax_getArgs(v___x_427_);
lean_dec(v___x_427_);
v_sz_431_ = lean_array_size(v___x_430_);
v___x_432_ = ((size_t)0ULL);
v___x_433_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_explicitBindersToGroup_spec__0(v_sz_431_, v___x_432_, v___x_430_);
if (!lean_is_scalar(v___x_433_))
{
lean_object* v_val_435_; 
v_val_435_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_val_435_);
lean_dec_ref_known(v___x_433_, 1);
return v_val_435_;
}
else
{
lean_object* v___x_434_; 
v___x_434_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2));
return v___x_434_;
}
}
else
{
lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_436_ = lean_unsigned_to_nat(1u);
v___x_437_ = lean_mk_empty_array_with_capacity(v___x_436_);
v___x_438_ = lean_array_push(v___x_437_, v___x_427_);
return v___x_438_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExists(lean_object* v_x_442_){
_start:
{
lean_object* v___x_443_; uint8_t v___x_444_; 
v___x_443_ = ((lean_object*)(l_Lean_Fmt_fmtExists___closed__1));
lean_inc(v_x_442_);
v___x_444_ = l_Lean_Syntax_isOfKind(v_x_442_, v___x_443_);
if (v___x_444_ == 0)
{
lean_object* v___x_445_; 
lean_dec(v_x_442_);
v___x_445_ = lean_box(0);
return v___x_445_;
}
else
{
lean_object* v___x_446_; lean_object* v_bs_447_; lean_object* v___x_448_; uint8_t v___x_449_; 
v___x_446_ = lean_unsigned_to_nat(1u);
v_bs_447_ = l_Lean_Syntax_getArg(v_x_442_, v___x_446_);
v___x_448_ = ((lean_object*)(l_Lean_Fmt_explicitBindersToGroup___closed__1));
lean_inc(v_bs_447_);
v___x_449_ = l_Lean_Syntax_isOfKind(v_bs_447_, v___x_448_);
if (v___x_449_ == 0)
{
lean_object* v___x_450_; 
lean_dec(v_bs_447_);
lean_dec(v_x_442_);
v___x_450_ = lean_box(0);
return v___x_450_;
}
else
{
lean_object* v___x_451_; lean_object* v_exTk_452_; lean_object* v___x_453_; lean_object* v_commaTk_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_451_ = lean_unsigned_to_nat(0u);
v_exTk_452_ = l_Lean_Syntax_getArg(v_x_442_, v___x_451_);
v___x_453_ = lean_unsigned_to_nat(2u);
v_commaTk_454_ = l_Lean_Syntax_getArg(v_x_442_, v___x_453_);
v___x_455_ = lean_unsigned_to_nat(3u);
v___x_456_ = l_Lean_Syntax_getArg(v_x_442_, v___x_455_);
lean_dec(v_x_442_);
v___x_457_ = l_Lean_Fmt_explicitBindersToGroup(v_bs_447_);
v___x_458_ = lean_mk_empty_array_with_capacity(v___x_446_);
lean_inc_ref(v___x_458_);
v___x_459_ = lean_array_push(v___x_458_, v___x_457_);
v___x_460_ = lean_array_push(v___x_458_, v___x_459_);
v___x_461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_461_, 0, v___x_460_);
v___x_462_ = lean_box(0);
v___x_463_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_463_, 0, v_exTk_452_);
lean_ctor_set(v___x_463_, 1, v___x_461_);
lean_ctor_set(v___x_463_, 2, v___x_462_);
lean_ctor_set(v___x_463_, 3, v___x_462_);
lean_ctor_set(v___x_463_, 4, v_commaTk_454_);
v___x_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_464_, 0, v___x_463_);
lean_ctor_set(v___x_464_, 1, v___x_456_);
v___x_465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
return v___x_465_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1(){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_472_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_473_ = ((lean_object*)(l_Lean_Fmt_fmtExists___closed__1));
v___x_474_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__1));
v___x_475_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExists), 1, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_472_, v___x_473_, v___x_474_, v___x_475_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___boxed(lean_object* v_a_478_){
_start:
{
lean_object* v_res_479_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1();
v_res_479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_479_, 0, _res.v0);
}
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExistsKeyword(lean_object* v_x_483_){
_start:
{
lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_484_ = ((lean_object*)(l_Lean_Fmt_fmtExistsKeyword___closed__1));
lean_inc(v_x_483_);
v___x_485_ = l_Lean_Syntax_isOfKind(v_x_483_, v___x_484_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; 
lean_dec(v_x_483_);
v___x_486_ = lean_box(0);
return v___x_486_;
}
else
{
lean_object* v___x_487_; lean_object* v_bs_488_; lean_object* v___x_489_; uint8_t v___x_490_; 
v___x_487_ = lean_unsigned_to_nat(1u);
v_bs_488_ = l_Lean_Syntax_getArg(v_x_483_, v___x_487_);
v___x_489_ = ((lean_object*)(l_Lean_Fmt_explicitBindersToGroup___closed__1));
lean_inc(v_bs_488_);
v___x_490_ = l_Lean_Syntax_isOfKind(v_bs_488_, v___x_489_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; 
lean_dec(v_bs_488_);
lean_dec(v_x_483_);
v___x_491_ = lean_box(0);
return v___x_491_;
}
else
{
lean_object* v___x_492_; lean_object* v_existsTk_493_; lean_object* v___x_494_; lean_object* v_commaTk_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_492_ = lean_unsigned_to_nat(0u);
v_existsTk_493_ = l_Lean_Syntax_getArg(v_x_483_, v___x_492_);
v___x_494_ = lean_unsigned_to_nat(2u);
v_commaTk_495_ = l_Lean_Syntax_getArg(v_x_483_, v___x_494_);
v___x_496_ = lean_unsigned_to_nat(3u);
v___x_497_ = l_Lean_Syntax_getArg(v_x_483_, v___x_496_);
lean_dec(v_x_483_);
v___x_498_ = l_Lean_Fmt_explicitBindersToGroup(v_bs_488_);
v___x_499_ = lean_mk_empty_array_with_capacity(v___x_487_);
lean_inc_ref(v___x_499_);
v___x_500_ = lean_array_push(v___x_499_, v___x_498_);
v___x_501_ = lean_array_push(v___x_499_, v___x_500_);
v___x_502_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_502_, 0, v___x_501_);
v___x_503_ = lean_box(0);
v___x_504_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_504_, 0, v_existsTk_493_);
lean_ctor_set(v___x_504_, 1, v___x_502_);
lean_ctor_set(v___x_504_, 2, v___x_503_);
lean_ctor_set(v___x_504_, 3, v___x_503_);
lean_ctor_set(v___x_504_, 4, v_commaTk_495_);
v___x_505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_505_, 0, v___x_504_);
lean_ctor_set(v___x_505_, 1, v___x_497_);
v___x_506_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
return v___x_506_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1(){
_start:
{
lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_513_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_514_ = ((lean_object*)(l_Lean_Fmt_fmtExistsKeyword___closed__1));
v___x_515_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__1));
v___x_516_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExistsKeyword), 1, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_513_, v___x_514_, v___x_515_, v___x_516_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___boxed(lean_object* v_a_519_){
_start:
{
lean_object* v_res_520_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1();
v_res_520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_520_, 0, _res.v0);
}
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSigma(lean_object* v_x_524_){
_start:
{
lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_525_ = ((lean_object*)(l_Lean_Fmt_fmtSigma___closed__1));
lean_inc(v_x_524_);
v___x_526_ = l_Lean_Syntax_isOfKind(v_x_524_, v___x_525_);
if (v___x_526_ == 0)
{
lean_object* v___x_527_; 
lean_dec(v_x_524_);
v___x_527_ = lean_box(0);
return v___x_527_;
}
else
{
lean_object* v___x_528_; lean_object* v_bs_529_; lean_object* v___x_530_; uint8_t v___x_531_; 
v___x_528_ = lean_unsigned_to_nat(1u);
v_bs_529_ = l_Lean_Syntax_getArg(v_x_524_, v___x_528_);
v___x_530_ = ((lean_object*)(l_Lean_Fmt_explicitBindersToGroup___closed__1));
lean_inc(v_bs_529_);
v___x_531_ = l_Lean_Syntax_isOfKind(v_bs_529_, v___x_530_);
if (v___x_531_ == 0)
{
lean_object* v___x_532_; 
lean_dec(v_bs_529_);
lean_dec(v_x_524_);
v___x_532_ = lean_box(0);
return v___x_532_;
}
else
{
lean_object* v___x_533_; lean_object* v_sigmaTk_534_; lean_object* v___x_535_; lean_object* v_commaTk_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_533_ = lean_unsigned_to_nat(0u);
v_sigmaTk_534_ = l_Lean_Syntax_getArg(v_x_524_, v___x_533_);
v___x_535_ = lean_unsigned_to_nat(2u);
v_commaTk_536_ = l_Lean_Syntax_getArg(v_x_524_, v___x_535_);
v___x_537_ = lean_unsigned_to_nat(3u);
v___x_538_ = l_Lean_Syntax_getArg(v_x_524_, v___x_537_);
lean_dec(v_x_524_);
v___x_539_ = l_Lean_Fmt_explicitBindersToGroup(v_bs_529_);
v___x_540_ = lean_mk_empty_array_with_capacity(v___x_528_);
lean_inc_ref(v___x_540_);
v___x_541_ = lean_array_push(v___x_540_, v___x_539_);
v___x_542_ = lean_array_push(v___x_540_, v___x_541_);
v___x_543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_543_, 0, v___x_542_);
v___x_544_ = lean_box(0);
v___x_545_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_545_, 0, v_sigmaTk_534_);
lean_ctor_set(v___x_545_, 1, v___x_543_);
lean_ctor_set(v___x_545_, 2, v___x_544_);
lean_ctor_set(v___x_545_, 3, v___x_544_);
lean_ctor_set(v___x_545_, 4, v_commaTk_536_);
v___x_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_546_, 0, v___x_545_);
lean_ctor_set(v___x_546_, 1, v___x_538_);
v___x_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_547_, 0, v___x_546_);
return v___x_547_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1(){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_554_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_555_ = ((lean_object*)(l_Lean_Fmt_fmtSigma___closed__1));
v___x_556_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__1));
v___x_557_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSigma), 1, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_554_, v___x_555_, v___x_556_, v___x_557_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___boxed(lean_object* v_a_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1();
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPSigma(lean_object* v_x_565_){
_start:
{
lean_object* v___x_566_; uint8_t v___x_567_; 
v___x_566_ = ((lean_object*)(l_Lean_Fmt_fmtPSigma___closed__1));
lean_inc(v_x_565_);
v___x_567_ = l_Lean_Syntax_isOfKind(v_x_565_, v___x_566_);
if (v___x_567_ == 0)
{
lean_object* v___x_568_; 
lean_dec(v_x_565_);
v___x_568_ = lean_box(0);
return v___x_568_;
}
else
{
lean_object* v___x_569_; lean_object* v_bs_570_; lean_object* v___x_571_; uint8_t v___x_572_; 
v___x_569_ = lean_unsigned_to_nat(1u);
v_bs_570_ = l_Lean_Syntax_getArg(v_x_565_, v___x_569_);
v___x_571_ = ((lean_object*)(l_Lean_Fmt_explicitBindersToGroup___closed__1));
lean_inc(v_bs_570_);
v___x_572_ = l_Lean_Syntax_isOfKind(v_bs_570_, v___x_571_);
if (v___x_572_ == 0)
{
lean_object* v___x_573_; 
lean_dec(v_bs_570_);
lean_dec(v_x_565_);
v___x_573_ = lean_box(0);
return v___x_573_;
}
else
{
lean_object* v___x_574_; lean_object* v_psigmaTk_575_; lean_object* v___x_576_; lean_object* v_commaTk_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_574_ = lean_unsigned_to_nat(0u);
v_psigmaTk_575_ = l_Lean_Syntax_getArg(v_x_565_, v___x_574_);
v___x_576_ = lean_unsigned_to_nat(2u);
v_commaTk_577_ = l_Lean_Syntax_getArg(v_x_565_, v___x_576_);
v___x_578_ = lean_unsigned_to_nat(3u);
v___x_579_ = l_Lean_Syntax_getArg(v_x_565_, v___x_578_);
lean_dec(v_x_565_);
v___x_580_ = l_Lean_Fmt_explicitBindersToGroup(v_bs_570_);
v___x_581_ = lean_mk_empty_array_with_capacity(v___x_569_);
lean_inc_ref(v___x_581_);
v___x_582_ = lean_array_push(v___x_581_, v___x_580_);
v___x_583_ = lean_array_push(v___x_581_, v___x_582_);
v___x_584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_584_, 0, v___x_583_);
v___x_585_ = lean_box(0);
v___x_586_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_586_, 0, v_psigmaTk_575_);
lean_ctor_set(v___x_586_, 1, v___x_584_);
lean_ctor_set(v___x_586_, 2, v___x_585_);
lean_ctor_set(v___x_586_, 3, v___x_585_);
lean_ctor_set(v___x_586_, 4, v_commaTk_577_);
v___x_587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
lean_ctor_set(v___x_587_, 1, v___x_579_);
v___x_588_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_588_, 0, v___x_587_);
return v___x_588_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1(){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_595_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_596_ = ((lean_object*)(l_Lean_Fmt_fmtPSigma___closed__1));
v___x_597_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__1));
v___x_598_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPSigma), 1, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_595_, v___x_596_, v___x_597_, v___x_598_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___boxed(lean_object* v_a_601_){
_start:
{
lean_object* v_res_602_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1();
v_res_602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_602_, 0, _res.v0);
}
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_603_, lean_object* v_x_604_){
_start:
{
if (!lean_is_scalar(v_x_604_))
{
lean_object* v_key_605_; lean_object* v_value_606_; lean_object* v_tail_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_633_; 
v_key_605_ = lean_ctor_get(v_x_604_, 0);
v_value_606_ = lean_ctor_get(v_x_604_, 1);
v_tail_607_ = lean_ctor_get(v_x_604_, 2);
v_isSharedCheck_633_ = !lean_is_exclusive(v_x_604_);
if (v_isSharedCheck_633_ == 0)
{
v___x_609_ = v_x_604_;
v_isShared_610_ = v_isSharedCheck_633_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_tail_607_);
lean_inc(v_value_606_);
lean_inc(v_key_605_);
lean_dec(v_x_604_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_633_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___x_611_; uint64_t v___y_613_; 
v___x_611_ = lean_array_get_size(v_x_603_);
if (lean_obj_tag(v_key_605_) == 0)
{
uint64_t v___x_631_; 
v___x_631_ = 1723ULL;
v___y_613_ = v___x_631_;
goto v___jp_612_;
}
else
{
uint64_t v_hash_632_; 
v_hash_632_ = lean_ctor_get_uint64(v_key_605_, sizeof(void*)*2);
v___y_613_ = v_hash_632_;
goto v___jp_612_;
}
v___jp_612_:
{
uint64_t v___x_614_; uint64_t v___x_615_; uint64_t v_fold_616_; uint64_t v___x_617_; uint64_t v___x_618_; uint64_t v___x_619_; size_t v___x_620_; size_t v___x_621_; size_t v___x_622_; size_t v___x_623_; size_t v___x_624_; lean_object* v___x_625_; lean_object* v___x_627_; 
v___x_614_ = 32ULL;
v___x_615_ = lean_uint64_shift_right(v___y_613_, v___x_614_);
v_fold_616_ = lean_uint64_xor(v___y_613_, v___x_615_);
v___x_617_ = 16ULL;
v___x_618_ = lean_uint64_shift_right(v_fold_616_, v___x_617_);
v___x_619_ = lean_uint64_xor(v_fold_616_, v___x_618_);
v___x_620_ = lean_uint64_to_usize(v___x_619_);
v___x_621_ = lean_usize_of_nat(v___x_611_);
v___x_622_ = ((size_t)1ULL);
v___x_623_ = lean_usize_sub(v___x_621_, v___x_622_);
v___x_624_ = lean_usize_land(v___x_620_, v___x_623_);
v___x_625_ = lean_array_uget_borrowed(v_x_603_, v___x_624_);
lean_inc(v___x_625_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 2, v___x_625_);
v___x_627_ = v___x_609_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_key_605_);
lean_ctor_set(v_reuseFailAlloc_630_, 1, v_value_606_);
lean_ctor_set(v_reuseFailAlloc_630_, 2, v___x_625_);
v___x_627_ = v_reuseFailAlloc_630_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
lean_object* v___x_628_; 
v___x_628_ = lean_array_uset(v_x_603_, v___x_624_, v___x_627_);
v_x_603_ = v___x_628_;
v_x_604_ = v_tail_607_;
goto _start;
}
}
}
}
else
{
return v_x_603_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2___redArg(lean_object* v_i_634_, lean_object* v_source_635_, lean_object* v_target_636_){
_start:
{
lean_object* v___x_637_; uint8_t v___x_638_; 
v___x_637_ = lean_array_get_size(v_source_635_);
v___x_638_ = lean_nat_dec_lt(v_i_634_, v___x_637_);
if (v___x_638_ == 0)
{
lean_dec_ref(v_source_635_);
lean_dec(v_i_634_);
return v_target_636_;
}
else
{
lean_object* v_xs_639_; lean_object* v_es_640_; lean_object* v___x_641_; lean_object* v_source_642_; lean_object* v_target_643_; lean_object* v___x_644_; lean_object* v___x_645_; 
v_xs_639_ = lean_ensure_exclusive_array(v_source_635_);
v_es_640_ = lean_array_fget_borrowed(v_xs_639_, v_i_634_);
v___x_641_ = lean_box(0);
v_source_642_ = lean_array_fset_exclusive_no_dec(v_xs_639_, v_i_634_, v___x_641_);
v_target_643_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2_spec__3___redArg(v_target_636_, v_es_640_);
v___x_644_ = lean_unsigned_to_nat(1u);
v___x_645_ = lean_nat_add(v_i_634_, v___x_644_);
lean_dec(v_i_634_);
v_i_634_ = v___x_645_;
v_source_635_ = v_source_642_;
v_target_636_ = v_target_643_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1___redArg(lean_object* v_data_647_){
_start:
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v_nbuckets_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
v___x_648_ = lean_array_get_size(v_data_647_);
v___x_649_ = lean_unsigned_to_nat(2u);
v_nbuckets_650_ = lean_nat_mul(v___x_648_, v___x_649_);
v___x_651_ = lean_unsigned_to_nat(0u);
v___x_652_ = lean_box(0);
v___x_653_ = lean_mk_array(v_nbuckets_650_, v___x_652_);
v___x_654_ = lean_array_propagate_mark(v_data_647_, v___x_653_);
v___x_655_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2___redArg(v___x_651_, v_data_647_, v___x_654_);
return v___x_655_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg(lean_object* v_a_656_, lean_object* v_x_657_){
_start:
{
if (!lean_is_scalar(v_x_657_))
{
lean_object* v_key_659_; lean_object* v_tail_660_; uint8_t v___x_661_; 
v_key_659_ = lean_ctor_get(v_x_657_, 0);
v_tail_660_ = lean_ctor_get(v_x_657_, 2);
v___x_661_ = lean_name_eq(v_key_659_, v_a_656_);
if (v___x_661_ == 0)
{
v_x_657_ = v_tail_660_;
goto _start;
}
else
{
return v___x_661_;
}
}
else
{
uint8_t v___x_658_; 
v___x_658_ = 0;
return v___x_658_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg___boxed(lean_object* v_a_663_, lean_object* v_x_664_){
_start:
{
uint8_t v_res_665_; lean_object* v_r_666_; 
v_res_665_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg(v_a_663_, v_x_664_);
lean_dec(v_x_664_);
lean_dec(v_a_663_);
v_r_666_ = lean_box(v_res_665_);
return v_r_666_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(lean_object* v_m_667_, lean_object* v_a_668_, lean_object* v_b_669_){
_start:
{
lean_object* v_size_670_; lean_object* v_buckets_671_; lean_object* v___x_672_; uint64_t v___y_674_; 
v_size_670_ = lean_ctor_get(v_m_667_, 0);
v_buckets_671_ = lean_ctor_get(v_m_667_, 1);
v___x_672_ = lean_array_get_size(v_buckets_671_);
if (lean_obj_tag(v_a_668_) == 0)
{
uint64_t v___x_711_; 
v___x_711_ = 1723ULL;
v___y_674_ = v___x_711_;
goto v___jp_673_;
}
else
{
uint64_t v_hash_712_; 
v_hash_712_ = lean_ctor_get_uint64(v_a_668_, sizeof(void*)*2);
v___y_674_ = v_hash_712_;
goto v___jp_673_;
}
v___jp_673_:
{
uint64_t v___x_675_; uint64_t v___x_676_; uint64_t v_fold_677_; uint64_t v___x_678_; uint64_t v___x_679_; uint64_t v___x_680_; size_t v___x_681_; size_t v___x_682_; size_t v___x_683_; size_t v___x_684_; size_t v___x_685_; lean_object* v_bkt_686_; uint8_t v___x_687_; 
v___x_675_ = 32ULL;
v___x_676_ = lean_uint64_shift_right(v___y_674_, v___x_675_);
v_fold_677_ = lean_uint64_xor(v___y_674_, v___x_676_);
v___x_678_ = 16ULL;
v___x_679_ = lean_uint64_shift_right(v_fold_677_, v___x_678_);
v___x_680_ = lean_uint64_xor(v_fold_677_, v___x_679_);
v___x_681_ = lean_uint64_to_usize(v___x_680_);
v___x_682_ = lean_usize_of_nat(v___x_672_);
v___x_683_ = ((size_t)1ULL);
v___x_684_ = lean_usize_sub(v___x_682_, v___x_683_);
v___x_685_ = lean_usize_land(v___x_681_, v___x_684_);
v_bkt_686_ = lean_array_uget_borrowed(v_buckets_671_, v___x_685_);
v___x_687_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg(v_a_668_, v_bkt_686_);
if (v___x_687_ == 0)
{
lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_708_; 
lean_inc_ref(v_buckets_671_);
lean_inc(v_size_670_);
v_isSharedCheck_708_ = !lean_is_exclusive(v_m_667_);
if (v_isSharedCheck_708_ == 0)
{
lean_object* v_unused_709_; lean_object* v_unused_710_; 
v_unused_709_ = lean_ctor_get(v_m_667_, 1);
lean_dec(v_unused_709_);
v_unused_710_ = lean_ctor_get(v_m_667_, 0);
lean_dec(v_unused_710_);
v___x_689_ = v_m_667_;
v_isShared_690_ = v_isSharedCheck_708_;
goto v_resetjp_688_;
}
else
{
lean_dec(v_m_667_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_708_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_691_; lean_object* v_size_x27_692_; lean_object* v___x_693_; lean_object* v_buckets_x27_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; uint8_t v___x_700_; 
v___x_691_ = lean_unsigned_to_nat(1u);
v_size_x27_692_ = lean_nat_add(v_size_670_, v___x_691_);
lean_dec(v_size_670_);
lean_inc(v_bkt_686_);
v___x_693_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_693_, 0, v_a_668_);
lean_ctor_set(v___x_693_, 1, v_b_669_);
lean_ctor_set(v___x_693_, 2, v_bkt_686_);
v_buckets_x27_694_ = lean_array_uset(v_buckets_671_, v___x_685_, v___x_693_);
v___x_695_ = lean_unsigned_to_nat(4u);
v___x_696_ = lean_nat_mul(v_size_x27_692_, v___x_695_);
v___x_697_ = lean_unsigned_to_nat(3u);
v___x_698_ = lean_nat_div(v___x_696_, v___x_697_);
lean_dec(v___x_696_);
v___x_699_ = lean_array_get_size(v_buckets_x27_694_);
v___x_700_ = lean_nat_dec_le(v___x_698_, v___x_699_);
lean_dec(v___x_698_);
if (v___x_700_ == 0)
{
lean_object* v_val_701_; lean_object* v___x_703_; 
v_val_701_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1___redArg(v_buckets_x27_694_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 1, v_val_701_);
lean_ctor_set(v___x_689_, 0, v_size_x27_692_);
v___x_703_ = v___x_689_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_size_x27_692_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v_val_701_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
else
{
lean_object* v___x_706_; 
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 1, v_buckets_x27_694_);
lean_ctor_set(v___x_689_, 0, v_size_x27_692_);
v___x_706_ = v___x_689_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v_size_x27_692_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_buckets_x27_694_);
v___x_706_ = v_reuseFailAlloc_707_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
return v___x_706_;
}
}
}
}
else
{
lean_dec(v_b_669_);
lean_dec(v_a_668_);
return v_m_667_;
}
}
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes___closed__4(void){
_start:
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_721_ = lean_box(0);
v___x_722_ = lean_unsigned_to_nat(16u);
v___x_723_ = lean_mk_array(v___x_722_, v___x_721_);
return v___x_723_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes___closed__5(void){
_start:
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_724_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__4, &l_Lean_Fmt_fmtTimes___closed__4_once, _init_l_Lean_Fmt_fmtTimes___closed__4);
v___x_725_ = lean_unsigned_to_nat(0u);
v___x_726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_725_);
lean_ctor_set(v___x_726_, 1, v___x_724_);
return v___x_726_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes___closed__6(void){
_start:
{
lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
v___x_727_ = lean_box(0);
v___x_728_ = ((lean_object*)(l_Lean_Fmt_fmtTimes___closed__3));
v___x_729_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__5, &l_Lean_Fmt_fmtTimes___closed__5_once, _init_l_Lean_Fmt_fmtTimes___closed__5);
v___x_730_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(v___x_729_, v___x_728_, v___x_727_);
return v___x_730_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes___closed__7(void){
_start:
{
lean_object* v___x_731_; lean_object* v___x_732_; uint8_t v___x_733_; lean_object* v___x_734_; 
v___x_731_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__6, &l_Lean_Fmt_fmtTimes___closed__6_once, _init_l_Lean_Fmt_fmtTimes___closed__6);
v___x_732_ = ((lean_object*)(l_Lean_Fmt_fmtTimes___closed__1));
v___x_733_ = 0;
v___x_734_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_734_, 0, v___x_732_);
lean_ctor_set(v___x_734_, 1, v___x_731_);
lean_ctor_set_uint8(v___x_734_, sizeof(void*)*2, v___x_733_);
lean_ctor_set_uint8(v___x_734_, sizeof(void*)*2 + 1, v___x_733_);
return v___x_734_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes(void){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__7, &l_Lean_Fmt_fmtTimes___closed__7_once, _init_l_Lean_Fmt_fmtTimes___closed__7);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0(lean_object* v_00_u03b2_736_, lean_object* v_m_737_, lean_object* v_a_738_, lean_object* v_b_739_){
_start:
{
lean_object* v___x_740_; 
v___x_740_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(v_m_737_, v_a_738_, v_b_739_);
return v___x_740_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0(lean_object* v_00_u03b2_741_, lean_object* v_a_742_, lean_object* v_x_743_){
_start:
{
uint8_t v___x_744_; 
v___x_744_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg(v_a_742_, v_x_743_);
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___boxed(lean_object* v_00_u03b2_745_, lean_object* v_a_746_, lean_object* v_x_747_){
_start:
{
uint8_t v_res_748_; lean_object* v_r_749_; 
v_res_748_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0(v_00_u03b2_745_, v_a_746_, v_x_747_);
lean_dec(v_x_747_);
lean_dec(v_a_746_);
v_r_749_ = lean_box(v_res_748_);
return v_r_749_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1(lean_object* v_00_u03b2_750_, lean_object* v_data_751_){
_start:
{
lean_object* v___x_752_; 
v___x_752_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1___redArg(v_data_751_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_753_, lean_object* v_i_754_, lean_object* v_source_755_, lean_object* v_target_756_){
_start:
{
lean_object* v___x_757_; 
v___x_757_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2___redArg(v_i_754_, v_source_755_, v_target_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_758_, lean_object* v_x_759_, lean_object* v_x_760_){
_start:
{
lean_object* v___x_761_; 
v___x_761_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2_spec__3___redArg(v_x_759_, v_x_760_);
return v___x_761_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1(){
_start:
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; 
v___x_771_ = l_Lean_Fmt_infixFmtAttribute;
v___x_772_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__1));
v___x_773_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__3));
v___x_774_ = l_Lean_Fmt_fmtTimes;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_771_, v___x_772_, v___x_773_, v___x_774_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___boxed(lean_object* v_a_777_){
_start:
{
lean_object* v_res_778_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1();
v_res_778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_778_, 0, _res.v0);
}
return v_res_778_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSigmaTimes___closed__2(void){
_start:
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_784_ = lean_box(0);
v___x_785_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__1));
v___x_786_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__5, &l_Lean_Fmt_fmtTimes___closed__5_once, _init_l_Lean_Fmt_fmtTimes___closed__5);
v___x_787_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(v___x_786_, v___x_785_, v___x_784_);
return v___x_787_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSigmaTimes___closed__3(void){
_start:
{
lean_object* v___x_788_; lean_object* v___x_789_; uint8_t v___x_790_; lean_object* v___x_791_; 
v___x_788_ = lean_obj_once(&l_Lean_Fmt_fmtSigmaTimes___closed__2, &l_Lean_Fmt_fmtSigmaTimes___closed__2_once, _init_l_Lean_Fmt_fmtSigmaTimes___closed__2);
v___x_789_ = ((lean_object*)(l_Lean_Fmt_fmtSigmaTimes___closed__1));
v___x_790_ = 0;
v___x_791_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_791_, 0, v___x_789_);
lean_ctor_set(v___x_791_, 1, v___x_788_);
lean_ctor_set_uint8(v___x_791_, sizeof(void*)*2, v___x_790_);
lean_ctor_set_uint8(v___x_791_, sizeof(void*)*2 + 1, v___x_790_);
return v___x_791_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSigmaTimes(void){
_start:
{
lean_object* v___x_792_; 
v___x_792_ = lean_obj_once(&l_Lean_Fmt_fmtSigmaTimes___closed__3, &l_Lean_Fmt_fmtSigmaTimes___closed__3_once, _init_l_Lean_Fmt_fmtSigmaTimes___closed__3);
return v___x_792_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1(){
_start:
{
lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; 
v___x_799_ = l_Lean_Fmt_infixFmtAttribute;
v___x_800_ = ((lean_object*)(l_Lean_Fmt_fmtTimes___closed__3));
v___x_801_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__1));
v___x_802_ = l_Lean_Fmt_fmtSigmaTimes;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_799_, v___x_800_, v___x_801_, v___x_802_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___boxed(lean_object* v_a_805_){
_start:
{
lean_object* v_res_806_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1();
v_res_806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_806_, 0, _res.v0);
}
return v_res_806_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes_x27___closed__2(void){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; 
v___x_810_ = lean_box(0);
v___x_811_ = ((lean_object*)(l_Lean_Fmt_fmtTimes_x27___closed__1));
v___x_812_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__5, &l_Lean_Fmt_fmtTimes___closed__5_once, _init_l_Lean_Fmt_fmtTimes___closed__5);
v___x_813_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(v___x_812_, v___x_811_, v___x_810_);
return v___x_813_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes_x27___closed__3(void){
_start:
{
lean_object* v___x_814_; lean_object* v___x_815_; uint8_t v___x_816_; lean_object* v___x_817_; 
v___x_814_ = lean_obj_once(&l_Lean_Fmt_fmtTimes_x27___closed__2, &l_Lean_Fmt_fmtTimes_x27___closed__2_once, _init_l_Lean_Fmt_fmtTimes_x27___closed__2);
v___x_815_ = ((lean_object*)(l_Lean_Fmt_fmtTimes___closed__1));
v___x_816_ = 0;
v___x_817_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_817_, 0, v___x_815_);
lean_ctor_set(v___x_817_, 1, v___x_814_);
lean_ctor_set_uint8(v___x_817_, sizeof(void*)*2, v___x_816_);
lean_ctor_set_uint8(v___x_817_, sizeof(void*)*2 + 1, v___x_816_);
return v___x_817_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes_x27(void){
_start:
{
lean_object* v___x_818_; 
v___x_818_ = lean_obj_once(&l_Lean_Fmt_fmtTimes_x27___closed__3, &l_Lean_Fmt_fmtTimes_x27___closed__3_once, _init_l_Lean_Fmt_fmtTimes_x27___closed__3);
return v___x_818_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1(){
_start:
{
lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_828_ = l_Lean_Fmt_infixFmtAttribute;
v___x_829_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__1));
v___x_830_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__3));
v___x_831_ = l_Lean_Fmt_fmtTimes_x27;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_828_, v___x_829_, v___x_830_, v___x_831_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___boxed(lean_object* v_a_834_){
_start:
{
lean_object* v_res_835_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1();
v_res_835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_835_, 0, _res.v0);
}
return v_res_835_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPSigmaTimes___closed__0(void){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
v___x_836_ = lean_box(0);
v___x_837_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__1));
v___x_838_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__5, &l_Lean_Fmt_fmtTimes___closed__5_once, _init_l_Lean_Fmt_fmtTimes___closed__5);
v___x_839_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(v___x_838_, v___x_837_, v___x_836_);
return v___x_839_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPSigmaTimes___closed__1(void){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; uint8_t v___x_842_; lean_object* v___x_843_; 
v___x_840_ = lean_obj_once(&l_Lean_Fmt_fmtPSigmaTimes___closed__0, &l_Lean_Fmt_fmtPSigmaTimes___closed__0_once, _init_l_Lean_Fmt_fmtPSigmaTimes___closed__0);
v___x_841_ = ((lean_object*)(l_Lean_Fmt_fmtSigmaTimes___closed__1));
v___x_842_ = 0;
v___x_843_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_843_, 0, v___x_841_);
lean_ctor_set(v___x_843_, 1, v___x_840_);
lean_ctor_set_uint8(v___x_843_, sizeof(void*)*2, v___x_842_);
lean_ctor_set_uint8(v___x_843_, sizeof(void*)*2 + 1, v___x_842_);
return v___x_843_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPSigmaTimes(void){
_start:
{
lean_object* v___x_844_; 
v___x_844_ = lean_obj_once(&l_Lean_Fmt_fmtPSigmaTimes___closed__1, &l_Lean_Fmt_fmtPSigmaTimes___closed__1_once, _init_l_Lean_Fmt_fmtPSigmaTimes___closed__1);
return v___x_844_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1(){
_start:
{
lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_851_ = l_Lean_Fmt_infixFmtAttribute;
v___x_852_ = ((lean_object*)(l_Lean_Fmt_fmtTimes_x27___closed__1));
v___x_853_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__1));
v___x_854_ = l_Lean_Fmt_fmtPSigmaTimes;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_851_, v___x_852_, v___x_853_, v___x_854_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___boxed(lean_object* v_a_857_){
_start:
{
lean_object* v_res_858_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1();
v_res_858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_858_, 0, _res.v0);
}
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSetNotation(lean_object* v_x_862_, lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
lean_object* v___x_865_; uint8_t v___x_866_; 
v___x_865_ = ((lean_object*)(l_Lean_Fmt_fmtSetNotation___closed__1));
lean_inc(v_x_862_);
v___x_866_ = l_Lean_Syntax_isOfKind(v_x_862_, v___x_865_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; lean_object* v___x_868_; 
lean_dec(v_x_862_);
v___x_867_ = l_Lean_Fmt_Error_partialFormatter;
v___x_868_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_868_, 0, v___x_867_);
lean_ctor_set(v___x_868_, 1, v_a_864_);
return v___x_868_;
}
else
{
lean_object* v___x_869_; lean_object* v_lbTk_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v_rbTk_874_; lean_object* v_elems_875_; lean_object* v___x_876_; 
v___x_869_ = lean_unsigned_to_nat(0u);
v_lbTk_870_ = l_Lean_Syntax_getArg(v_x_862_, v___x_869_);
v___x_871_ = lean_unsigned_to_nat(1u);
v___x_872_ = l_Lean_Syntax_getArg(v_x_862_, v___x_871_);
v___x_873_ = lean_unsigned_to_nat(2u);
v_rbTk_874_ = l_Lean_Syntax_getArg(v_x_862_, v___x_873_);
lean_dec(v_x_862_);
v_elems_875_ = l_Lean_Syntax_getArgs(v___x_872_);
lean_dec(v___x_872_);
v___x_876_ = l_Lean_Fmt_fmtArrayLit___redArg(v_lbTk_870_, v_elems_875_, v_rbTk_874_, v_a_863_, v_a_864_);
lean_dec_ref(v_elems_875_);
return v___x_876_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSetNotation___boxed(lean_object* v_x_877_, lean_object* v_a_878_, lean_object* v_a_879_){
_start:
{
lean_object* v_res_880_; 
v_res_880_ = l_Lean_Fmt_fmtSetNotation(v_x_877_, v_a_878_, v_a_879_);
lean_dec_ref(v_a_878_);
return v_res_880_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1(){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_887_ = l_Lean_Fmt_fmtAttribute;
v___x_888_ = ((lean_object*)(l_Lean_Fmt_fmtSetNotation___closed__1));
v___x_889_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__1));
v___x_890_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSetNotation___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_887_, v___x_888_, v___x_889_, v___x_890_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___boxed(lean_object* v_a_893_){
_start:
{
lean_object* v_res_894_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1();
v_res_894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_894_, 0, _res.v0);
}
return v_res_894_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtUnifConstraint___closed__2(void){
_start:
{
lean_object* v___x_899_; lean_object* v___x_900_; uint8_t v___x_901_; uint8_t v___x_902_; lean_object* v___x_903_; 
v___x_899_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__5, &l_Lean_Fmt_fmtTimes___closed__5_once, _init_l_Lean_Fmt_fmtTimes___closed__5);
v___x_900_ = ((lean_object*)(l_Lean_Fmt_fmtUnifConstraint___closed__1));
v___x_901_ = 0;
v___x_902_ = 1;
v___x_903_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_903_, 0, v___x_900_);
lean_ctor_set(v___x_903_, 1, v___x_899_);
lean_ctor_set_uint8(v___x_903_, sizeof(void*)*2, v___x_902_);
lean_ctor_set_uint8(v___x_903_, sizeof(void*)*2 + 1, v___x_901_);
return v___x_903_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtUnifConstraint(void){
_start:
{
lean_object* v___x_904_; 
v___x_904_ = lean_obj_once(&l_Lean_Fmt_fmtUnifConstraint___closed__2, &l_Lean_Fmt_fmtUnifConstraint___closed__2_once, _init_l_Lean_Fmt_fmtUnifConstraint___closed__2);
return v___x_904_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1(){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_915_ = l_Lean_Fmt_infixFmtAttribute;
v___x_916_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1));
v___x_917_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__3));
v___x_918_ = l_Lean_Fmt_fmtUnifConstraint;
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_915_, v___x_916_, v___x_917_, v___x_918_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___boxed(lean_object* v_a_921_){
_start:
{
lean_object* v_res_922_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1();
v_res_922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_922_, 0, _res.v0);
}
return v_res_922_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4(size_t v_sz_923_, size_t v_i_924_, lean_object* v_bs_925_){
_start:
{
uint8_t v___x_926_; 
v___x_926_ = lean_usize_dec_lt(v_i_924_, v_sz_923_);
if (v___x_926_ == 0)
{
return v_bs_925_;
}
else
{
lean_object* v_v_927_; lean_object* v___x_928_; lean_object* v_bs_x27_929_; size_t v___x_930_; size_t v___x_931_; lean_object* v___x_932_; 
v_v_927_ = lean_array_uget(v_bs_925_, v_i_924_);
v___x_928_ = lean_unsigned_to_nat(0u);
v_bs_x27_929_ = lean_array_uset(v_bs_925_, v_i_924_, v___x_928_);
v___x_930_ = ((size_t)1ULL);
v___x_931_ = lean_usize_add(v_i_924_, v___x_930_);
v___x_932_ = lean_array_uset(v_bs_x27_929_, v_i_924_, v_v_927_);
v_i_924_ = v___x_931_;
v_bs_925_ = v___x_932_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4___boxed(lean_object* v_sz_934_, lean_object* v_i_935_, lean_object* v_bs_936_){
_start:
{
size_t v_sz_boxed_937_; size_t v_i_boxed_938_; lean_object* v_res_939_; 
v_sz_boxed_937_ = lean_unbox_usize(v_sz_934_);
lean_dec(v_sz_934_);
v_i_boxed_938_ = lean_unbox_usize(v_i_935_);
lean_dec(v_i_935_);
v_res_939_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4(v_sz_boxed_937_, v_i_boxed_938_, v_bs_936_);
return v_res_939_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2(size_t v_sz_940_, size_t v_i_941_, lean_object* v_bs_942_){
_start:
{
uint8_t v___x_943_; 
v___x_943_ = lean_usize_dec_lt(v_i_941_, v_sz_940_);
if (v___x_943_ == 0)
{
return v_bs_942_;
}
else
{
lean_object* v_v_944_; lean_object* v_fst_945_; lean_object* v___x_946_; lean_object* v_bs_x27_947_; size_t v___x_948_; size_t v___x_949_; lean_object* v___x_950_; 
v_v_944_ = lean_array_uget_borrowed(v_bs_942_, v_i_941_);
v_fst_945_ = lean_ctor_get(v_v_944_, 0);
lean_inc(v_fst_945_);
v___x_946_ = lean_unsigned_to_nat(0u);
v_bs_x27_947_ = lean_array_uset(v_bs_942_, v_i_941_, v___x_946_);
v___x_948_ = ((size_t)1ULL);
v___x_949_ = lean_usize_add(v_i_941_, v___x_948_);
v___x_950_ = lean_array_uset(v_bs_x27_947_, v_i_941_, v_fst_945_);
v_i_941_ = v___x_949_;
v_bs_942_ = v___x_950_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2___boxed(lean_object* v_sz_952_, lean_object* v_i_953_, lean_object* v_bs_954_){
_start:
{
size_t v_sz_boxed_955_; size_t v_i_boxed_956_; lean_object* v_res_957_; 
v_sz_boxed_955_ = lean_unbox_usize(v_sz_952_);
lean_dec(v_sz_952_);
v_i_boxed_956_ = lean_unbox_usize(v_i_953_);
lean_dec(v_i_953_);
v_res_957_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2(v_sz_boxed_955_, v_i_boxed_956_, v_bs_954_);
return v_res_957_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1(size_t v_sz_958_, size_t v_i_959_, lean_object* v_bs_960_){
_start:
{
uint8_t v___x_961_; 
v___x_961_ = lean_usize_dec_lt(v_i_959_, v_sz_958_);
if (v___x_961_ == 0)
{
return v_bs_960_;
}
else
{
lean_object* v_v_962_; lean_object* v_snd_963_; lean_object* v___x_964_; lean_object* v_bs_x27_965_; size_t v___x_966_; size_t v___x_967_; lean_object* v___x_968_; 
v_v_962_ = lean_array_uget_borrowed(v_bs_960_, v_i_959_);
v_snd_963_ = lean_ctor_get(v_v_962_, 1);
lean_inc(v_snd_963_);
v___x_964_ = lean_unsigned_to_nat(0u);
v_bs_x27_965_ = lean_array_uset(v_bs_960_, v_i_959_, v___x_964_);
v___x_966_ = ((size_t)1ULL);
v___x_967_ = lean_usize_add(v_i_959_, v___x_966_);
v___x_968_ = lean_array_uset(v_bs_x27_965_, v_i_959_, v_snd_963_);
v_i_959_ = v___x_967_;
v_bs_960_ = v___x_968_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1___boxed(lean_object* v_sz_970_, lean_object* v_i_971_, lean_object* v_bs_972_){
_start:
{
size_t v_sz_boxed_973_; size_t v_i_boxed_974_; lean_object* v_res_975_; 
v_sz_boxed_973_ = lean_unbox_usize(v_sz_970_);
lean_dec(v_sz_970_);
v_i_boxed_974_ = lean_unbox_usize(v_i_971_);
lean_dec(v_i_971_);
v_res_975_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1(v_sz_boxed_973_, v_i_boxed_974_, v_bs_972_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0(size_t v_sz_980_, size_t v_i_981_, lean_object* v_bs_982_){
_start:
{
uint8_t v___x_983_; 
v___x_983_ = lean_usize_dec_lt(v_i_981_, v_sz_980_);
if (v___x_983_ == 0)
{
lean_object* v___x_984_; 
v___x_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_984_, 0, v_bs_982_);
return v___x_984_;
}
else
{
lean_object* v_v_985_; lean_object* v___x_986_; uint8_t v___x_987_; 
v_v_985_ = lean_array_uget(v_bs_982_, v_i_981_);
v___x_986_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__1));
lean_inc(v_v_985_);
v___x_987_ = l_Lean_Syntax_isOfKind(v_v_985_, v___x_986_);
if (v___x_987_ == 0)
{
lean_object* v___x_988_; 
lean_dec(v_v_985_);
lean_dec_ref(v_bs_982_);
v___x_988_ = lean_box(0);
return v___x_988_;
}
else
{
lean_object* v___x_989_; lean_object* v_constraints_990_; lean_object* v___x_991_; uint8_t v___x_992_; 
v___x_989_ = lean_unsigned_to_nat(0u);
v_constraints_990_ = l_Lean_Syntax_getArg(v_v_985_, v___x_989_);
v___x_991_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1));
lean_inc(v_constraints_990_);
v___x_992_ = l_Lean_Syntax_isOfKind(v_constraints_990_, v___x_991_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; 
lean_dec(v_constraints_990_);
lean_dec(v_v_985_);
lean_dec_ref(v_bs_982_);
v___x_993_ = lean_box(0);
return v___x_993_;
}
else
{
lean_object* v___x_994_; lean_object* v_bs_x27_995_; lean_object* v_commaTks_997_; lean_object* v___x_1003_; uint8_t v___x_1004_; 
v___x_994_ = lean_unsigned_to_nat(1u);
v_bs_x27_995_ = lean_array_uset(v_bs_982_, v_i_981_, v___x_989_);
v___x_1003_ = l_Lean_Syntax_getArg(v_v_985_, v___x_994_);
lean_dec(v_v_985_);
v___x_1004_ = l_Lean_Syntax_isNone(v___x_1003_);
if (v___x_1004_ == 0)
{
uint8_t v___x_1005_; 
lean_inc(v___x_1003_);
v___x_1005_ = l_Lean_Syntax_matchesNull(v___x_1003_, v___x_994_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; 
lean_dec(v___x_1003_);
lean_dec_ref(v_bs_x27_995_);
lean_dec(v_constraints_990_);
v___x_1006_ = lean_box(0);
return v___x_1006_;
}
else
{
lean_object* v_commaTks_1007_; lean_object* v___x_1008_; 
v_commaTks_1007_ = l_Lean_Syntax_getArg(v___x_1003_, v___x_989_);
lean_dec(v___x_1003_);
v___x_1008_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1008_, 0, v_commaTks_1007_);
v_commaTks_997_ = v___x_1008_;
goto v___jp_996_;
}
}
else
{
lean_object* v___x_1009_; 
lean_dec(v___x_1003_);
v___x_1009_ = lean_box(0);
v_commaTks_997_ = v___x_1009_;
goto v___jp_996_;
}
v___jp_996_:
{
lean_object* v___x_998_; size_t v___x_999_; size_t v___x_1000_; lean_object* v___x_1001_; 
v___x_998_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_998_, 0, v_constraints_990_);
lean_ctor_set(v___x_998_, 1, v_commaTks_997_);
v___x_999_ = ((size_t)1ULL);
v___x_1000_ = lean_usize_add(v_i_981_, v___x_999_);
v___x_1001_ = lean_array_uset(v_bs_x27_995_, v_i_981_, v___x_998_);
v_i_981_ = v___x_1000_;
v_bs_982_ = v___x_1001_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___boxed(lean_object* v_sz_1010_, lean_object* v_i_1011_, lean_object* v_bs_1012_){
_start:
{
size_t v_sz_boxed_1013_; size_t v_i_boxed_1014_; lean_object* v_res_1015_; 
v_sz_boxed_1013_ = lean_unbox_usize(v_sz_1010_);
lean_dec(v_sz_1010_);
v_i_boxed_1014_ = lean_unbox_usize(v_i_1011_);
lean_dec(v_i_1011_);
v_res_1015_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0(v_sz_boxed_1013_, v_i_boxed_1014_, v_bs_1012_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3(size_t v_sz_1016_, size_t v_i_1017_, lean_object* v_bs_1018_){
_start:
{
uint8_t v___x_1019_; 
v___x_1019_ = lean_usize_dec_lt(v_i_1017_, v_sz_1016_);
if (v___x_1019_ == 0)
{
return v_bs_1018_;
}
else
{
lean_object* v_v_1020_; lean_object* v___x_1021_; lean_object* v_bs_x27_1022_; size_t v___x_1023_; size_t v___x_1024_; lean_object* v___x_1025_; 
v_v_1020_ = lean_array_uget(v_bs_1018_, v_i_1017_);
v___x_1021_ = lean_unsigned_to_nat(0u);
v_bs_x27_1022_ = lean_array_uset(v_bs_1018_, v_i_1017_, v___x_1021_);
v___x_1023_ = ((size_t)1ULL);
v___x_1024_ = lean_usize_add(v_i_1017_, v___x_1023_);
v___x_1025_ = lean_array_uset(v_bs_x27_1022_, v_i_1017_, v_v_1020_);
v_i_1017_ = v___x_1024_;
v_bs_1018_ = v___x_1025_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3___boxed(lean_object* v_sz_1027_, lean_object* v_i_1028_, lean_object* v_bs_1029_){
_start:
{
size_t v_sz_boxed_1030_; size_t v_i_boxed_1031_; lean_object* v_res_1032_; 
v_sz_boxed_1030_ = lean_unbox_usize(v_sz_1027_);
lean_dec(v_sz_1027_);
v_i_boxed_1031_ = lean_unbox_usize(v_i_1028_);
lean_dec(v_i_1028_);
v_res_1032_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3(v_sz_boxed_1030_, v_i_boxed_1031_, v_bs_1029_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnifHint(lean_object* v_x_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_){
_start:
{
lean_object* v___x_1059_; uint8_t v___x_1060_; lean_object* v___y_1062_; lean_object* v___y_1063_; lean_object* v___y_1064_; lean_object* v___y_1065_; lean_object* v___y_1066_; lean_object* v___y_1067_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; lean_object* v___y_1072_; lean_object* v___y_1073_; size_t v___y_1074_; lean_object* v___y_1075_; lean_object* v___y_1128_; lean_object* v___y_1129_; lean_object* v___y_1130_; lean_object* v___y_1131_; lean_object* v___y_1132_; lean_object* v___y_1133_; lean_object* v___y_1134_; lean_object* v___y_1135_; lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v___y_1138_; size_t v___y_1139_; lean_object* v___y_1140_; lean_object* v___y_1141_; lean_object* v___y_1158_; lean_object* v___y_1159_; lean_object* v___y_1160_; lean_object* v___y_1161_; lean_object* v_declId_x3f_1162_; lean_object* v___y_1163_; lean_object* v___y_1164_; 
v___x_1059_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__1));
lean_inc(v_x_1056_);
v___x_1060_ = l_Lean_Syntax_isOfKind(v_x_1056_, v___x_1059_);
if (v___x_1060_ == 0)
{
lean_object* v___x_1198_; lean_object* v___x_1199_; 
lean_dec(v_x_1056_);
v___x_1198_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1199_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1199_, 0, v___x_1198_);
lean_ctor_set(v___x_1199_, 1, v_a_1058_);
return v___x_1199_;
}
else
{
lean_object* v___x_1200_; lean_object* v_docComment_x3f_1202_; lean_object* v___y_1203_; lean_object* v___y_1204_; lean_object* v___x_1226_; uint8_t v___x_1227_; 
v___x_1200_ = lean_unsigned_to_nat(0u);
v___x_1226_ = l_Lean_Syntax_getArg(v_x_1056_, v___x_1200_);
v___x_1227_ = l_Lean_Syntax_isNone(v___x_1226_);
if (v___x_1227_ == 0)
{
lean_object* v___x_1228_; uint8_t v___x_1229_; 
v___x_1228_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1226_);
v___x_1229_ = l_Lean_Syntax_matchesNull(v___x_1226_, v___x_1228_);
if (v___x_1229_ == 0)
{
lean_object* v___x_1230_; lean_object* v___x_1231_; 
lean_dec(v___x_1226_);
lean_dec(v_x_1056_);
v___x_1230_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1231_, 0, v___x_1230_);
lean_ctor_set(v___x_1231_, 1, v_a_1058_);
return v___x_1231_;
}
else
{
lean_object* v_docComment_x3f_1232_; lean_object* v___x_1233_; uint8_t v___x_1234_; 
v_docComment_x3f_1232_ = l_Lean_Syntax_getArg(v___x_1226_, v___x_1200_);
lean_dec(v___x_1226_);
v___x_1233_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__11));
lean_inc(v_docComment_x3f_1232_);
v___x_1234_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1232_, v___x_1233_);
if (v___x_1234_ == 0)
{
lean_object* v___x_1235_; lean_object* v___x_1236_; 
lean_dec(v_docComment_x3f_1232_);
lean_dec(v_x_1056_);
v___x_1235_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1235_);
lean_ctor_set(v___x_1236_, 1, v_a_1058_);
return v___x_1236_;
}
else
{
lean_object* v___x_1237_; 
v___x_1237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1237_, 0, v_docComment_x3f_1232_);
v_docComment_x3f_1202_ = v___x_1237_;
v___y_1203_ = v_a_1057_;
v___y_1204_ = v_a_1058_;
goto v___jp_1201_;
}
}
}
else
{
lean_object* v___x_1238_; 
lean_dec(v___x_1226_);
v___x_1238_ = lean_box(0);
v_docComment_x3f_1202_ = v___x_1238_;
v___y_1203_ = v_a_1057_;
v___y_1204_ = v_a_1058_;
goto v___jp_1201_;
}
v___jp_1201_:
{
lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; uint8_t v___x_1208_; 
v___x_1205_ = lean_unsigned_to_nat(1u);
v___x_1206_ = l_Lean_Syntax_getArg(v_x_1056_, v___x_1205_);
v___x_1207_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__6));
lean_inc(v___x_1206_);
v___x_1208_ = l_Lean_Syntax_isOfKind(v___x_1206_, v___x_1207_);
if (v___x_1208_ == 0)
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
lean_dec(v___x_1206_);
lean_dec(v_docComment_x3f_1202_);
lean_dec(v_x_1056_);
v___x_1209_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
lean_ctor_set(v___x_1210_, 1, v___y_1204_);
return v___x_1210_;
}
else
{
lean_object* v___x_1211_; lean_object* v_unifHintTk_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; uint8_t v___x_1215_; 
v___x_1211_ = lean_unsigned_to_nat(2u);
v_unifHintTk_1212_ = l_Lean_Syntax_getArg(v_x_1056_, v___x_1211_);
v___x_1213_ = lean_unsigned_to_nat(3u);
v___x_1214_ = l_Lean_Syntax_getArg(v_x_1056_, v___x_1213_);
v___x_1215_ = l_Lean_Syntax_isNone(v___x_1214_);
if (v___x_1215_ == 0)
{
uint8_t v___x_1216_; 
lean_inc(v___x_1214_);
v___x_1216_ = l_Lean_Syntax_matchesNull(v___x_1214_, v___x_1205_);
if (v___x_1216_ == 0)
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
lean_dec(v___x_1214_);
lean_dec(v_unifHintTk_1212_);
lean_dec(v___x_1206_);
lean_dec(v_docComment_x3f_1202_);
lean_dec(v_x_1056_);
v___x_1217_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1218_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1217_);
lean_ctor_set(v___x_1218_, 1, v___y_1204_);
return v___x_1218_;
}
else
{
lean_object* v_declId_x3f_1219_; lean_object* v___x_1220_; uint8_t v___x_1221_; 
v_declId_x3f_1219_ = l_Lean_Syntax_getArg(v___x_1214_, v___x_1200_);
lean_dec(v___x_1214_);
v___x_1220_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__8));
lean_inc(v_declId_x3f_1219_);
v___x_1221_ = l_Lean_Syntax_isOfKind(v_declId_x3f_1219_, v___x_1220_);
if (v___x_1221_ == 0)
{
lean_object* v___x_1222_; lean_object* v___x_1223_; 
lean_dec(v_declId_x3f_1219_);
lean_dec(v_unifHintTk_1212_);
lean_dec(v___x_1206_);
lean_dec(v_docComment_x3f_1202_);
lean_dec(v_x_1056_);
v___x_1222_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1223_, 0, v___x_1222_);
lean_ctor_set(v___x_1223_, 1, v___y_1204_);
return v___x_1223_;
}
else
{
lean_object* v___x_1224_; 
v___x_1224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1224_, 0, v_declId_x3f_1219_);
v___y_1158_ = v___x_1211_;
v___y_1159_ = v_docComment_x3f_1202_;
v___y_1160_ = v___x_1206_;
v___y_1161_ = v_unifHintTk_1212_;
v_declId_x3f_1162_ = v___x_1224_;
v___y_1163_ = v___y_1203_;
v___y_1164_ = v___y_1204_;
goto v___jp_1157_;
}
}
}
else
{
lean_object* v___x_1225_; 
lean_dec(v___x_1214_);
v___x_1225_ = lean_box(0);
v___y_1158_ = v___x_1211_;
v___y_1159_ = v_docComment_x3f_1202_;
v___y_1160_ = v___x_1206_;
v___y_1161_ = v_unifHintTk_1212_;
v_declId_x3f_1162_ = v___x_1225_;
v___y_1163_ = v___y_1203_;
v___y_1164_ = v___y_1204_;
goto v___jp_1157_;
}
}
}
}
v___jp_1061_:
{
size_t v_sz_1076_; lean_object* v___x_1077_; size_t v_sz_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v_sz_1076_ = lean_array_size(v___y_1070_);
v___x_1077_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3(v_sz_1076_, v___y_1074_, v___y_1070_);
v_sz_1078_ = lean_array_size(v___x_1077_);
v___x_1079_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4(v_sz_1078_, v___y_1074_, v___x_1077_);
lean_inc_n(v___y_1066_, 2);
v___x_1080_ = l_Lean_Fmt_fmtDeclarationSignature(v___y_1072_, v___y_1066_, v___y_1075_, v___x_1079_, v___y_1066_, v___y_1066_, v___y_1064_, v___y_1071_);
if (lean_ptr_tag(v___x_1080_) == 0)
{
lean_object* v_a_1081_; lean_object* v_a_1082_; lean_object* v___x_1083_; 
v_a_1081_ = lean_ctor_get(v___x_1080_, 0);
lean_inc(v_a_1081_);
v_a_1082_ = lean_ctor_get(v___x_1080_, 1);
lean_inc(v_a_1082_);
lean_dec_ref_known(v___x_1080_, 2);
v___x_1083_ = l_Lean_Fmt_fmt(v___y_1065_, v___y_1064_, v_a_1082_);
if (lean_ptr_tag(v___x_1083_) == 0)
{
lean_object* v_a_1084_; lean_object* v_a_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_a_1084_ = lean_ctor_get(v___x_1083_, 0);
lean_inc(v_a_1084_);
v_a_1085_ = lean_ctor_get(v___x_1083_, 1);
lean_inc(v_a_1085_);
lean_dec_ref_known(v___x_1083_, 2);
v___x_1086_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___redArg(v___y_1067_, v___y_1073_);
lean_dec_ref(v___y_1073_);
lean_dec_ref(v___y_1067_);
v___x_1087_ = l_Lean_Fmt_fmtTSepArray___redArg(v___x_1086_, v___y_1064_, v_a_1085_);
if (lean_ptr_tag(v___x_1087_) == 0)
{
lean_object* v_a_1088_; lean_object* v_a_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v_a_1088_ = lean_ctor_get(v___x_1087_, 0);
lean_inc(v_a_1088_);
v_a_1089_ = lean_ctor_get(v___x_1087_, 1);
lean_inc(v_a_1089_);
lean_dec_ref_known(v___x_1087_, 2);
v___x_1090_ = l_Lean_Syntax_getArg(v_x_1056_, v___y_1062_);
lean_dec(v_x_1056_);
v___x_1091_ = l_Lean_Fmt_fmtAtomic(v___x_1090_, v___y_1064_, v_a_1089_);
if (lean_ptr_tag(v___x_1091_) == 0)
{
lean_object* v_a_1092_; lean_object* v_a_1093_; lean_object* v___x_1094_; 
v_a_1092_ = lean_ctor_get(v___x_1091_, 0);
lean_inc(v_a_1092_);
v_a_1093_ = lean_ctor_get(v___x_1091_, 1);
lean_inc(v_a_1093_);
lean_dec_ref_known(v___x_1091_, 2);
v___x_1094_ = l_Lean_Fmt_fmt(v___y_1069_, v___y_1064_, v_a_1093_);
if (lean_ptr_tag(v___x_1094_) == 0)
{
lean_object* v_a_1095_; lean_object* v_a_1096_; lean_object* v___x_1098_; uint8_t v_isShared_1099_; uint8_t v_isSharedCheck_1117_; 
v_a_1095_ = lean_ctor_get(v___x_1094_, 0);
v_a_1096_ = lean_ctor_get(v___x_1094_, 1);
v_isSharedCheck_1117_ = !lean_is_exclusive(v___x_1094_);
if (v_isSharedCheck_1117_ == 0)
{
v___x_1098_ = v___x_1094_;
v_isShared_1099_ = v_isSharedCheck_1117_;
goto v_resetjp_1097_;
}
else
{
lean_inc(v_a_1096_);
lean_inc(v_a_1095_);
lean_dec(v___x_1094_);
v___x_1098_ = lean_box(0);
v_isShared_1099_ = v_isSharedCheck_1117_;
goto v_resetjp_1097_;
}
v_resetjp_1097_:
{
lean_object* v___x_1100_; uint8_t v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1115_; 
v___x_1100_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__2));
v___x_1101_ = 0;
v___x_1102_ = l_Lean_Fmt_Layouts_sepLines(v___x_1100_, v_a_1088_, v___x_1101_);
lean_dec(v_a_1088_);
v___x_1103_ = lean_unsigned_to_nat(3u);
v___x_1104_ = lean_mk_empty_array_with_capacity(v___x_1103_);
v___x_1105_ = lean_array_push(v___x_1104_, v___x_1102_);
v___x_1106_ = lean_array_push(v___x_1105_, v_a_1092_);
v___x_1107_ = lean_array_push(v___x_1106_, v_a_1095_);
v___x_1108_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_1107_, v___x_1060_);
lean_dec_ref(v___x_1107_);
v___x_1109_ = l_Lean_Fmt_Layouts_whereDeclaration(v_a_1081_, v_a_1084_, v___x_1108_);
v___x_1110_ = lean_mk_empty_array_with_capacity(v___y_1063_);
v___x_1111_ = lean_array_push(v___x_1110_, v___y_1068_);
v___x_1112_ = lean_array_push(v___x_1111_, v___x_1109_);
v___x_1113_ = l_Lean_Fmt_Layouts_lines(v___x_1112_);
lean_dec_ref(v___x_1112_);
if (v_isShared_1099_ == 0)
{
lean_ctor_set(v___x_1098_, 0, v___x_1113_);
v___x_1115_ = v___x_1098_;
goto v_reusejp_1114_;
}
else
{
lean_object* v_reuseFailAlloc_1116_; 
v_reuseFailAlloc_1116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1116_, 0, v___x_1113_);
lean_ctor_set(v_reuseFailAlloc_1116_, 1, v_a_1096_);
v___x_1115_ = v_reuseFailAlloc_1116_;
goto v_reusejp_1114_;
}
v_reusejp_1114_:
{
return v___x_1115_;
}
}
}
else
{
lean_dec(v_a_1092_);
lean_dec(v_a_1088_);
lean_dec(v_a_1084_);
lean_dec(v_a_1081_);
lean_dec_ref(v___y_1068_);
return v___x_1094_;
}
}
else
{
lean_dec(v_a_1088_);
lean_dec(v_a_1084_);
lean_dec(v_a_1081_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
return v___x_1091_;
}
}
else
{
lean_object* v_a_1118_; lean_object* v_a_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1126_; 
lean_dec(v_a_1084_);
lean_dec(v_a_1081_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec(v_x_1056_);
v_a_1118_ = lean_ctor_get(v___x_1087_, 0);
v_a_1119_ = lean_ctor_get(v___x_1087_, 1);
v_isSharedCheck_1126_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1121_ = v___x_1087_;
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_a_1119_);
lean_inc(v_a_1118_);
lean_dec(v___x_1087_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1124_; 
if (v_isShared_1122_ == 0)
{
v___x_1124_ = v___x_1121_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_a_1118_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_a_1119_);
v___x_1124_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
return v___x_1124_;
}
}
}
}
else
{
lean_dec(v_a_1081_);
lean_dec_ref(v___y_1073_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v_x_1056_);
return v___x_1083_;
}
}
else
{
lean_dec_ref(v___y_1073_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1065_);
lean_dec(v_x_1056_);
return v___x_1080_;
}
}
v___jp_1127_:
{
lean_object* v___x_1142_; 
v___x_1142_ = l_Lean_Fmt_fmt_x3f(v___y_1141_, v___y_1130_, v___y_1135_);
if (lean_ptr_tag(v___x_1142_) == 0)
{
lean_object* v_a_1143_; lean_object* v_a_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; 
v_a_1143_ = lean_ctor_get(v___x_1142_, 0);
lean_inc(v_a_1143_);
v_a_1144_ = lean_ctor_get(v___x_1142_, 1);
lean_inc(v_a_1144_);
lean_dec_ref_known(v___x_1142_, 2);
v___x_1145_ = lean_mk_empty_array_with_capacity(v___y_1129_);
v___x_1146_ = lean_array_push(v___x_1145_, v___y_1133_);
v___x_1147_ = lean_array_push(v___x_1146_, v___y_1140_);
v___x_1148_ = lean_box(0);
if (!lean_is_scalar(v___y_1137_))
{
lean_object* v_val_1149_; lean_object* v___x_1151_; uint8_t v_isShared_1152_; uint8_t v_isSharedCheck_1156_; 
v_val_1149_ = lean_ctor_get(v___y_1137_, 0);
v_isSharedCheck_1156_ = !lean_is_exclusive(v___y_1137_);
if (v_isSharedCheck_1156_ == 0)
{
v___x_1151_ = v___y_1137_;
v_isShared_1152_ = v_isSharedCheck_1156_;
goto v_resetjp_1150_;
}
else
{
lean_inc(v_val_1149_);
lean_dec(v___y_1137_);
v___x_1151_ = lean_box(0);
v_isShared_1152_ = v_isSharedCheck_1156_;
goto v_resetjp_1150_;
}
v_resetjp_1150_:
{
lean_object* v___x_1154_; 
if (v_isShared_1152_ == 0)
{
v___x_1154_ = v___x_1151_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_val_1149_);
v___x_1154_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
v___y_1062_ = v___y_1128_;
v___y_1063_ = v___y_1129_;
v___y_1064_ = v___y_1130_;
v___y_1065_ = v___y_1131_;
v___y_1066_ = v___x_1148_;
v___y_1067_ = v___y_1132_;
v___y_1068_ = v_a_1143_;
v___y_1069_ = v___y_1134_;
v___y_1070_ = v___y_1136_;
v___y_1071_ = v_a_1144_;
v___y_1072_ = v___x_1147_;
v___y_1073_ = v___y_1138_;
v___y_1074_ = v___y_1139_;
v___y_1075_ = v___x_1154_;
goto v___jp_1061_;
}
}
}
else
{
v___y_1062_ = v___y_1128_;
v___y_1063_ = v___y_1129_;
v___y_1064_ = v___y_1130_;
v___y_1065_ = v___y_1131_;
v___y_1066_ = v___x_1148_;
v___y_1067_ = v___y_1132_;
v___y_1068_ = v_a_1143_;
v___y_1069_ = v___y_1134_;
v___y_1070_ = v___y_1136_;
v___y_1071_ = v_a_1144_;
v___y_1072_ = v___x_1147_;
v___y_1073_ = v___y_1138_;
v___y_1074_ = v___y_1139_;
v___y_1075_ = v___x_1148_;
goto v___jp_1061_;
}
}
else
{
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1138_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
lean_dec(v___y_1134_);
lean_dec(v___y_1133_);
lean_dec_ref(v___y_1132_);
lean_dec(v___y_1131_);
lean_dec(v_x_1056_);
return v___x_1142_;
}
}
v___jp_1157_:
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; size_t v_sz_1168_; size_t v___x_1169_; lean_object* v___x_1170_; 
v___x_1165_ = lean_unsigned_to_nat(6u);
v___x_1166_ = l_Lean_Syntax_getArg(v_x_1056_, v___x_1165_);
v___x_1167_ = l_Lean_Syntax_getArgs(v___x_1166_);
lean_dec(v___x_1166_);
v_sz_1168_ = lean_array_size(v___x_1167_);
v___x_1169_ = ((size_t)0ULL);
v___x_1170_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0(v_sz_1168_, v___x_1169_, v___x_1167_);
if (!lean_is_scalar(v___x_1170_))
{
lean_object* v_val_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; uint8_t v___x_1177_; 
v_val_1173_ = lean_ctor_get(v___x_1170_, 0);
lean_inc(v_val_1173_);
lean_dec_ref_known(v___x_1170_, 1);
v___x_1174_ = lean_unsigned_to_nat(8u);
v___x_1175_ = l_Lean_Syntax_getArg(v_x_1056_, v___x_1174_);
v___x_1176_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1));
lean_inc(v___x_1175_);
v___x_1177_ = l_Lean_Syntax_isOfKind(v___x_1175_, v___x_1176_);
if (v___x_1177_ == 0)
{
lean_object* v___x_1178_; lean_object* v___x_1179_; 
lean_dec(v___x_1175_);
lean_dec(v_val_1173_);
lean_dec(v_declId_x3f_1162_);
lean_dec(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec(v___y_1159_);
lean_dec(v_x_1056_);
v___x_1178_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1179_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
lean_ctor_set(v___x_1179_, 1, v___y_1164_);
return v___x_1179_;
}
else
{
size_t v_sz_1180_; lean_object* v_commaTks_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v_whereTk_1185_; lean_object* v_constraints_1186_; lean_object* v___x_1187_; lean_object* v_binders_1188_; 
v_sz_1180_ = lean_array_size(v_val_1173_);
lean_inc(v_val_1173_);
v_commaTks_1181_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1(v_sz_1180_, v___x_1169_, v_val_1173_);
v___x_1182_ = lean_unsigned_to_nat(4u);
v___x_1183_ = l_Lean_Syntax_getArg(v_x_1056_, v___x_1182_);
v___x_1184_ = lean_unsigned_to_nat(5u);
v_whereTk_1185_ = l_Lean_Syntax_getArg(v_x_1056_, v___x_1184_);
v_constraints_1186_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2(v_sz_1180_, v___x_1169_, v_val_1173_);
v___x_1187_ = lean_unsigned_to_nat(7u);
v_binders_1188_ = l_Lean_Syntax_getArgs(v___x_1183_);
lean_dec(v___x_1183_);
if (!lean_is_scalar(v___y_1159_))
{
lean_object* v_val_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1197_; 
v_val_1190_ = lean_ctor_get(v___y_1159_, 0);
v_isSharedCheck_1197_ = !lean_is_exclusive(v___y_1159_);
if (v_isSharedCheck_1197_ == 0)
{
v___x_1192_ = v___y_1159_;
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_val_1190_);
lean_dec(v___y_1159_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1197_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1195_; 
if (v_isShared_1193_ == 0)
{
v___x_1195_ = v___x_1192_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v_val_1190_);
v___x_1195_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
v___y_1128_ = v___x_1187_;
v___y_1129_ = v___y_1158_;
v___y_1130_ = v___y_1163_;
v___y_1131_ = v_whereTk_1185_;
v___y_1132_ = v_constraints_1186_;
v___y_1133_ = v___y_1160_;
v___y_1134_ = v___x_1175_;
v___y_1135_ = v___y_1164_;
v___y_1136_ = v_binders_1188_;
v___y_1137_ = v_declId_x3f_1162_;
v___y_1138_ = v_commaTks_1181_;
v___y_1139_ = v___x_1169_;
v___y_1140_ = v___y_1161_;
v___y_1141_ = v___x_1195_;
goto v___jp_1127_;
}
}
}
else
{
lean_object* v___x_1189_; 
v___x_1189_ = lean_box(0);
v___y_1128_ = v___x_1187_;
v___y_1129_ = v___y_1158_;
v___y_1130_ = v___y_1163_;
v___y_1131_ = v_whereTk_1185_;
v___y_1132_ = v_constraints_1186_;
v___y_1133_ = v___y_1160_;
v___y_1134_ = v___x_1175_;
v___y_1135_ = v___y_1164_;
v___y_1136_ = v_binders_1188_;
v___y_1137_ = v_declId_x3f_1162_;
v___y_1138_ = v_commaTks_1181_;
v___y_1139_ = v___x_1169_;
v___y_1140_ = v___y_1161_;
v___y_1141_ = v___x_1189_;
goto v___jp_1127_;
}
}
}
else
{
lean_object* v___x_1171_; lean_object* v___x_1172_; 
lean_dec(v_declId_x3f_1162_);
lean_dec(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec(v___y_1159_);
lean_dec(v_x_1056_);
v___x_1171_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1171_);
lean_ctor_set(v___x_1172_, 1, v___y_1164_);
return v___x_1172_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnifHint___boxed(lean_object* v_x_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_){
_start:
{
lean_object* v_res_1242_; 
v_res_1242_ = l_Lean_Fmt_fmtUnifHint(v_x_1239_, v_a_1240_, v_a_1241_);
lean_dec_ref(v_a_1240_);
return v_res_1242_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1(){
_start:
{
lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1249_ = l_Lean_Fmt_fmtAttribute;
v___x_1250_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__1));
v___x_1251_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__1));
v___x_1252_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtUnifHint___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1249_, v___x_1250_, v___x_1251_, v___x_1252_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___boxed(lean_object* v_a_1255_){
_start:
{
lean_object* v_res_1256_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1();
v_res_1256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1256_, 0, _res.v0);
}
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0(size_t v_sz_1260_, size_t v_i_1261_, lean_object* v_bs_1262_){
_start:
{
uint8_t v___x_1263_; 
v___x_1263_ = lean_usize_dec_lt(v_i_1261_, v_sz_1260_);
if (v___x_1263_ == 0)
{
lean_object* v___x_1264_; 
v___x_1264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1264_, 0, v_bs_1262_);
return v___x_1264_;
}
else
{
lean_object* v_v_1265_; lean_object* v___x_1266_; uint8_t v___x_1267_; 
v_v_1265_ = lean_array_uget(v_bs_1262_, v_i_1261_);
v___x_1266_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__1));
lean_inc(v_v_1265_);
v___x_1267_ = l_Lean_Syntax_isOfKind(v_v_1265_, v___x_1266_);
if (v___x_1267_ == 0)
{
lean_object* v___x_1268_; 
lean_dec(v_v_1265_);
lean_dec_ref(v_bs_1262_);
v___x_1268_ = lean_box(0);
return v___x_1268_;
}
else
{
lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v_bs_x27_1271_; lean_object* v_parents_1272_; lean_object* v_commaTks_1274_; lean_object* v___x_1280_; uint8_t v___x_1281_; 
v___x_1269_ = lean_unsigned_to_nat(0u);
v___x_1270_ = lean_unsigned_to_nat(1u);
v_bs_x27_1271_ = lean_array_uset(v_bs_1262_, v_i_1261_, v___x_1269_);
v_parents_1272_ = l_Lean_Syntax_getArg(v_v_1265_, v___x_1269_);
v___x_1280_ = l_Lean_Syntax_getArg(v_v_1265_, v___x_1270_);
lean_dec(v_v_1265_);
v___x_1281_ = l_Lean_Syntax_isNone(v___x_1280_);
if (v___x_1281_ == 0)
{
uint8_t v___x_1282_; 
lean_inc(v___x_1280_);
v___x_1282_ = l_Lean_Syntax_matchesNull(v___x_1280_, v___x_1270_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1283_; 
lean_dec(v___x_1280_);
lean_dec(v_parents_1272_);
lean_dec_ref(v_bs_x27_1271_);
v___x_1283_ = lean_box(0);
return v___x_1283_;
}
else
{
lean_object* v_commaTks_1284_; lean_object* v___x_1285_; 
v_commaTks_1284_ = l_Lean_Syntax_getArg(v___x_1280_, v___x_1269_);
lean_dec(v___x_1280_);
v___x_1285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1285_, 0, v_commaTks_1284_);
v_commaTks_1274_ = v___x_1285_;
goto v___jp_1273_;
}
}
else
{
lean_object* v___x_1286_; 
lean_dec(v___x_1280_);
v___x_1286_ = lean_box(0);
v_commaTks_1274_ = v___x_1286_;
goto v___jp_1273_;
}
v___jp_1273_:
{
lean_object* v___x_1275_; size_t v___x_1276_; size_t v___x_1277_; lean_object* v___x_1278_; 
v___x_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1275_, 0, v_parents_1272_);
lean_ctor_set(v___x_1275_, 1, v_commaTks_1274_);
v___x_1276_ = ((size_t)1ULL);
v___x_1277_ = lean_usize_add(v_i_1261_, v___x_1276_);
v___x_1278_ = lean_array_uset(v_bs_x27_1271_, v_i_1261_, v___x_1275_);
v_i_1261_ = v___x_1277_;
v_bs_1262_ = v___x_1278_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___boxed(lean_object* v_sz_1287_, lean_object* v_i_1288_, lean_object* v_bs_1289_){
_start:
{
size_t v_sz_boxed_1290_; size_t v_i_boxed_1291_; lean_object* v_res_1292_; 
v_sz_boxed_1290_ = lean_unbox_usize(v_sz_1287_);
lean_dec(v_sz_1287_);
v_i_boxed_1291_ = lean_unbox_usize(v_i_1288_);
lean_dec(v_i_1288_);
v_res_1292_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0(v_sz_boxed_1290_, v_i_boxed_1291_, v_bs_1289_);
return v_res_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtClassAbbrev(lean_object* v_x_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_){
_start:
{
lean_object* v___x_1314_; uint8_t v___x_1315_; 
v___x_1314_ = ((lean_object*)(l_Lean_Fmt_fmtClassAbbrev___closed__1));
lean_inc(v_x_1311_);
v___x_1315_ = l_Lean_Syntax_isOfKind(v_x_1311_, v___x_1314_);
if (v___x_1315_ == 0)
{
lean_object* v___x_1316_; lean_object* v___x_1317_; 
lean_dec(v_x_1311_);
v___x_1316_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1317_, 0, v___x_1316_);
lean_ctor_set(v___x_1317_, 1, v_a_1313_);
return v___x_1317_;
}
else
{
lean_object* v___x_1318_; lean_object* v_mods_1319_; lean_object* v___y_1321_; lean_object* v___y_1322_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; lean_object* v___y_1327_; lean_object* v___y_1328_; lean_object* v___y_1329_; lean_object* v___y_1330_; lean_object* v___y_1331_; lean_object* v___x_1356_; uint8_t v___x_1357_; 
v___x_1318_ = lean_unsigned_to_nat(0u);
v_mods_1319_ = l_Lean_Syntax_getArg(v_x_1311_, v___x_1318_);
v___x_1356_ = ((lean_object*)(l_Lean_Fmt_fmtClassAbbrev___closed__3));
lean_inc(v_mods_1319_);
v___x_1357_ = l_Lean_Syntax_isOfKind(v_mods_1319_, v___x_1356_);
if (v___x_1357_ == 0)
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
lean_dec(v_mods_1319_);
lean_dec(v_x_1311_);
v___x_1358_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1358_);
lean_ctor_set(v___x_1359_, 1, v_a_1313_);
return v___x_1359_;
}
else
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; uint8_t v___x_1363_; 
v___x_1360_ = lean_unsigned_to_nat(3u);
v___x_1361_ = l_Lean_Syntax_getArg(v_x_1311_, v___x_1360_);
v___x_1362_ = ((lean_object*)(l_Lean_Fmt_fmtClassAbbrev___closed__5));
lean_inc(v___x_1361_);
v___x_1363_ = l_Lean_Syntax_isOfKind(v___x_1361_, v___x_1362_);
if (v___x_1363_ == 0)
{
lean_object* v___x_1364_; lean_object* v___x_1365_; 
lean_dec(v___x_1361_);
lean_dec(v_mods_1319_);
lean_dec(v_x_1311_);
v___x_1364_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1365_, 0, v___x_1364_);
lean_ctor_set(v___x_1365_, 1, v_a_1313_);
return v___x_1365_;
}
else
{
lean_object* v___x_1366_; lean_object* v_classTk_1367_; lean_object* v___x_1368_; lean_object* v_abbrevTk_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v_typeAscriptionTk_x3f_1373_; lean_object* v_type_x3f_1374_; lean_object* v___y_1375_; lean_object* v___y_1376_; lean_object* v___x_1415_; lean_object* v___x_1416_; uint8_t v___x_1417_; 
v___x_1366_ = lean_unsigned_to_nat(1u);
v_classTk_1367_ = l_Lean_Syntax_getArg(v_x_1311_, v___x_1366_);
v___x_1368_ = lean_unsigned_to_nat(2u);
v_abbrevTk_1369_ = l_Lean_Syntax_getArg(v_x_1311_, v___x_1368_);
v___x_1370_ = lean_unsigned_to_nat(4u);
v___x_1371_ = l_Lean_Syntax_getArg(v_x_1311_, v___x_1370_);
v___x_1415_ = lean_unsigned_to_nat(5u);
v___x_1416_ = l_Lean_Syntax_getArg(v_x_1311_, v___x_1415_);
v___x_1417_ = l_Lean_Syntax_isNone(v___x_1416_);
if (v___x_1417_ == 0)
{
uint8_t v___x_1418_; 
lean_inc(v___x_1416_);
v___x_1418_ = l_Lean_Syntax_matchesNull(v___x_1416_, v___x_1368_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; lean_object* v___x_1420_; 
lean_dec(v___x_1416_);
lean_dec(v___x_1371_);
lean_dec(v_abbrevTk_1369_);
lean_dec(v_classTk_1367_);
lean_dec(v___x_1361_);
lean_dec(v_mods_1319_);
lean_dec(v_x_1311_);
v___x_1419_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1420_, 0, v___x_1419_);
lean_ctor_set(v___x_1420_, 1, v_a_1313_);
return v___x_1420_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_1421_; lean_object* v_type_x3f_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
v_typeAscriptionTk_x3f_1421_ = l_Lean_Syntax_getArg(v___x_1416_, v___x_1318_);
v_type_x3f_1422_ = l_Lean_Syntax_getArg(v___x_1416_, v___x_1366_);
lean_dec(v___x_1416_);
v___x_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1423_, 0, v_typeAscriptionTk_x3f_1421_);
v___x_1424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1424_, 0, v_type_x3f_1422_);
v_typeAscriptionTk_x3f_1373_ = v___x_1423_;
v_type_x3f_1374_ = v___x_1424_;
v___y_1375_ = v_a_1312_;
v___y_1376_ = v_a_1313_;
goto v___jp_1372_;
}
}
else
{
lean_object* v___x_1425_; 
lean_dec(v___x_1416_);
v___x_1425_ = lean_box(0);
v_typeAscriptionTk_x3f_1373_ = v___x_1425_;
v_type_x3f_1374_ = v___x_1425_;
v___y_1375_ = v_a_1312_;
v___y_1376_ = v_a_1313_;
goto v___jp_1372_;
}
v___jp_1372_:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; size_t v_sz_1380_; size_t v___x_1381_; lean_object* v___x_1382_; 
v___x_1377_ = lean_unsigned_to_nat(7u);
v___x_1378_ = l_Lean_Syntax_getArg(v_x_1311_, v___x_1377_);
v___x_1379_ = l_Lean_Syntax_getArgs(v___x_1378_);
lean_dec(v___x_1378_);
v_sz_1380_ = lean_array_size(v___x_1379_);
v___x_1381_ = ((size_t)0ULL);
v___x_1382_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0(v_sz_1380_, v___x_1381_, v___x_1379_);
if (!lean_is_scalar(v___x_1382_))
{
lean_object* v_val_1385_; lean_object* v___x_1387_; uint8_t v_isShared_1388_; uint8_t v_isSharedCheck_1414_; 
v_val_1385_ = lean_ctor_get(v___x_1382_, 0);
v_isSharedCheck_1414_ = !lean_is_exclusive(v___x_1382_);
if (v_isSharedCheck_1414_ == 0)
{
v___x_1387_ = v___x_1382_;
v_isShared_1388_ = v_isSharedCheck_1414_;
goto v_resetjp_1386_;
}
else
{
lean_inc(v_val_1385_);
lean_dec(v___x_1382_);
v___x_1387_ = lean_box(0);
v_isShared_1388_ = v_isSharedCheck_1414_;
goto v_resetjp_1386_;
}
v_resetjp_1386_:
{
lean_object* v___x_1389_; lean_object* v_colonEqTk_1390_; size_t v_sz_1391_; lean_object* v_commaTks_1392_; lean_object* v_parents_1393_; lean_object* v_binders_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1400_; 
v___x_1389_ = lean_unsigned_to_nat(6u);
v_colonEqTk_1390_ = l_Lean_Syntax_getArg(v_x_1311_, v___x_1389_);
lean_dec(v_x_1311_);
v_sz_1391_ = lean_array_size(v_val_1385_);
lean_inc(v_val_1385_);
v_commaTks_1392_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1(v_sz_1391_, v___x_1381_, v_val_1385_);
v_parents_1393_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2(v_sz_1391_, v___x_1381_, v_val_1385_);
v_binders_1394_ = l_Lean_Syntax_getArgs(v___x_1371_);
lean_dec(v___x_1371_);
v___x_1395_ = lean_mk_empty_array_with_capacity(v___x_1368_);
v___x_1396_ = lean_array_push(v___x_1395_, v_classTk_1367_);
v___x_1397_ = lean_array_push(v___x_1396_, v_abbrevTk_1369_);
v___x_1398_ = lean_box(0);
if (v_isShared_1388_ == 0)
{
lean_ctor_set(v___x_1387_, 0, v___x_1361_);
v___x_1400_ = v___x_1387_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v___x_1361_);
v___x_1400_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
size_t v_sz_1401_; lean_object* v___x_1402_; size_t v_sz_1403_; lean_object* v___x_1404_; 
v_sz_1401_ = lean_array_size(v_binders_1394_);
v___x_1402_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3(v_sz_1401_, v___x_1381_, v_binders_1394_);
v_sz_1403_ = lean_array_size(v___x_1402_);
v___x_1404_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4(v_sz_1403_, v___x_1381_, v___x_1402_);
if (!lean_is_scalar(v_type_x3f_1374_))
{
lean_object* v_val_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1412_; 
v_val_1405_ = lean_ctor_get(v_type_x3f_1374_, 0);
v_isSharedCheck_1412_ = !lean_is_exclusive(v_type_x3f_1374_);
if (v_isSharedCheck_1412_ == 0)
{
v___x_1407_ = v_type_x3f_1374_;
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_val_1405_);
lean_dec(v_type_x3f_1374_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1410_; 
if (v_isShared_1408_ == 0)
{
v___x_1410_ = v___x_1407_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v_val_1405_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
v___y_1321_ = v___x_1398_;
v___y_1322_ = v_typeAscriptionTk_x3f_1373_;
v___y_1323_ = v_commaTks_1392_;
v___y_1324_ = v_parents_1393_;
v___y_1325_ = v___x_1404_;
v___y_1326_ = v_colonEqTk_1390_;
v___y_1327_ = v___x_1397_;
v___y_1328_ = v___y_1376_;
v___y_1329_ = v___x_1400_;
v___y_1330_ = v___y_1375_;
v___y_1331_ = v___x_1410_;
goto v___jp_1320_;
}
}
}
else
{
v___y_1321_ = v___x_1398_;
v___y_1322_ = v_typeAscriptionTk_x3f_1373_;
v___y_1323_ = v_commaTks_1392_;
v___y_1324_ = v_parents_1393_;
v___y_1325_ = v___x_1404_;
v___y_1326_ = v_colonEqTk_1390_;
v___y_1327_ = v___x_1397_;
v___y_1328_ = v___y_1376_;
v___y_1329_ = v___x_1400_;
v___y_1330_ = v___y_1375_;
v___y_1331_ = v___x_1398_;
goto v___jp_1320_;
}
}
}
}
else
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
lean_dec(v_type_x3f_1374_);
lean_dec(v_typeAscriptionTk_x3f_1373_);
lean_dec(v___x_1371_);
lean_dec(v_abbrevTk_1369_);
lean_dec(v_classTk_1367_);
lean_dec(v___x_1361_);
lean_dec(v_mods_1319_);
lean_dec(v_x_1311_);
v___x_1383_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1384_, 0, v___x_1383_);
lean_ctor_set(v___x_1384_, 1, v___y_1376_);
return v___x_1384_;
}
}
}
}
v___jp_1320_:
{
lean_object* v___x_1332_; 
v___x_1332_ = l_Lean_Fmt_fmtDeclarationSignature(v___y_1327_, v___y_1321_, v___y_1329_, v___y_1325_, v___y_1322_, v___y_1331_, v___y_1330_, v___y_1328_);
if (lean_ptr_tag(v___x_1332_) == 0)
{
lean_object* v_a_1333_; lean_object* v_a_1334_; lean_object* v___x_1335_; 
v_a_1333_ = lean_ctor_get(v___x_1332_, 0);
lean_inc(v_a_1333_);
v_a_1334_ = lean_ctor_get(v___x_1332_, 1);
lean_inc(v_a_1334_);
lean_dec_ref_known(v___x_1332_, 2);
v___x_1335_ = l_Lean_Fmt_fmt(v___y_1326_, v___y_1330_, v_a_1334_);
if (lean_ptr_tag(v___x_1335_) == 0)
{
lean_object* v_a_1336_; lean_object* v_a_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; 
v_a_1336_ = lean_ctor_get(v___x_1335_, 0);
lean_inc(v_a_1336_);
v_a_1337_ = lean_ctor_get(v___x_1335_, 1);
lean_inc(v_a_1337_);
lean_dec_ref_known(v___x_1335_, 2);
v___x_1338_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___redArg(v___y_1324_, v___y_1323_);
lean_dec_ref(v___y_1323_);
lean_dec_ref(v___y_1324_);
v___x_1339_ = l_Lean_Fmt_fmtTSepArray___redArg(v___x_1338_, v___y_1330_, v_a_1337_);
if (lean_ptr_tag(v___x_1339_) == 0)
{
lean_object* v_a_1340_; lean_object* v_a_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; uint8_t v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; 
v_a_1340_ = lean_ctor_get(v___x_1339_, 0);
lean_inc(v_a_1340_);
v_a_1341_ = lean_ctor_get(v___x_1339_, 1);
lean_inc(v_a_1341_);
lean_dec_ref_known(v___x_1339_, 2);
v___x_1342_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__2));
v___x_1343_ = l_Lean_Fmt_Layouts_sepFill(v___x_1342_, v_a_1340_);
lean_dec(v_a_1340_);
v___x_1344_ = 0;
v___x_1345_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1333_, v_a_1336_, v___x_1343_, v___x_1344_);
v___x_1346_ = l_Lean_Fmt_fmtDeclWithDeclModifiers(v_mods_1319_, v___x_1345_, v___y_1330_, v_a_1341_);
return v___x_1346_;
}
else
{
lean_object* v_a_1347_; lean_object* v_a_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1355_; 
lean_dec(v_a_1336_);
lean_dec(v_a_1333_);
lean_dec(v_mods_1319_);
v_a_1347_ = lean_ctor_get(v___x_1339_, 0);
v_a_1348_ = lean_ctor_get(v___x_1339_, 1);
v_isSharedCheck_1355_ = !lean_is_exclusive(v___x_1339_);
if (v_isSharedCheck_1355_ == 0)
{
v___x_1350_ = v___x_1339_;
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_a_1348_);
lean_inc(v_a_1347_);
lean_dec(v___x_1339_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1355_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1353_; 
if (v_isShared_1351_ == 0)
{
v___x_1353_ = v___x_1350_;
goto v_reusejp_1352_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_a_1347_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_a_1348_);
v___x_1353_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1352_;
}
v_reusejp_1352_:
{
return v___x_1353_;
}
}
}
}
else
{
lean_dec(v_a_1333_);
lean_dec_ref(v___y_1324_);
lean_dec_ref(v___y_1323_);
lean_dec(v_mods_1319_);
return v___x_1335_;
}
}
else
{
lean_dec(v___y_1326_);
lean_dec_ref(v___y_1324_);
lean_dec_ref(v___y_1323_);
lean_dec(v_mods_1319_);
return v___x_1332_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtClassAbbrev___boxed(lean_object* v_x_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_){
_start:
{
lean_object* v_res_1429_; 
v_res_1429_ = l_Lean_Fmt_fmtClassAbbrev(v_x_1426_, v_a_1427_, v_a_1428_);
lean_dec_ref(v_a_1427_);
return v_res_1429_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1(){
_start:
{
lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1436_ = l_Lean_Fmt_fmtAttribute;
v___x_1437_ = ((lean_object*)(l_Lean_Fmt_fmtClassAbbrev___closed__1));
v___x_1438_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__1));
v___x_1439_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtClassAbbrev___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1436_, v___x_1437_, v___x_1438_, v___x_1439_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___boxed(lean_object* v_a_1442_){
_start:
{
lean_object* v_res_1443_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1();
v_res_1443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1443_, 0, _res.v0);
}
return v_res_1443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFunext(lean_object* v_x_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_){
_start:
{
lean_object* v___x_1450_; uint8_t v___x_1451_; 
v___x_1450_ = ((lean_object*)(l_Lean_Fmt_fmtFunext___closed__1));
lean_inc(v_x_1447_);
v___x_1451_ = l_Lean_Syntax_isOfKind(v_x_1447_, v___x_1450_);
if (v___x_1451_ == 0)
{
lean_object* v___x_1452_; lean_object* v___x_1453_; 
lean_dec(v_x_1447_);
v___x_1452_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1453_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1453_, 0, v___x_1452_);
lean_ctor_set(v___x_1453_, 1, v_a_1449_);
return v___x_1453_;
}
else
{
lean_object* v___x_1454_; lean_object* v_funextTk_1455_; lean_object* v___x_1456_; 
v___x_1454_ = lean_unsigned_to_nat(0u);
v_funextTk_1455_ = l_Lean_Syntax_getArg(v_x_1447_, v___x_1454_);
v___x_1456_ = l_Lean_Fmt_fmt(v_funextTk_1455_, v_a_1448_, v_a_1449_);
if (lean_ptr_tag(v___x_1456_) == 0)
{
lean_object* v_a_1457_; lean_object* v_a_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v_args_1461_; lean_object* v___x_1462_; 
v_a_1457_ = lean_ctor_get(v___x_1456_, 0);
lean_inc(v_a_1457_);
v_a_1458_ = lean_ctor_get(v___x_1456_, 1);
lean_inc(v_a_1458_);
lean_dec_ref_known(v___x_1456_, 2);
v___x_1459_ = lean_unsigned_to_nat(1u);
v___x_1460_ = l_Lean_Syntax_getArg(v_x_1447_, v___x_1459_);
lean_dec(v_x_1447_);
v_args_1461_ = l_Lean_Syntax_getArgs(v___x_1460_);
lean_dec(v___x_1460_);
v___x_1462_ = l_Lean_Fmt_fmtArray___redArg(v_args_1461_, v_a_1448_, v_a_1458_);
if (lean_ptr_tag(v___x_1462_) == 0)
{
lean_object* v_a_1463_; lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1477_; 
v_a_1463_ = lean_ctor_get(v___x_1462_, 0);
v_a_1464_ = lean_ctor_get(v___x_1462_, 1);
v_isSharedCheck_1477_ = !lean_is_exclusive(v___x_1462_);
if (v_isSharedCheck_1477_ == 0)
{
v___x_1466_ = v___x_1462_;
v_isShared_1467_ = v_isSharedCheck_1477_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_inc(v_a_1463_);
lean_dec(v___x_1462_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1477_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; uint8_t v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1475_; 
v___x_1468_ = lean_mk_empty_array_with_capacity(v___x_1459_);
v___x_1469_ = lean_array_push(v___x_1468_, v_a_1457_);
v___x_1470_ = l_Array_append___redArg(v___x_1469_, v_a_1463_);
lean_dec(v_a_1463_);
v___x_1471_ = 0;
v___x_1472_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1472_, 0, v___x_1451_);
lean_ctor_set_uint8(v___x_1472_, 1, v___x_1471_);
lean_ctor_set_uint8(v___x_1472_, 2, v___x_1451_);
lean_ctor_set_uint8(v___x_1472_, 3, v___x_1471_);
v___x_1473_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1470_, v___x_1472_);
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 0, v___x_1473_);
v___x_1475_ = v___x_1466_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1473_);
lean_ctor_set(v_reuseFailAlloc_1476_, 1, v_a_1464_);
v___x_1475_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
return v___x_1475_;
}
}
}
else
{
lean_object* v_a_1478_; lean_object* v_a_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1486_; 
lean_dec(v_a_1457_);
v_a_1478_ = lean_ctor_get(v___x_1462_, 0);
v_a_1479_ = lean_ctor_get(v___x_1462_, 1);
v_isSharedCheck_1486_ = !lean_is_exclusive(v___x_1462_);
if (v_isSharedCheck_1486_ == 0)
{
v___x_1481_ = v___x_1462_;
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_a_1479_);
lean_inc(v_a_1478_);
lean_dec(v___x_1462_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1486_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1484_; 
if (v_isShared_1482_ == 0)
{
v___x_1484_ = v___x_1481_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1485_; 
v_reuseFailAlloc_1485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1485_, 0, v_a_1478_);
lean_ctor_set(v_reuseFailAlloc_1485_, 1, v_a_1479_);
v___x_1484_ = v_reuseFailAlloc_1485_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
return v___x_1484_;
}
}
}
}
else
{
lean_dec(v_x_1447_);
return v___x_1456_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFunext___boxed(lean_object* v_x_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_){
_start:
{
lean_object* v_res_1490_; 
v_res_1490_ = l_Lean_Fmt_fmtFunext(v_x_1487_, v_a_1488_, v_a_1489_);
lean_dec_ref(v_a_1488_);
return v_res_1490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1(){
_start:
{
lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1497_ = l_Lean_Fmt_fmtAttribute;
v___x_1498_ = ((lean_object*)(l_Lean_Fmt_fmtFunext___closed__1));
v___x_1499_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__1));
v___x_1500_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtFunext___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1497_, v___x_1498_, v___x_1499_, v___x_1500_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___boxed(lean_object* v_a_1503_){
_start:
{
lean_object* v_res_1504_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1();
v_res_1504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1504_, 0, _res.v0);
}
return v_res_1504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCdotTactic(lean_object* v_x_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_){
_start:
{
lean_object* v___x_1523_; uint8_t v___x_1524_; 
v___x_1523_ = ((lean_object*)(l_Lean_Fmt_fmtCdotTactic___closed__1));
lean_inc(v_x_1520_);
v___x_1524_ = l_Lean_Syntax_isOfKind(v_x_1520_, v___x_1523_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; lean_object* v___x_1526_; 
lean_dec(v_x_1520_);
v___x_1525_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1526_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1525_);
lean_ctor_set(v___x_1526_, 1, v_a_1522_);
return v___x_1526_;
}
else
{
lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; uint8_t v___x_1530_; 
v___x_1527_ = lean_unsigned_to_nat(0u);
v___x_1528_ = l_Lean_Syntax_getArg(v_x_1520_, v___x_1527_);
v___x_1529_ = ((lean_object*)(l_Lean_Fmt_fmtCdotTactic___closed__3));
lean_inc(v___x_1528_);
v___x_1530_ = l_Lean_Syntax_isOfKind(v___x_1528_, v___x_1529_);
if (v___x_1530_ == 0)
{
lean_object* v___x_1531_; lean_object* v___x_1532_; 
lean_dec(v___x_1528_);
lean_dec(v_x_1520_);
v___x_1531_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1532_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1531_);
lean_ctor_set(v___x_1532_, 1, v_a_1522_);
return v___x_1532_;
}
else
{
lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; uint8_t v___x_1536_; 
v___x_1533_ = lean_unsigned_to_nat(1u);
v___x_1534_ = l_Lean_Syntax_getArg(v_x_1520_, v___x_1533_);
lean_dec(v_x_1520_);
v___x_1535_ = ((lean_object*)(l_Lean_Fmt_fmtCdotTactic___closed__6));
lean_inc(v___x_1534_);
v___x_1536_ = l_Lean_Syntax_isOfKind(v___x_1534_, v___x_1535_);
if (v___x_1536_ == 0)
{
lean_object* v___x_1537_; lean_object* v___x_1538_; 
lean_dec(v___x_1534_);
lean_dec(v___x_1528_);
v___x_1537_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1537_);
lean_ctor_set(v___x_1538_, 1, v_a_1522_);
return v___x_1538_;
}
else
{
lean_object* v_cdotTk_1539_; lean_object* v___x_1540_; 
v_cdotTk_1539_ = l_Lean_Syntax_getArg(v___x_1528_, v___x_1527_);
lean_dec(v___x_1528_);
v___x_1540_ = l_Lean_Fmt_fmt(v_cdotTk_1539_, v_a_1521_, v_a_1522_);
if (lean_ptr_tag(v___x_1540_) == 0)
{
lean_object* v_a_1541_; lean_object* v_a_1542_; lean_object* v___x_1543_; 
v_a_1541_ = lean_ctor_get(v___x_1540_, 0);
lean_inc(v_a_1541_);
v_a_1542_ = lean_ctor_get(v___x_1540_, 1);
lean_inc(v_a_1542_);
lean_dec_ref_known(v___x_1540_, 2);
v___x_1543_ = l_Lean_Fmt_fmt(v___x_1534_, v_a_1521_, v_a_1542_);
if (lean_ptr_tag(v___x_1543_) == 0)
{
lean_object* v_a_1544_; lean_object* v_a_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1560_; 
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
v_a_1545_ = lean_ctor_get(v___x_1543_, 1);
v_isSharedCheck_1560_ = !lean_is_exclusive(v___x_1543_);
if (v_isSharedCheck_1560_ == 0)
{
v___x_1547_ = v___x_1543_;
v_isShared_1548_ = v_isSharedCheck_1560_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_a_1545_);
lean_inc(v_a_1544_);
lean_dec(v___x_1543_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1560_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; uint8_t v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1558_; 
v___x_1549_ = lean_unsigned_to_nat(2u);
v___x_1550_ = lean_mk_empty_array_with_capacity(v___x_1549_);
v___x_1551_ = lean_array_push(v___x_1550_, v_a_1541_);
v___x_1552_ = lean_array_push(v___x_1551_, v_a_1544_);
v___x_1553_ = l_Lean_Fmt_Layouts_softSpacedAtomic(v___x_1552_);
lean_dec_ref(v___x_1552_);
v___x_1554_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1553_);
v___x_1555_ = 0;
v___x_1556_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v___x_1554_, v___x_1555_);
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 0, v___x_1556_);
v___x_1558_ = v___x_1547_;
goto v_reusejp_1557_;
}
else
{
lean_object* v_reuseFailAlloc_1559_; 
v_reuseFailAlloc_1559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1559_, 0, v___x_1556_);
lean_ctor_set(v_reuseFailAlloc_1559_, 1, v_a_1545_);
v___x_1558_ = v_reuseFailAlloc_1559_;
goto v_reusejp_1557_;
}
v_reusejp_1557_:
{
return v___x_1558_;
}
}
}
else
{
lean_dec(v_a_1541_);
return v___x_1543_;
}
}
else
{
lean_dec(v___x_1534_);
return v___x_1540_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCdotTactic___boxed(lean_object* v_x_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_){
_start:
{
lean_object* v_res_1564_; 
v_res_1564_ = l_Lean_Fmt_fmtCdotTactic(v_x_1561_, v_a_1562_, v_a_1563_);
lean_dec_ref(v_a_1562_);
return v_res_1564_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1(){
_start:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; 
v___x_1571_ = l_Lean_Fmt_fmtAttribute;
v___x_1572_ = ((lean_object*)(l_Lean_Fmt_fmtCdotTactic___closed__1));
v___x_1573_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__1));
v___x_1574_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCdotTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1571_, v___x_1572_, v___x_1573_, v___x_1574_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___boxed(lean_object* v_a_1577_){
_start:
{
lean_object* v_res_1578_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1();
v_res_1578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1578_, 0, _res.v0);
}
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__1(size_t v_sz_1579_, size_t v_i_1580_, lean_object* v_bs_1581_){
_start:
{
uint8_t v___x_1582_; 
v___x_1582_ = lean_usize_dec_lt(v_i_1580_, v_sz_1579_);
if (v___x_1582_ == 0)
{
return v_bs_1581_;
}
else
{
lean_object* v_v_1583_; lean_object* v_snd_1584_; lean_object* v___x_1585_; lean_object* v_bs_x27_1586_; size_t v___x_1587_; size_t v___x_1588_; lean_object* v___x_1589_; 
v_v_1583_ = lean_array_uget_borrowed(v_bs_1581_, v_i_1580_);
v_snd_1584_ = lean_ctor_get(v_v_1583_, 1);
lean_inc(v_snd_1584_);
v___x_1585_ = lean_unsigned_to_nat(0u);
v_bs_x27_1586_ = lean_array_uset(v_bs_1581_, v_i_1580_, v___x_1585_);
v___x_1587_ = ((size_t)1ULL);
v___x_1588_ = lean_usize_add(v_i_1580_, v___x_1587_);
v___x_1589_ = lean_array_uset(v_bs_x27_1586_, v_i_1580_, v_snd_1584_);
v_i_1580_ = v___x_1588_;
v_bs_1581_ = v___x_1589_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__1___boxed(lean_object* v_sz_1591_, lean_object* v_i_1592_, lean_object* v_bs_1593_){
_start:
{
size_t v_sz_boxed_1594_; size_t v_i_boxed_1595_; lean_object* v_res_1596_; 
v_sz_boxed_1594_ = lean_unbox_usize(v_sz_1591_);
lean_dec(v_sz_1591_);
v_i_boxed_1595_ = lean_unbox_usize(v_i_1592_);
lean_dec(v_i_1592_);
v_res_1596_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__1(v_sz_boxed_1594_, v_i_boxed_1595_, v_bs_1593_);
return v_res_1596_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__0(size_t v_sz_1597_, size_t v_i_1598_, lean_object* v_bs_1599_){
_start:
{
uint8_t v___x_1600_; 
v___x_1600_ = lean_usize_dec_lt(v_i_1598_, v_sz_1597_);
if (v___x_1600_ == 0)
{
lean_object* v___x_1601_; 
v___x_1601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1601_, 0, v_bs_1599_);
return v___x_1601_;
}
else
{
lean_object* v_v_1602_; lean_object* v___x_1603_; uint8_t v___x_1604_; 
v_v_1602_ = lean_array_uget(v_bs_1599_, v_i_1598_);
v___x_1603_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__1));
lean_inc(v_v_1602_);
v___x_1604_ = l_Lean_Syntax_isOfKind(v_v_1602_, v___x_1603_);
if (v___x_1604_ == 0)
{
lean_object* v___x_1605_; 
lean_dec(v_v_1602_);
lean_dec_ref(v_bs_1599_);
v___x_1605_ = lean_box(0);
return v___x_1605_;
}
else
{
lean_object* v___x_1606_; lean_object* v_tacticSeqs_1607_; lean_object* v___x_1608_; uint8_t v___x_1609_; 
v___x_1606_ = lean_unsigned_to_nat(1u);
v_tacticSeqs_1607_ = l_Lean_Syntax_getArg(v_v_1602_, v___x_1606_);
v___x_1608_ = ((lean_object*)(l_Lean_Fmt_fmtCdotTactic___closed__6));
lean_inc(v_tacticSeqs_1607_);
v___x_1609_ = l_Lean_Syntax_isOfKind(v_tacticSeqs_1607_, v___x_1608_);
if (v___x_1609_ == 0)
{
lean_object* v___x_1610_; 
lean_dec(v_tacticSeqs_1607_);
lean_dec(v_v_1602_);
lean_dec_ref(v_bs_1599_);
v___x_1610_ = lean_box(0);
return v___x_1610_;
}
else
{
lean_object* v___x_1611_; lean_object* v_bs_x27_1612_; lean_object* v_barTks_1613_; lean_object* v___x_1614_; size_t v___x_1615_; size_t v___x_1616_; lean_object* v___x_1617_; 
v___x_1611_ = lean_unsigned_to_nat(0u);
v_bs_x27_1612_ = lean_array_uset(v_bs_1599_, v_i_1598_, v___x_1611_);
v_barTks_1613_ = l_Lean_Syntax_getArg(v_v_1602_, v___x_1611_);
lean_dec(v_v_1602_);
v___x_1614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1614_, 0, v_barTks_1613_);
lean_ctor_set(v___x_1614_, 1, v_tacticSeqs_1607_);
v___x_1615_ = ((size_t)1ULL);
v___x_1616_ = lean_usize_add(v_i_1598_, v___x_1615_);
v___x_1617_ = lean_array_uset(v_bs_x27_1612_, v_i_1598_, v___x_1614_);
v_i_1598_ = v___x_1616_;
v_bs_1599_ = v___x_1617_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__0___boxed(lean_object* v_sz_1619_, lean_object* v_i_1620_, lean_object* v_bs_1621_){
_start:
{
size_t v_sz_boxed_1622_; size_t v_i_boxed_1623_; lean_object* v_res_1624_; 
v_sz_boxed_1622_ = lean_unbox_usize(v_sz_1619_);
lean_dec(v_sz_1619_);
v_i_boxed_1623_ = lean_unbox_usize(v_i_1620_);
lean_dec(v_i_1620_);
v_res_1624_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__0(v_sz_boxed_1622_, v_i_boxed_1623_, v_bs_1621_);
return v_res_1624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__2(size_t v_sz_1625_, size_t v_i_1626_, lean_object* v_bs_1627_){
_start:
{
uint8_t v___x_1628_; 
v___x_1628_ = lean_usize_dec_lt(v_i_1626_, v_sz_1625_);
if (v___x_1628_ == 0)
{
return v_bs_1627_;
}
else
{
lean_object* v_v_1629_; lean_object* v_fst_1630_; lean_object* v___x_1631_; lean_object* v_bs_x27_1632_; size_t v___x_1633_; size_t v___x_1634_; lean_object* v___x_1635_; 
v_v_1629_ = lean_array_uget_borrowed(v_bs_1627_, v_i_1626_);
v_fst_1630_ = lean_ctor_get(v_v_1629_, 0);
lean_inc(v_fst_1630_);
v___x_1631_ = lean_unsigned_to_nat(0u);
v_bs_x27_1632_ = lean_array_uset(v_bs_1627_, v_i_1626_, v___x_1631_);
v___x_1633_ = ((size_t)1ULL);
v___x_1634_ = lean_usize_add(v_i_1626_, v___x_1633_);
v___x_1635_ = lean_array_uset(v_bs_x27_1632_, v_i_1626_, v_fst_1630_);
v_i_1626_ = v___x_1634_;
v_bs_1627_ = v___x_1635_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__2___boxed(lean_object* v_sz_1637_, lean_object* v_i_1638_, lean_object* v_bs_1639_){
_start:
{
size_t v_sz_boxed_1640_; size_t v_i_boxed_1641_; lean_object* v_res_1642_; 
v_sz_boxed_1640_ = lean_unbox_usize(v_sz_1637_);
lean_dec(v_sz_1637_);
v_i_boxed_1641_ = lean_unbox_usize(v_i_1638_);
lean_dec(v_i_1638_);
v_res_1642_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__2(v_sz_boxed_1640_, v_i_boxed_1641_, v_bs_1639_);
return v_res_1642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSolve(lean_object* v_x_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_){
_start:
{
lean_object* v___x_1650_; uint8_t v___x_1651_; 
v___x_1650_ = ((lean_object*)(l_Lean_Fmt_fmtSolve___closed__1));
lean_inc(v_x_1647_);
v___x_1651_ = l_Lean_Syntax_isOfKind(v_x_1647_, v___x_1650_);
if (v___x_1651_ == 0)
{
lean_object* v___x_1652_; lean_object* v___x_1653_; 
lean_dec(v_x_1647_);
v___x_1652_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1653_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1653_, 0, v___x_1652_);
lean_ctor_set(v___x_1653_, 1, v_a_1649_);
return v___x_1653_;
}
else
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; size_t v_sz_1657_; size_t v___x_1658_; lean_object* v___x_1659_; 
v___x_1654_ = lean_unsigned_to_nat(1u);
v___x_1655_ = l_Lean_Syntax_getArg(v_x_1647_, v___x_1654_);
v___x_1656_ = l_Lean_Syntax_getArgs(v___x_1655_);
lean_dec(v___x_1655_);
v_sz_1657_ = lean_array_size(v___x_1656_);
v___x_1658_ = ((size_t)0ULL);
v___x_1659_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__0(v_sz_1657_, v___x_1658_, v___x_1656_);
if (!lean_is_scalar(v___x_1659_))
{
lean_object* v_val_1662_; lean_object* v___x_1663_; lean_object* v_solveTk_1664_; size_t v_sz_1665_; lean_object* v_tacticSeqs_1666_; lean_object* v_barTks_1667_; lean_object* v___x_1668_; 
v_val_1662_ = lean_ctor_get(v___x_1659_, 0);
lean_inc_n(v_val_1662_, 2);
lean_dec_ref_known(v___x_1659_, 1);
v___x_1663_ = lean_unsigned_to_nat(0u);
v_solveTk_1664_ = l_Lean_Syntax_getArg(v_x_1647_, v___x_1663_);
lean_dec(v_x_1647_);
v_sz_1665_ = lean_array_size(v_val_1662_);
v_tacticSeqs_1666_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__1(v_sz_1665_, v___x_1658_, v_val_1662_);
v_barTks_1667_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__2(v_sz_1665_, v___x_1658_, v_val_1662_);
v___x_1668_ = l_Lean_Fmt_fmtAltsTactic___redArg(v_solveTk_1664_, v_barTks_1667_, v_tacticSeqs_1666_, v_a_1648_, v_a_1649_);
lean_dec_ref(v_tacticSeqs_1666_);
lean_dec_ref(v_barTks_1667_);
return v___x_1668_;
}
else
{
lean_object* v___x_1660_; lean_object* v___x_1661_; 
lean_dec(v_x_1647_);
v___x_1660_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1661_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1661_, 0, v___x_1660_);
lean_ctor_set(v___x_1661_, 1, v_a_1649_);
return v___x_1661_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSolve___boxed(lean_object* v_x_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_){
_start:
{
lean_object* v_res_1672_; 
v_res_1672_ = l_Lean_Fmt_fmtSolve(v_x_1669_, v_a_1670_, v_a_1671_);
lean_dec_ref(v_a_1670_);
return v_res_1672_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1(){
_start:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1679_ = l_Lean_Fmt_fmtAttribute;
v___x_1680_ = ((lean_object*)(l_Lean_Fmt_fmtSolve___closed__1));
v___x_1681_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__1));
v___x_1682_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSolve___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1679_, v___x_1680_, v___x_1681_, v___x_1682_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___boxed(lean_object* v_a_1685_){
_start:
{
lean_object* v_res_1686_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1();
v_res_1686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1686_, 0, _res.v0);
}
return v_res_1686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStepLike(lean_object* v_pred_1687_, lean_object* v_colonEqTk_x3f_1688_, lean_object* v_proof_x3f_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_){
_start:
{
lean_object* v___x_1692_; 
v___x_1692_ = l_Lean_Fmt_fmt_x3f(v_colonEqTk_x3f_1688_, v_a_1690_, v_a_1691_);
if (lean_ptr_tag(v___x_1692_) == 0)
{
lean_object* v_a_1693_; lean_object* v_a_1694_; lean_object* v___x_1695_; 
v_a_1693_ = lean_ctor_get(v___x_1692_, 0);
lean_inc(v_a_1693_);
v_a_1694_ = lean_ctor_get(v___x_1692_, 1);
lean_inc(v_a_1694_);
lean_dec_ref_known(v___x_1692_, 2);
v___x_1695_ = l_Lean_Fmt_fmt_x3f(v_proof_x3f_1689_, v_a_1690_, v_a_1694_);
if (lean_ptr_tag(v___x_1695_) == 0)
{
lean_object* v_a_1696_; lean_object* v_a_1697_; uint8_t v___x_1698_; 
v_a_1696_ = lean_ctor_get(v___x_1695_, 0);
lean_inc(v_a_1696_);
v_a_1697_ = lean_ctor_get(v___x_1695_, 1);
lean_inc(v_a_1697_);
lean_dec_ref_known(v___x_1695_, 2);
v___x_1698_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1693_);
if (v___x_1698_ == 0)
{
uint8_t v___x_1699_; 
v___x_1699_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1696_);
if (v___x_1699_ == 0)
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; uint8_t v___x_1703_; 
v___x_1700_ = l_Lean_Syntax_getArgs(v_pred_1687_);
v___x_1701_ = lean_array_get_size(v___x_1700_);
lean_dec_ref(v___x_1700_);
v___x_1702_ = lean_unsigned_to_nat(3u);
v___x_1703_ = lean_nat_dec_eq(v___x_1701_, v___x_1702_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; 
v___x_1704_ = l_Lean_Fmt_fmt(v_pred_1687_, v_a_1690_, v_a_1697_);
if (lean_ptr_tag(v___x_1704_) == 0)
{
lean_object* v_a_1705_; lean_object* v_a_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_1714_; 
v_a_1705_ = lean_ctor_get(v___x_1704_, 0);
v_a_1706_ = lean_ctor_get(v___x_1704_, 1);
v_isSharedCheck_1714_ = !lean_is_exclusive(v___x_1704_);
if (v_isSharedCheck_1714_ == 0)
{
v___x_1708_ = v___x_1704_;
v_isShared_1709_ = v_isSharedCheck_1714_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_a_1706_);
lean_inc(v_a_1705_);
lean_dec(v___x_1704_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_1714_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
lean_object* v___x_1710_; lean_object* v___x_1712_; 
v___x_1710_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1705_, v_a_1693_, v_a_1696_, v___x_1699_);
if (v_isShared_1709_ == 0)
{
lean_ctor_set(v___x_1708_, 0, v___x_1710_);
v___x_1712_ = v___x_1708_;
goto v_reusejp_1711_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v___x_1710_);
lean_ctor_set(v_reuseFailAlloc_1713_, 1, v_a_1706_);
v___x_1712_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1711_;
}
v_reusejp_1711_:
{
return v___x_1712_;
}
}
}
else
{
lean_dec(v_a_1696_);
lean_dec(v_a_1693_);
return v___x_1704_;
}
}
else
{
lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; 
v___x_1715_ = lean_unsigned_to_nat(0u);
v___x_1716_ = l_Lean_Syntax_getArg(v_pred_1687_, v___x_1715_);
v___x_1717_ = l_Lean_Fmt_fmt(v___x_1716_, v_a_1690_, v_a_1697_);
if (lean_ptr_tag(v___x_1717_) == 0)
{
lean_object* v_a_1718_; lean_object* v_a_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v_a_1718_ = lean_ctor_get(v___x_1717_, 0);
lean_inc(v_a_1718_);
v_a_1719_ = lean_ctor_get(v___x_1717_, 1);
lean_inc(v_a_1719_);
lean_dec_ref_known(v___x_1717_, 2);
v___x_1720_ = lean_unsigned_to_nat(1u);
v___x_1721_ = l_Lean_Syntax_getArg(v_pred_1687_, v___x_1720_);
v___x_1722_ = l_Lean_Fmt_fmt(v___x_1721_, v_a_1690_, v_a_1719_);
if (lean_ptr_tag(v___x_1722_) == 0)
{
lean_object* v_a_1723_; lean_object* v_a_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; 
v_a_1723_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_a_1723_);
v_a_1724_ = lean_ctor_get(v___x_1722_, 1);
lean_inc(v_a_1724_);
lean_dec_ref_known(v___x_1722_, 2);
v___x_1725_ = lean_unsigned_to_nat(2u);
v___x_1726_ = l_Lean_Syntax_getArg(v_pred_1687_, v___x_1725_);
lean_dec(v_pred_1687_);
v___x_1727_ = l_Lean_Fmt_fmt(v___x_1726_, v_a_1690_, v_a_1724_);
if (lean_ptr_tag(v___x_1727_) == 0)
{
lean_object* v_a_1728_; lean_object* v_a_1729_; lean_object* v___x_1731_; uint8_t v_isShared_1732_; uint8_t v_isSharedCheck_1761_; 
v_a_1728_ = lean_ctor_get(v___x_1727_, 0);
v_a_1729_ = lean_ctor_get(v___x_1727_, 1);
v_isSharedCheck_1761_ = !lean_is_exclusive(v___x_1727_);
if (v_isSharedCheck_1761_ == 0)
{
v___x_1731_ = v___x_1727_;
v_isShared_1732_ = v_isSharedCheck_1761_;
goto v_resetjp_1730_;
}
else
{
lean_inc(v_a_1729_);
lean_inc(v_a_1728_);
lean_dec(v___x_1727_);
v___x_1731_ = lean_box(0);
v_isShared_1732_ = v_isSharedCheck_1761_;
goto v_resetjp_1730_;
}
v_resetjp_1730_:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1759_; 
lean_inc(v_a_1728_);
v___x_1733_ = l_Lean_Fmt_TaggedDoc_flattened(v_a_1728_);
v___x_1734_ = lean_mk_empty_array_with_capacity(v___x_1702_);
lean_inc_ref(v___x_1734_);
v___x_1735_ = lean_array_push(v___x_1734_, v_a_1718_);
v___x_1736_ = lean_array_push(v___x_1735_, v_a_1723_);
lean_inc_ref(v___x_1736_);
v___x_1737_ = lean_array_push(v___x_1736_, v___x_1733_);
v___x_1738_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_1738_, 0, v___x_1703_);
lean_ctor_set_uint8(v___x_1738_, 1, v___x_1699_);
lean_ctor_set_uint8(v___x_1738_, 2, v___x_1703_);
lean_ctor_set_uint8(v___x_1738_, 3, v___x_1703_);
lean_ctor_set_uint8(v___x_1738_, 4, v___x_1699_);
v___x_1739_ = l_Lean_Fmt_Layouts_infixOperator(v___x_1737_, v___x_1738_);
lean_dec_ref_known(v___x_1738_, 0);
v___x_1740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
v___x_1741_ = lean_obj_once(&l_Lean_Fmt_fmtTermMatches___closed__4, &l_Lean_Fmt_fmtTermMatches___closed__4_once, _init_l_Lean_Fmt_fmtTermMatches___closed__4);
v___x_1742_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_1740_, v___x_1741_);
lean_inc(v_a_1693_);
v___x_1743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1743_, 0, v_a_1693_);
v___x_1744_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_1743_, v___x_1741_);
v___x_1745_ = lean_box(0);
lean_inc(v_a_1696_);
v___x_1746_ = l_Lean_Fmt_TaggedDoc_flattened(v_a_1696_);
v___x_1747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1747_, 0, v___x_1746_);
v___x_1748_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1745_);
lean_ctor_set(v___x_1748_, 1, v___x_1747_);
lean_ctor_set(v___x_1748_, 2, v___x_1745_);
v___x_1749_ = lean_array_push(v___x_1734_, v___x_1742_);
v___x_1750_ = lean_array_push(v___x_1749_, v___x_1744_);
v___x_1751_ = lean_array_push(v___x_1750_, v___x_1748_);
v___x_1752_ = l_Lean_Fmt_TaggedDoc_combine(v___x_1751_);
lean_dec_ref(v___x_1751_);
v___x_1753_ = lean_array_push(v___x_1736_, v_a_1728_);
v___x_1754_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_1754_, 0, v___x_1703_);
lean_ctor_set_uint8(v___x_1754_, 1, v___x_1699_);
lean_ctor_set_uint8(v___x_1754_, 2, v___x_1703_);
lean_ctor_set_uint8(v___x_1754_, 3, v___x_1699_);
lean_ctor_set_uint8(v___x_1754_, 4, v___x_1699_);
v___x_1755_ = l_Lean_Fmt_Layouts_infixOperator(v___x_1753_, v___x_1754_);
lean_dec_ref_known(v___x_1754_, 0);
v___x_1756_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_1755_, v_a_1693_, v_a_1696_, v___x_1699_);
v___x_1757_ = l_Lean_Fmt_TaggedDoc_fallbackOnOverflow(v___x_1752_, v___x_1756_);
if (v_isShared_1732_ == 0)
{
lean_ctor_set(v___x_1731_, 0, v___x_1757_);
v___x_1759_ = v___x_1731_;
goto v_reusejp_1758_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v___x_1757_);
lean_ctor_set(v_reuseFailAlloc_1760_, 1, v_a_1729_);
v___x_1759_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1758_;
}
v_reusejp_1758_:
{
return v___x_1759_;
}
}
}
else
{
lean_dec(v_a_1723_);
lean_dec(v_a_1718_);
lean_dec(v_a_1696_);
lean_dec(v_a_1693_);
return v___x_1727_;
}
}
else
{
lean_dec(v_a_1718_);
lean_dec(v_a_1696_);
lean_dec(v_a_1693_);
lean_dec(v_pred_1687_);
return v___x_1722_;
}
}
else
{
lean_dec(v_a_1696_);
lean_dec(v_a_1693_);
lean_dec(v_pred_1687_);
return v___x_1717_;
}
}
}
else
{
lean_object* v___x_1762_; 
lean_dec(v_a_1696_);
lean_dec(v_a_1693_);
v___x_1762_ = l_Lean_Fmt_fmt(v_pred_1687_, v_a_1690_, v_a_1697_);
return v___x_1762_;
}
}
else
{
lean_object* v___x_1763_; 
lean_dec(v_a_1696_);
lean_dec(v_a_1693_);
v___x_1763_ = l_Lean_Fmt_fmt(v_pred_1687_, v_a_1690_, v_a_1697_);
return v___x_1763_;
}
}
else
{
lean_dec(v_a_1693_);
lean_dec(v_pred_1687_);
return v___x_1695_;
}
}
else
{
lean_dec(v_proof_x3f_1689_);
lean_dec(v_pred_1687_);
return v___x_1692_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStepLike___boxed(lean_object* v_pred_1764_, lean_object* v_colonEqTk_x3f_1765_, lean_object* v_proof_x3f_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_){
_start:
{
lean_object* v_res_1769_; 
v_res_1769_ = l_Lean_Fmt_fmtCalcStepLike(v_pred_1764_, v_colonEqTk_x3f_1765_, v_proof_x3f_1766_, v_a_1767_, v_a_1768_);
lean_dec_ref(v_a_1767_);
return v_res_1769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcFirstStep(lean_object* v_x_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_){
_start:
{
lean_object* v___x_1777_; uint8_t v___x_1778_; 
v___x_1777_ = ((lean_object*)(l_Lean_Fmt_fmtCalcFirstStep___closed__1));
lean_inc(v_x_1774_);
v___x_1778_ = l_Lean_Syntax_isOfKind(v_x_1774_, v___x_1777_);
if (v___x_1778_ == 0)
{
lean_object* v___x_1779_; lean_object* v___x_1780_; 
lean_dec(v_x_1774_);
v___x_1779_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1780_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1780_, 0, v___x_1779_);
lean_ctor_set(v___x_1780_, 1, v_a_1776_);
return v___x_1780_;
}
else
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; uint8_t v___x_1785_; 
v___x_1781_ = lean_unsigned_to_nat(0u);
v___x_1782_ = l_Lean_Syntax_getArg(v_x_1774_, v___x_1781_);
v___x_1783_ = lean_unsigned_to_nat(1u);
v___x_1784_ = l_Lean_Syntax_getArg(v_x_1774_, v___x_1783_);
lean_dec(v_x_1774_);
v___x_1785_ = l_Lean_Syntax_isNone(v___x_1784_);
if (v___x_1785_ == 0)
{
lean_object* v___x_1786_; uint8_t v___x_1787_; 
v___x_1786_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1784_);
v___x_1787_ = l_Lean_Syntax_matchesNull(v___x_1784_, v___x_1786_);
if (v___x_1787_ == 0)
{
lean_object* v___x_1788_; lean_object* v___x_1789_; 
lean_dec(v___x_1784_);
lean_dec(v___x_1782_);
v___x_1788_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1789_, 0, v___x_1788_);
lean_ctor_set(v___x_1789_, 1, v_a_1776_);
return v___x_1789_;
}
else
{
lean_object* v_colonEqTk_x3f_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; 
v_colonEqTk_x3f_1790_ = l_Lean_Syntax_getArg(v___x_1784_, v___x_1781_);
v___x_1791_ = l_Lean_Syntax_getArg(v___x_1784_, v___x_1783_);
lean_dec(v___x_1784_);
v___x_1792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1792_, 0, v_colonEqTk_x3f_1790_);
v___x_1793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1791_);
v___x_1794_ = l_Lean_Fmt_fmtCalcStepLike(v___x_1782_, v___x_1792_, v___x_1793_, v_a_1775_, v_a_1776_);
return v___x_1794_;
}
}
else
{
lean_object* v___x_1795_; lean_object* v___x_1796_; 
lean_dec(v___x_1784_);
v___x_1795_ = lean_box(0);
v___x_1796_ = l_Lean_Fmt_fmtCalcStepLike(v___x_1782_, v___x_1795_, v___x_1795_, v_a_1775_, v_a_1776_);
return v___x_1796_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcFirstStep___boxed(lean_object* v_x_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_){
_start:
{
lean_object* v_res_1800_; 
v_res_1800_ = l_Lean_Fmt_fmtCalcFirstStep(v_x_1797_, v_a_1798_, v_a_1799_);
lean_dec_ref(v_a_1798_);
return v_res_1800_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1(){
_start:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v___x_1807_ = l_Lean_Fmt_fmtAttribute;
v___x_1808_ = ((lean_object*)(l_Lean_Fmt_fmtCalcFirstStep___closed__1));
v___x_1809_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__1));
v___x_1810_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCalcFirstStep___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1807_, v___x_1808_, v___x_1809_, v___x_1810_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___boxed(lean_object* v_a_1813_){
_start:
{
lean_object* v_res_1814_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1();
v_res_1814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1814_, 0, _res.v0);
}
return v_res_1814_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStep(lean_object* v_x_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_){
_start:
{
lean_object* v___x_1822_; uint8_t v___x_1823_; 
v___x_1822_ = ((lean_object*)(l_Lean_Fmt_fmtCalcStep___closed__1));
lean_inc(v_x_1819_);
v___x_1823_ = l_Lean_Syntax_isOfKind(v_x_1819_, v___x_1822_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1824_; lean_object* v___x_1825_; 
lean_dec(v_x_1819_);
v___x_1824_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1825_, 0, v___x_1824_);
lean_ctor_set(v___x_1825_, 1, v_a_1821_);
return v___x_1825_;
}
else
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v_colonEqTk_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; 
v___x_1826_ = lean_unsigned_to_nat(0u);
v___x_1827_ = l_Lean_Syntax_getArg(v_x_1819_, v___x_1826_);
v___x_1828_ = lean_unsigned_to_nat(1u);
v_colonEqTk_1829_ = l_Lean_Syntax_getArg(v_x_1819_, v___x_1828_);
v___x_1830_ = lean_unsigned_to_nat(2u);
v___x_1831_ = l_Lean_Syntax_getArg(v_x_1819_, v___x_1830_);
lean_dec(v_x_1819_);
v___x_1832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1832_, 0, v_colonEqTk_1829_);
v___x_1833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1833_, 0, v___x_1831_);
v___x_1834_ = l_Lean_Fmt_fmtCalcStepLike(v___x_1827_, v___x_1832_, v___x_1833_, v_a_1820_, v_a_1821_);
return v___x_1834_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStep___boxed(lean_object* v_x_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_){
_start:
{
lean_object* v_res_1838_; 
v_res_1838_ = l_Lean_Fmt_fmtCalcStep(v_x_1835_, v_a_1836_, v_a_1837_);
lean_dec_ref(v_a_1836_);
return v_res_1838_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1(){
_start:
{
lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; 
v___x_1845_ = l_Lean_Fmt_fmtAttribute;
v___x_1846_ = ((lean_object*)(l_Lean_Fmt_fmtCalcStep___closed__1));
v___x_1847_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__1));
v___x_1848_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCalcStep___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1845_, v___x_1846_, v___x_1847_, v___x_1848_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___boxed(lean_object* v_a_1851_){
_start:
{
lean_object* v_res_1852_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1();
v_res_1852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1852_, 0, _res.v0);
}
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCalcSteps_spec__0(size_t v_sz_1853_, size_t v_i_1854_, lean_object* v_bs_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_){
_start:
{
uint8_t v___x_1858_; 
v___x_1858_ = lean_usize_dec_lt(v_i_1854_, v_sz_1853_);
if (v___x_1858_ == 0)
{
lean_object* v___x_1859_; 
v___x_1859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1859_, 0, v_bs_1855_);
lean_ctor_set(v___x_1859_, 1, v___y_1857_);
return v___x_1859_;
}
else
{
lean_object* v_v_1860_; lean_object* v___x_1861_; 
v_v_1860_ = lean_array_uget_borrowed(v_bs_1855_, v_i_1854_);
lean_inc(v_v_1860_);
v___x_1861_ = l_Lean_Fmt_fmt(v_v_1860_, v___y_1856_, v___y_1857_);
if (lean_ptr_tag(v___x_1861_) == 0)
{
lean_object* v_a_1862_; lean_object* v_a_1863_; lean_object* v___x_1864_; lean_object* v_bs_x27_1865_; size_t v___x_1866_; size_t v___x_1867_; lean_object* v___x_1868_; 
v_a_1862_ = lean_ctor_get(v___x_1861_, 0);
lean_inc(v_a_1862_);
v_a_1863_ = lean_ctor_get(v___x_1861_, 1);
lean_inc(v_a_1863_);
lean_dec_ref_known(v___x_1861_, 2);
v___x_1864_ = lean_unsigned_to_nat(0u);
v_bs_x27_1865_ = lean_array_uset(v_bs_1855_, v_i_1854_, v___x_1864_);
v___x_1866_ = ((size_t)1ULL);
v___x_1867_ = lean_usize_add(v_i_1854_, v___x_1866_);
v___x_1868_ = lean_array_uset(v_bs_x27_1865_, v_i_1854_, v_a_1862_);
v_i_1854_ = v___x_1867_;
v_bs_1855_ = v___x_1868_;
v___y_1857_ = v_a_1863_;
goto _start;
}
else
{
lean_object* v_a_1870_; lean_object* v_a_1871_; lean_object* v___x_1873_; uint8_t v_isShared_1874_; uint8_t v_isSharedCheck_1878_; 
lean_dec_ref(v_bs_1855_);
v_a_1870_ = lean_ctor_get(v___x_1861_, 0);
v_a_1871_ = lean_ctor_get(v___x_1861_, 1);
v_isSharedCheck_1878_ = !lean_is_exclusive(v___x_1861_);
if (v_isSharedCheck_1878_ == 0)
{
v___x_1873_ = v___x_1861_;
v_isShared_1874_ = v_isSharedCheck_1878_;
goto v_resetjp_1872_;
}
else
{
lean_inc(v_a_1871_);
lean_inc(v_a_1870_);
lean_dec(v___x_1861_);
v___x_1873_ = lean_box(0);
v_isShared_1874_ = v_isSharedCheck_1878_;
goto v_resetjp_1872_;
}
v_resetjp_1872_:
{
lean_object* v___x_1876_; 
if (v_isShared_1874_ == 0)
{
v___x_1876_ = v___x_1873_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v_a_1870_);
lean_ctor_set(v_reuseFailAlloc_1877_, 1, v_a_1871_);
v___x_1876_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1875_;
}
v_reusejp_1875_:
{
return v___x_1876_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCalcSteps_spec__0___boxed(lean_object* v_sz_1879_, lean_object* v_i_1880_, lean_object* v_bs_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_){
_start:
{
size_t v_sz_boxed_1884_; size_t v_i_boxed_1885_; lean_object* v_res_1886_; 
v_sz_boxed_1884_ = lean_unbox_usize(v_sz_1879_);
lean_dec(v_sz_1879_);
v_i_boxed_1885_ = lean_unbox_usize(v_i_1880_);
lean_dec(v_i_1880_);
v_res_1886_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCalcSteps_spec__0(v_sz_boxed_1884_, v_i_boxed_1885_, v_bs_1881_, v___y_1882_, v___y_1883_);
lean_dec_ref(v___y_1882_);
return v_res_1886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcSteps(lean_object* v_calcSteps_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_){
_start:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; 
v___x_1890_ = lean_unsigned_to_nat(0u);
v___x_1891_ = l_Lean_Fmt_getStxArg_x21___redArg(v_calcSteps_1887_, v___x_1890_, v_a_1889_);
if (lean_ptr_tag(v___x_1891_) == 0)
{
lean_object* v_a_1892_; lean_object* v_a_1893_; lean_object* v___x_1894_; 
v_a_1892_ = lean_ctor_get(v___x_1891_, 0);
lean_inc(v_a_1892_);
v_a_1893_ = lean_ctor_get(v___x_1891_, 1);
lean_inc(v_a_1893_);
lean_dec_ref_known(v___x_1891_, 2);
v___x_1894_ = l_Lean_Fmt_fmt(v_a_1892_, v_a_1888_, v_a_1893_);
if (lean_ptr_tag(v___x_1894_) == 0)
{
lean_object* v_a_1895_; lean_object* v_a_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; 
v_a_1895_ = lean_ctor_get(v___x_1894_, 0);
lean_inc(v_a_1895_);
v_a_1896_ = lean_ctor_get(v___x_1894_, 1);
lean_inc(v_a_1896_);
lean_dec_ref_known(v___x_1894_, 2);
v___x_1897_ = lean_unsigned_to_nat(1u);
v___x_1898_ = l_Lean_Fmt_getStxArg_x21___redArg(v_calcSteps_1887_, v___x_1897_, v_a_1896_);
if (lean_ptr_tag(v___x_1898_) == 0)
{
lean_object* v_a_1899_; lean_object* v_a_1900_; lean_object* v___x_1901_; size_t v_sz_1902_; size_t v___x_1903_; lean_object* v___x_1904_; 
v_a_1899_ = lean_ctor_get(v___x_1898_, 0);
lean_inc(v_a_1899_);
v_a_1900_ = lean_ctor_get(v___x_1898_, 1);
lean_inc(v_a_1900_);
lean_dec_ref_known(v___x_1898_, 2);
v___x_1901_ = l_Lean_Syntax_getArgs(v_a_1899_);
lean_dec(v_a_1899_);
v_sz_1902_ = lean_array_size(v___x_1901_);
v___x_1903_ = ((size_t)0ULL);
v___x_1904_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCalcSteps_spec__0(v_sz_1902_, v___x_1903_, v___x_1901_, v_a_1888_, v_a_1900_);
if (lean_ptr_tag(v___x_1904_) == 0)
{
lean_object* v_a_1905_; lean_object* v_a_1906_; lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1916_; 
v_a_1905_ = lean_ctor_get(v___x_1904_, 0);
v_a_1906_ = lean_ctor_get(v___x_1904_, 1);
v_isSharedCheck_1916_ = !lean_is_exclusive(v___x_1904_);
if (v_isSharedCheck_1916_ == 0)
{
v___x_1908_ = v___x_1904_;
v_isShared_1909_ = v_isSharedCheck_1916_;
goto v_resetjp_1907_;
}
else
{
lean_inc(v_a_1906_);
lean_inc(v_a_1905_);
lean_dec(v___x_1904_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1916_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1914_; 
v___x_1910_ = lean_mk_empty_array_with_capacity(v___x_1897_);
v___x_1911_ = lean_array_push(v___x_1910_, v_a_1895_);
v___x_1912_ = l_Array_append___redArg(v___x_1911_, v_a_1905_);
lean_dec(v_a_1905_);
if (v_isShared_1909_ == 0)
{
lean_ctor_set(v___x_1908_, 0, v___x_1912_);
v___x_1914_ = v___x_1908_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1915_; 
v_reuseFailAlloc_1915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1915_, 0, v___x_1912_);
lean_ctor_set(v_reuseFailAlloc_1915_, 1, v_a_1906_);
v___x_1914_ = v_reuseFailAlloc_1915_;
goto v_reusejp_1913_;
}
v_reusejp_1913_:
{
return v___x_1914_;
}
}
}
else
{
lean_dec(v_a_1895_);
return v___x_1904_;
}
}
else
{
lean_object* v_a_1917_; lean_object* v_a_1918_; lean_object* v___x_1920_; uint8_t v_isShared_1921_; uint8_t v_isSharedCheck_1925_; 
lean_dec(v_a_1895_);
v_a_1917_ = lean_ctor_get(v___x_1898_, 0);
v_a_1918_ = lean_ctor_get(v___x_1898_, 1);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1898_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1920_ = v___x_1898_;
v_isShared_1921_ = v_isSharedCheck_1925_;
goto v_resetjp_1919_;
}
else
{
lean_inc(v_a_1918_);
lean_inc(v_a_1917_);
lean_dec(v___x_1898_);
v___x_1920_ = lean_box(0);
v_isShared_1921_ = v_isSharedCheck_1925_;
goto v_resetjp_1919_;
}
v_resetjp_1919_:
{
lean_object* v___x_1923_; 
if (v_isShared_1921_ == 0)
{
v___x_1923_ = v___x_1920_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v_a_1917_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v_a_1918_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
}
}
else
{
lean_object* v_a_1926_; lean_object* v_a_1927_; lean_object* v___x_1929_; uint8_t v_isShared_1930_; uint8_t v_isSharedCheck_1934_; 
v_a_1926_ = lean_ctor_get(v___x_1894_, 0);
v_a_1927_ = lean_ctor_get(v___x_1894_, 1);
v_isSharedCheck_1934_ = !lean_is_exclusive(v___x_1894_);
if (v_isSharedCheck_1934_ == 0)
{
v___x_1929_ = v___x_1894_;
v_isShared_1930_ = v_isSharedCheck_1934_;
goto v_resetjp_1928_;
}
else
{
lean_inc(v_a_1927_);
lean_inc(v_a_1926_);
lean_dec(v___x_1894_);
v___x_1929_ = lean_box(0);
v_isShared_1930_ = v_isSharedCheck_1934_;
goto v_resetjp_1928_;
}
v_resetjp_1928_:
{
lean_object* v___x_1932_; 
if (v_isShared_1930_ == 0)
{
v___x_1932_ = v___x_1929_;
goto v_reusejp_1931_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v_a_1926_);
lean_ctor_set(v_reuseFailAlloc_1933_, 1, v_a_1927_);
v___x_1932_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1931_;
}
v_reusejp_1931_:
{
return v___x_1932_;
}
}
}
}
else
{
lean_object* v_a_1935_; lean_object* v_a_1936_; lean_object* v___x_1938_; uint8_t v_isShared_1939_; uint8_t v_isSharedCheck_1943_; 
v_a_1935_ = lean_ctor_get(v___x_1891_, 0);
v_a_1936_ = lean_ctor_get(v___x_1891_, 1);
v_isSharedCheck_1943_ = !lean_is_exclusive(v___x_1891_);
if (v_isSharedCheck_1943_ == 0)
{
v___x_1938_ = v___x_1891_;
v_isShared_1939_ = v_isSharedCheck_1943_;
goto v_resetjp_1937_;
}
else
{
lean_inc(v_a_1936_);
lean_inc(v_a_1935_);
lean_dec(v___x_1891_);
v___x_1938_ = lean_box(0);
v_isShared_1939_ = v_isSharedCheck_1943_;
goto v_resetjp_1937_;
}
v_resetjp_1937_:
{
lean_object* v___x_1941_; 
if (v_isShared_1939_ == 0)
{
v___x_1941_ = v___x_1938_;
goto v_reusejp_1940_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v_a_1935_);
lean_ctor_set(v_reuseFailAlloc_1942_, 1, v_a_1936_);
v___x_1941_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1940_;
}
v_reusejp_1940_:
{
return v___x_1941_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcSteps___boxed(lean_object* v_calcSteps_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_){
_start:
{
lean_object* v_res_1947_; 
v_res_1947_ = l_Lean_Fmt_fmtCalcSteps(v_calcSteps_1944_, v_a_1945_, v_a_1946_);
lean_dec_ref(v_a_1945_);
lean_dec(v_calcSteps_1944_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalc(lean_object* v_calcTk_1948_, lean_object* v_calcSteps_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_){
_start:
{
lean_object* v___x_1952_; 
v___x_1952_ = l_Lean_Fmt_fmt(v_calcTk_1948_, v_a_1950_, v_a_1951_);
if (lean_ptr_tag(v___x_1952_) == 0)
{
lean_object* v_a_1953_; lean_object* v_a_1954_; lean_object* v___x_1955_; 
v_a_1953_ = lean_ctor_get(v___x_1952_, 0);
lean_inc(v_a_1953_);
v_a_1954_ = lean_ctor_get(v___x_1952_, 1);
lean_inc(v_a_1954_);
lean_dec_ref_known(v___x_1952_, 2);
v___x_1955_ = l_Lean_Fmt_fmtCalcSteps(v_calcSteps_1949_, v_a_1950_, v_a_1954_);
if (lean_ptr_tag(v___x_1955_) == 0)
{
lean_object* v_a_1956_; lean_object* v_a_1957_; lean_object* v___x_1959_; uint8_t v_isShared_1960_; uint8_t v_isSharedCheck_1968_; 
v_a_1956_ = lean_ctor_get(v___x_1955_, 0);
v_a_1957_ = lean_ctor_get(v___x_1955_, 1);
v_isSharedCheck_1968_ = !lean_is_exclusive(v___x_1955_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1959_ = v___x_1955_;
v_isShared_1960_ = v_isSharedCheck_1968_;
goto v_resetjp_1958_;
}
else
{
lean_inc(v_a_1957_);
lean_inc(v_a_1956_);
lean_dec(v___x_1955_);
v___x_1959_ = lean_box(0);
v_isShared_1960_ = v_isSharedCheck_1968_;
goto v_resetjp_1958_;
}
v_resetjp_1958_:
{
lean_object* v___x_1961_; lean_object* v___x_1962_; uint8_t v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1966_; 
v___x_1961_ = l_Lean_Fmt_Layouts_lines(v_a_1956_);
lean_dec(v_a_1956_);
v___x_1962_ = l_Lean_Fmt_TaggedDoc_withPosition(v___x_1961_);
v___x_1963_ = 1;
v___x_1964_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_1953_, v___x_1962_, v___x_1963_);
if (v_isShared_1960_ == 0)
{
lean_ctor_set(v___x_1959_, 0, v___x_1964_);
v___x_1966_ = v___x_1959_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v___x_1964_);
lean_ctor_set(v_reuseFailAlloc_1967_, 1, v_a_1957_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
}
else
{
lean_object* v_a_1969_; lean_object* v_a_1970_; lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_1977_; 
lean_dec(v_a_1953_);
v_a_1969_ = lean_ctor_get(v___x_1955_, 0);
v_a_1970_ = lean_ctor_get(v___x_1955_, 1);
v_isSharedCheck_1977_ = !lean_is_exclusive(v___x_1955_);
if (v_isSharedCheck_1977_ == 0)
{
v___x_1972_ = v___x_1955_;
v_isShared_1973_ = v_isSharedCheck_1977_;
goto v_resetjp_1971_;
}
else
{
lean_inc(v_a_1970_);
lean_inc(v_a_1969_);
lean_dec(v___x_1955_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_1977_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v___x_1975_; 
if (v_isShared_1973_ == 0)
{
v___x_1975_ = v___x_1972_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v_a_1969_);
lean_ctor_set(v_reuseFailAlloc_1976_, 1, v_a_1970_);
v___x_1975_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
return v___x_1975_;
}
}
}
}
else
{
return v___x_1952_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalc___boxed(lean_object* v_calcTk_1978_, lean_object* v_calcSteps_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_){
_start:
{
lean_object* v_res_1982_; 
v_res_1982_ = l_Lean_Fmt_fmtCalc(v_calcTk_1978_, v_calcSteps_1979_, v_a_1980_, v_a_1981_);
lean_dec_ref(v_a_1980_);
lean_dec(v_calcSteps_1979_);
return v_res_1982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTerm(lean_object* v_x_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_){
_start:
{
lean_object* v___x_1994_; uint8_t v___x_1995_; 
v___x_1994_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTerm___closed__1));
lean_inc(v_x_1991_);
v___x_1995_ = l_Lean_Syntax_isOfKind(v_x_1991_, v___x_1994_);
if (v___x_1995_ == 0)
{
lean_object* v___x_1996_; lean_object* v___x_1997_; 
lean_dec(v_x_1991_);
v___x_1996_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1997_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1997_, 0, v___x_1996_);
lean_ctor_set(v___x_1997_, 1, v_a_1993_);
return v___x_1997_;
}
else
{
lean_object* v___x_1998_; lean_object* v_steps_1999_; lean_object* v___x_2000_; uint8_t v___x_2001_; 
v___x_1998_ = lean_unsigned_to_nat(1u);
v_steps_1999_ = l_Lean_Syntax_getArg(v_x_1991_, v___x_1998_);
v___x_2000_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTerm___closed__3));
lean_inc(v_steps_1999_);
v___x_2001_ = l_Lean_Syntax_isOfKind(v_steps_1999_, v___x_2000_);
if (v___x_2001_ == 0)
{
lean_object* v___x_2002_; lean_object* v___x_2003_; 
lean_dec(v_steps_1999_);
lean_dec(v_x_1991_);
v___x_2002_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2003_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2003_, 0, v___x_2002_);
lean_ctor_set(v___x_2003_, 1, v_a_1993_);
return v___x_2003_;
}
else
{
lean_object* v___x_2004_; lean_object* v_calcTk_2005_; lean_object* v___x_2006_; 
v___x_2004_ = lean_unsigned_to_nat(0u);
v_calcTk_2005_ = l_Lean_Syntax_getArg(v_x_1991_, v___x_2004_);
lean_dec(v_x_1991_);
v___x_2006_ = l_Lean_Fmt_fmtCalc(v_calcTk_2005_, v_steps_1999_, v_a_1992_, v_a_1993_);
lean_dec(v_steps_1999_);
return v___x_2006_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTerm___boxed(lean_object* v_x_2007_, lean_object* v_a_2008_, lean_object* v_a_2009_){
_start:
{
lean_object* v_res_2010_; 
v_res_2010_ = l_Lean_Fmt_fmtCalcTerm(v_x_2007_, v_a_2008_, v_a_2009_);
lean_dec_ref(v_a_2008_);
return v_res_2010_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1(){
_start:
{
lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
v___x_2017_ = l_Lean_Fmt_fmtAttribute;
v___x_2018_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTerm___closed__1));
v___x_2019_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__1));
v___x_2020_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCalcTerm___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2017_, v___x_2018_, v___x_2019_, v___x_2020_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___boxed(lean_object* v_a_2023_){
_start:
{
lean_object* v_res_2024_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1();
v_res_2024_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2024_, 0, _res.v0);
}
return v_res_2024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTactic(lean_object* v_x_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_){
_start:
{
lean_object* v___x_2032_; uint8_t v___x_2033_; 
v___x_2032_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTactic___closed__1));
lean_inc(v_x_2029_);
v___x_2033_ = l_Lean_Syntax_isOfKind(v_x_2029_, v___x_2032_);
if (v___x_2033_ == 0)
{
lean_object* v___x_2034_; lean_object* v___x_2035_; 
lean_dec(v_x_2029_);
v___x_2034_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2035_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2035_, 0, v___x_2034_);
lean_ctor_set(v___x_2035_, 1, v_a_2031_);
return v___x_2035_;
}
else
{
lean_object* v___x_2036_; lean_object* v_steps_2037_; lean_object* v___x_2038_; uint8_t v___x_2039_; 
v___x_2036_ = lean_unsigned_to_nat(1u);
v_steps_2037_ = l_Lean_Syntax_getArg(v_x_2029_, v___x_2036_);
v___x_2038_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTerm___closed__3));
lean_inc(v_steps_2037_);
v___x_2039_ = l_Lean_Syntax_isOfKind(v_steps_2037_, v___x_2038_);
if (v___x_2039_ == 0)
{
lean_object* v___x_2040_; lean_object* v___x_2041_; 
lean_dec(v_steps_2037_);
lean_dec(v_x_2029_);
v___x_2040_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2041_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2041_, 0, v___x_2040_);
lean_ctor_set(v___x_2041_, 1, v_a_2031_);
return v___x_2041_;
}
else
{
lean_object* v___x_2042_; lean_object* v_calcTk_2043_; lean_object* v___x_2044_; 
v___x_2042_ = lean_unsigned_to_nat(0u);
v_calcTk_2043_ = l_Lean_Syntax_getArg(v_x_2029_, v___x_2042_);
lean_dec(v_x_2029_);
v___x_2044_ = l_Lean_Fmt_fmtCalc(v_calcTk_2043_, v_steps_2037_, v_a_2030_, v_a_2031_);
lean_dec(v_steps_2037_);
return v___x_2044_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTactic___boxed(lean_object* v_x_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_){
_start:
{
lean_object* v_res_2048_; 
v_res_2048_ = l_Lean_Fmt_fmtCalcTactic(v_x_2045_, v_a_2046_, v_a_2047_);
lean_dec_ref(v_a_2046_);
return v_res_2048_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1(){
_start:
{
lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; 
v___x_2055_ = l_Lean_Fmt_fmtAttribute;
v___x_2056_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTactic___closed__1));
v___x_2057_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__1));
v___x_2058_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCalcTactic___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2055_, v___x_2056_, v___x_2057_, v___x_2058_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___boxed(lean_object* v_a_2061_){
_start:
{
lean_object* v_res_2062_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1();
v_res_2062_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2062_, 0, _res.v0);
}
return v_res_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCalc(lean_object* v_x_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_){
_start:
{
lean_object* v___x_2070_; uint8_t v___x_2071_; 
v___x_2070_ = ((lean_object*)(l_Lean_Fmt_fmtConvCalc___closed__1));
lean_inc(v_x_2067_);
v___x_2071_ = l_Lean_Syntax_isOfKind(v_x_2067_, v___x_2070_);
if (v___x_2071_ == 0)
{
lean_object* v___x_2072_; lean_object* v___x_2073_; 
lean_dec(v_x_2067_);
v___x_2072_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2073_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2073_, 0, v___x_2072_);
lean_ctor_set(v___x_2073_, 1, v_a_2069_);
return v___x_2073_;
}
else
{
lean_object* v___x_2074_; lean_object* v_steps_2075_; lean_object* v___x_2076_; uint8_t v___x_2077_; 
v___x_2074_ = lean_unsigned_to_nat(1u);
v_steps_2075_ = l_Lean_Syntax_getArg(v_x_2067_, v___x_2074_);
v___x_2076_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTerm___closed__3));
lean_inc(v_steps_2075_);
v___x_2077_ = l_Lean_Syntax_isOfKind(v_steps_2075_, v___x_2076_);
if (v___x_2077_ == 0)
{
lean_object* v___x_2078_; lean_object* v___x_2079_; 
lean_dec(v_steps_2075_);
lean_dec(v_x_2067_);
v___x_2078_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2079_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2079_, 0, v___x_2078_);
lean_ctor_set(v___x_2079_, 1, v_a_2069_);
return v___x_2079_;
}
else
{
lean_object* v___x_2080_; lean_object* v_calcTk_2081_; lean_object* v___x_2082_; 
v___x_2080_ = lean_unsigned_to_nat(0u);
v_calcTk_2081_ = l_Lean_Syntax_getArg(v_x_2067_, v___x_2080_);
lean_dec(v_x_2067_);
v___x_2082_ = l_Lean_Fmt_fmtCalc(v_calcTk_2081_, v_steps_2075_, v_a_2068_, v_a_2069_);
lean_dec(v_steps_2075_);
return v___x_2082_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCalc___boxed(lean_object* v_x_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_){
_start:
{
lean_object* v_res_2086_; 
v_res_2086_ = l_Lean_Fmt_fmtConvCalc(v_x_2083_, v_a_2084_, v_a_2085_);
lean_dec_ref(v_a_2084_);
return v_res_2086_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1(){
_start:
{
lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
v___x_2093_ = l_Lean_Fmt_fmtAttribute;
v___x_2094_ = ((lean_object*)(l_Lean_Fmt_fmtConvCalc___closed__1));
v___x_2095_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__1));
v___x_2096_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvCalc___boxed), 3, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2093_, v___x_2094_, v___x_2095_, v___x_2096_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___boxed(lean_object* v_a_2099_){
_start:
{
lean_object* v_res_2100_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1();
v_res_2100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2100_, 0, _res.v0);
}
return v_res_2100_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Formatters_Lean_Parser_Term(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_Formatters_Init_NotationExtra(uint8_t builtin) {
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
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtTimes = _init_l_Lean_Fmt_fmtTimes();
lean_mark_persistent(l_Lean_Fmt_fmtTimes);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtSigmaTimes = _init_l_Lean_Fmt_fmtSigmaTimes();
lean_mark_persistent(l_Lean_Fmt_fmtSigmaTimes);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtTimes_x27 = _init_l_Lean_Fmt_fmtTimes_x27();
lean_mark_persistent(l_Lean_Fmt_fmtTimes_x27);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtPSigmaTimes = _init_l_Lean_Fmt_fmtPSigmaTimes();
lean_mark_persistent(l_Lean_Fmt_fmtPSigmaTimes);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtUnifConstraint = _init_l_Lean_Fmt_fmtUnifConstraint();
lean_mark_persistent(l_Lean_Fmt_fmtUnifConstraint);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init_NotationExtra(uint8_t builtin);
lean_object* runtime_initialize_Init_Notation(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_Formatters_Init_NotationExtra(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init_NotationExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Formatters_Lean_Parser_Term(uint8_t builtin);
lean_object* initialize_Init_NotationExtra(uint8_t builtin);
lean_object* initialize_Init_Notation(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_CommonFormatters(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_Formatters_Init_NotationExtra(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Formatters_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_NotationExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Notation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_CommonFormatters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Formatters_Init_NotationExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_Formatters_Init_NotationExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_Formatters_Init_NotationExtra(builtin);
}
#ifdef __cplusplus
}
#endif
