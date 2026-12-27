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
lean_object* l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1(){
_start:
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_283_ = l_Lean_Fmt_fmtAttribute;
v___x_284_ = ((lean_object*)(l_Lean_Fmt_fmtTermMatches___closed__2));
v___x_285_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___closed__2));
v___x_286_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTermMatches___boxed), 3, 0);
v___x_287_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_283_, v___x_284_, v___x_285_, v___x_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1___boxed(lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
v_res_289_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1();
return v_res_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnbracketedExplicitBinders(lean_object* v_x_298_, lean_object* v_a_299_, lean_object* v_a_300_){
_start:
{
lean_object* v___x_301_; uint8_t v___x_302_; 
v___x_301_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1));
lean_inc(v_x_298_);
v___x_302_ = l_Lean_Syntax_isOfKind(v_x_298_, v___x_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; lean_object* v___x_304_; 
lean_dec(v_x_298_);
v___x_303_ = l_Lean_Fmt_Error_partialFormatter;
v___x_304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_303_);
lean_ctor_set(v___x_304_, 1, v_a_300_);
return v___x_304_;
}
else
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v_typeAscriptionTk_x3f_308_; lean_object* v_type_x3f_309_; lean_object* v___y_310_; lean_object* v___y_311_; lean_object* v___x_317_; lean_object* v___x_318_; uint8_t v___x_319_; 
v___x_305_ = lean_unsigned_to_nat(0u);
v___x_306_ = l_Lean_Syntax_getArg(v_x_298_, v___x_305_);
v___x_317_ = lean_unsigned_to_nat(1u);
v___x_318_ = l_Lean_Syntax_getArg(v_x_298_, v___x_317_);
lean_dec(v_x_298_);
v___x_319_ = l_Lean_Syntax_isNone(v___x_318_);
if (v___x_319_ == 0)
{
lean_object* v___x_320_; uint8_t v___x_321_; 
v___x_320_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_318_);
v___x_321_ = l_Lean_Syntax_matchesNull(v___x_318_, v___x_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; lean_object* v___x_323_; 
lean_dec(v___x_318_);
lean_dec(v___x_306_);
v___x_322_ = l_Lean_Fmt_Error_partialFormatter;
v___x_323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
lean_ctor_set(v___x_323_, 1, v_a_300_);
return v___x_323_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_324_; lean_object* v_type_x3f_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v_typeAscriptionTk_x3f_324_ = l_Lean_Syntax_getArg(v___x_318_, v___x_305_);
v_type_x3f_325_ = l_Lean_Syntax_getArg(v___x_318_, v___x_317_);
lean_dec(v___x_318_);
v___x_326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_326_, 0, v_typeAscriptionTk_x3f_324_);
v___x_327_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_327_, 0, v_type_x3f_325_);
v_typeAscriptionTk_x3f_308_ = v___x_326_;
v_type_x3f_309_ = v___x_327_;
v___y_310_ = v_a_299_;
v___y_311_ = v_a_300_;
goto v___jp_307_;
}
}
else
{
lean_object* v___x_328_; 
lean_dec(v___x_318_);
v___x_328_ = lean_box(0);
v_typeAscriptionTk_x3f_308_ = v___x_328_;
v_type_x3f_309_ = v___x_328_;
v___y_310_ = v_a_299_;
v___y_311_ = v_a_300_;
goto v___jp_307_;
}
v___jp_307_:
{
lean_object* v_ids_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v_ids_312_ = l_Lean_Syntax_getArgs(v___x_306_);
lean_dec(v___x_306_);
v___x_313_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2));
v___x_314_ = lean_box(0);
v___x_315_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__3));
v___x_316_ = l_Lean_Fmt_fmtBinder(v___x_313_, v_ids_312_, v___x_313_, v_typeAscriptionTk_x3f_308_, v_type_x3f_309_, v___x_314_, v___x_313_, v___x_315_, v___y_310_, v___y_311_);
return v___x_316_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnbracketedExplicitBinders___boxed(lean_object* v_x_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
lean_object* v_res_332_; 
v_res_332_ = l_Lean_Fmt_fmtUnbracketedExplicitBinders(v_x_329_, v_a_330_, v_a_331_);
lean_dec_ref(v_a_330_);
return v_res_332_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1(){
_start:
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_339_ = l_Lean_Fmt_fmtAttribute;
v___x_340_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1));
v___x_341_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___closed__1));
v___x_342_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___boxed), 3, 0);
v___x_343_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_339_, v___x_340_, v___x_341_, v___x_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1___boxed(lean_object* v_a_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1();
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBracketedExplicitBinders(lean_object* v_x_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
lean_object* v___x_353_; uint8_t v___x_354_; 
v___x_353_ = ((lean_object*)(l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1));
lean_inc(v_x_350_);
v___x_354_ = l_Lean_Syntax_isOfKind(v_x_350_, v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; 
lean_dec(v_x_350_);
v___x_355_ = l_Lean_Fmt_Error_partialFormatter;
v___x_356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_356_, 0, v___x_355_);
lean_ctor_set(v___x_356_, 1, v_a_352_);
return v___x_356_;
}
else
{
lean_object* v___x_357_; lean_object* v_lbTk_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v_typeAscriptionTk_362_; lean_object* v___x_363_; lean_object* v_type_364_; lean_object* v___x_365_; lean_object* v_rbTk_366_; lean_object* v_ids_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_357_ = lean_unsigned_to_nat(0u);
v_lbTk_358_ = l_Lean_Syntax_getArg(v_x_350_, v___x_357_);
v___x_359_ = lean_unsigned_to_nat(1u);
v___x_360_ = l_Lean_Syntax_getArg(v_x_350_, v___x_359_);
v___x_361_ = lean_unsigned_to_nat(2u);
v_typeAscriptionTk_362_ = l_Lean_Syntax_getArg(v_x_350_, v___x_361_);
v___x_363_ = lean_unsigned_to_nat(3u);
v_type_364_ = l_Lean_Syntax_getArg(v_x_350_, v___x_363_);
v___x_365_ = lean_unsigned_to_nat(4u);
v_rbTk_366_ = l_Lean_Syntax_getArg(v_x_350_, v___x_365_);
lean_dec(v_x_350_);
v_ids_367_ = l_Lean_Syntax_getArgs(v___x_360_);
lean_dec(v___x_360_);
v___x_368_ = lean_mk_empty_array_with_capacity(v___x_359_);
lean_inc_ref(v___x_368_);
v___x_369_ = lean_array_push(v___x_368_, v_lbTk_358_);
v___x_370_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2));
v___x_371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_371_, 0, v_typeAscriptionTk_362_);
v___x_372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_372_, 0, v_type_364_);
v___x_373_ = lean_box(0);
v___x_374_ = lean_array_push(v___x_368_, v_rbTk_366_);
v___x_375_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__3));
v___x_376_ = l_Lean_Fmt_fmtBinder(v___x_369_, v_ids_367_, v___x_370_, v___x_371_, v___x_372_, v___x_373_, v___x_374_, v___x_375_, v_a_351_, v_a_352_);
return v___x_376_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBracketedExplicitBinders___boxed(lean_object* v_x_377_, lean_object* v_a_378_, lean_object* v_a_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l_Lean_Fmt_fmtBracketedExplicitBinders(v_x_377_, v_a_378_, v_a_379_);
lean_dec_ref(v_a_378_);
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1(){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_387_ = l_Lean_Fmt_fmtAttribute;
v___x_388_ = ((lean_object*)(l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1));
v___x_389_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___closed__1));
v___x_390_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtBracketedExplicitBinders___boxed), 3, 0);
v___x_391_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_387_, v___x_388_, v___x_389_, v___x_390_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1___boxed(lean_object* v_a_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1();
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_explicitBindersToGroup_spec__0(size_t v_sz_394_, size_t v_i_395_, lean_object* v_bs_396_){
_start:
{
uint8_t v___x_397_; 
v___x_397_ = lean_usize_dec_lt(v_i_395_, v_sz_394_);
if (v___x_397_ == 0)
{
lean_object* v___x_398_; 
v___x_398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_398_, 0, v_bs_396_);
return v___x_398_;
}
else
{
lean_object* v_v_399_; lean_object* v___x_400_; uint8_t v___x_401_; 
v_v_399_ = lean_array_uget(v_bs_396_, v_i_395_);
v___x_400_ = ((lean_object*)(l_Lean_Fmt_fmtBracketedExplicitBinders___closed__1));
lean_inc(v_v_399_);
v___x_401_ = l_Lean_Syntax_isOfKind(v_v_399_, v___x_400_);
if (v___x_401_ == 0)
{
lean_object* v___x_402_; 
lean_dec(v_v_399_);
lean_dec_ref(v_bs_396_);
v___x_402_ = lean_box(0);
return v___x_402_;
}
else
{
lean_object* v___x_403_; lean_object* v_bs_x27_404_; size_t v___x_405_; size_t v___x_406_; lean_object* v___x_407_; 
v___x_403_ = lean_unsigned_to_nat(0u);
v_bs_x27_404_ = lean_array_uset(v_bs_396_, v_i_395_, v___x_403_);
v___x_405_ = ((size_t)1ULL);
v___x_406_ = lean_usize_add(v_i_395_, v___x_405_);
v___x_407_ = lean_array_uset(v_bs_x27_404_, v_i_395_, v_v_399_);
v_i_395_ = v___x_406_;
v_bs_396_ = v___x_407_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_explicitBindersToGroup_spec__0___boxed(lean_object* v_sz_409_, lean_object* v_i_410_, lean_object* v_bs_411_){
_start:
{
size_t v_sz_boxed_412_; size_t v_i_boxed_413_; lean_object* v_res_414_; 
v_sz_boxed_412_ = lean_unbox_usize(v_sz_409_);
lean_dec(v_sz_409_);
v_i_boxed_413_ = lean_unbox_usize(v_i_410_);
lean_dec(v_i_410_);
v_res_414_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_explicitBindersToGroup_spec__0(v_sz_boxed_412_, v_i_boxed_413_, v_bs_411_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_explicitBindersToGroup(lean_object* v_bs_419_){
_start:
{
lean_object* v___x_420_; uint8_t v___x_421_; 
v___x_420_ = ((lean_object*)(l_Lean_Fmt_explicitBindersToGroup___closed__1));
lean_inc(v_bs_419_);
v___x_421_ = l_Lean_Syntax_isOfKind(v_bs_419_, v___x_420_);
if (v___x_421_ == 0)
{
lean_object* v___x_422_; 
lean_dec(v_bs_419_);
v___x_422_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2));
return v___x_422_;
}
else
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; uint8_t v___x_426_; 
v___x_423_ = lean_unsigned_to_nat(0u);
v___x_424_ = l_Lean_Syntax_getArg(v_bs_419_, v___x_423_);
lean_dec(v_bs_419_);
v___x_425_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__1));
lean_inc(v___x_424_);
v___x_426_ = l_Lean_Syntax_isOfKind(v___x_424_, v___x_425_);
if (v___x_426_ == 0)
{
lean_object* v___x_427_; size_t v_sz_428_; size_t v___x_429_; lean_object* v___x_430_; 
v___x_427_ = l_Lean_Syntax_getArgs(v___x_424_);
lean_dec(v___x_424_);
v_sz_428_ = lean_array_size(v___x_427_);
v___x_429_ = ((size_t)0ULL);
v___x_430_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_explicitBindersToGroup_spec__0(v_sz_428_, v___x_429_, v___x_427_);
if (!lean_is_scalar(v___x_430_))
{
lean_object* v_val_432_; 
v_val_432_ = lean_ctor_get(v___x_430_, 0);
lean_inc(v_val_432_);
lean_dec_ref_known(v___x_430_, 1);
return v_val_432_;
}
else
{
lean_object* v___x_431_; 
v___x_431_ = ((lean_object*)(l_Lean_Fmt_fmtUnbracketedExplicitBinders___closed__2));
return v___x_431_;
}
}
else
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_433_ = lean_unsigned_to_nat(1u);
v___x_434_ = lean_mk_empty_array_with_capacity(v___x_433_);
v___x_435_ = lean_array_push(v___x_434_, v___x_424_);
return v___x_435_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExists(lean_object* v_x_439_){
_start:
{
lean_object* v___x_440_; uint8_t v___x_441_; 
v___x_440_ = ((lean_object*)(l_Lean_Fmt_fmtExists___closed__1));
lean_inc(v_x_439_);
v___x_441_ = l_Lean_Syntax_isOfKind(v_x_439_, v___x_440_);
if (v___x_441_ == 0)
{
lean_object* v___x_442_; 
lean_dec(v_x_439_);
v___x_442_ = lean_box(0);
return v___x_442_;
}
else
{
lean_object* v___x_443_; lean_object* v_bs_444_; lean_object* v___x_445_; uint8_t v___x_446_; 
v___x_443_ = lean_unsigned_to_nat(1u);
v_bs_444_ = l_Lean_Syntax_getArg(v_x_439_, v___x_443_);
v___x_445_ = ((lean_object*)(l_Lean_Fmt_explicitBindersToGroup___closed__1));
lean_inc(v_bs_444_);
v___x_446_ = l_Lean_Syntax_isOfKind(v_bs_444_, v___x_445_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; 
lean_dec(v_bs_444_);
lean_dec(v_x_439_);
v___x_447_ = lean_box(0);
return v___x_447_;
}
else
{
lean_object* v___x_448_; lean_object* v_exTk_449_; lean_object* v___x_450_; lean_object* v_commaTk_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_448_ = lean_unsigned_to_nat(0u);
v_exTk_449_ = l_Lean_Syntax_getArg(v_x_439_, v___x_448_);
v___x_450_ = lean_unsigned_to_nat(2u);
v_commaTk_451_ = l_Lean_Syntax_getArg(v_x_439_, v___x_450_);
v___x_452_ = lean_unsigned_to_nat(3u);
v___x_453_ = l_Lean_Syntax_getArg(v_x_439_, v___x_452_);
lean_dec(v_x_439_);
v___x_454_ = l_Lean_Fmt_explicitBindersToGroup(v_bs_444_);
v___x_455_ = lean_mk_empty_array_with_capacity(v___x_443_);
lean_inc_ref(v___x_455_);
v___x_456_ = lean_array_push(v___x_455_, v___x_454_);
v___x_457_ = lean_array_push(v___x_455_, v___x_456_);
v___x_458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_458_, 0, v___x_457_);
v___x_459_ = lean_box(0);
v___x_460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_460_, 0, v_exTk_449_);
lean_ctor_set(v___x_460_, 1, v___x_458_);
lean_ctor_set(v___x_460_, 2, v___x_459_);
lean_ctor_set(v___x_460_, 3, v___x_459_);
lean_ctor_set(v___x_460_, 4, v_commaTk_451_);
v___x_461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_461_, 0, v___x_460_);
lean_ctor_set(v___x_461_, 1, v___x_453_);
v___x_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_462_, 0, v___x_461_);
return v___x_462_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1(){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_469_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_470_ = ((lean_object*)(l_Lean_Fmt_fmtExists___closed__1));
v___x_471_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___closed__1));
v___x_472_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExists), 1, 0);
v___x_473_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_469_, v___x_470_, v___x_471_, v___x_472_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1___boxed(lean_object* v_a_474_){
_start:
{
lean_object* v_res_475_; 
v_res_475_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1();
return v_res_475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtExistsKeyword(lean_object* v_x_479_){
_start:
{
lean_object* v___x_480_; uint8_t v___x_481_; 
v___x_480_ = ((lean_object*)(l_Lean_Fmt_fmtExistsKeyword___closed__1));
lean_inc(v_x_479_);
v___x_481_ = l_Lean_Syntax_isOfKind(v_x_479_, v___x_480_);
if (v___x_481_ == 0)
{
lean_object* v___x_482_; 
lean_dec(v_x_479_);
v___x_482_ = lean_box(0);
return v___x_482_;
}
else
{
lean_object* v___x_483_; lean_object* v_bs_484_; lean_object* v___x_485_; uint8_t v___x_486_; 
v___x_483_ = lean_unsigned_to_nat(1u);
v_bs_484_ = l_Lean_Syntax_getArg(v_x_479_, v___x_483_);
v___x_485_ = ((lean_object*)(l_Lean_Fmt_explicitBindersToGroup___closed__1));
lean_inc(v_bs_484_);
v___x_486_ = l_Lean_Syntax_isOfKind(v_bs_484_, v___x_485_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; 
lean_dec(v_bs_484_);
lean_dec(v_x_479_);
v___x_487_ = lean_box(0);
return v___x_487_;
}
else
{
lean_object* v___x_488_; lean_object* v_existsTk_489_; lean_object* v___x_490_; lean_object* v_commaTk_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
v___x_488_ = lean_unsigned_to_nat(0u);
v_existsTk_489_ = l_Lean_Syntax_getArg(v_x_479_, v___x_488_);
v___x_490_ = lean_unsigned_to_nat(2u);
v_commaTk_491_ = l_Lean_Syntax_getArg(v_x_479_, v___x_490_);
v___x_492_ = lean_unsigned_to_nat(3u);
v___x_493_ = l_Lean_Syntax_getArg(v_x_479_, v___x_492_);
lean_dec(v_x_479_);
v___x_494_ = l_Lean_Fmt_explicitBindersToGroup(v_bs_484_);
v___x_495_ = lean_mk_empty_array_with_capacity(v___x_483_);
lean_inc_ref(v___x_495_);
v___x_496_ = lean_array_push(v___x_495_, v___x_494_);
v___x_497_ = lean_array_push(v___x_495_, v___x_496_);
v___x_498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
v___x_499_ = lean_box(0);
v___x_500_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_500_, 0, v_existsTk_489_);
lean_ctor_set(v___x_500_, 1, v___x_498_);
lean_ctor_set(v___x_500_, 2, v___x_499_);
lean_ctor_set(v___x_500_, 3, v___x_499_);
lean_ctor_set(v___x_500_, 4, v_commaTk_491_);
v___x_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_501_, 0, v___x_500_);
lean_ctor_set(v___x_501_, 1, v___x_493_);
v___x_502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_502_, 0, v___x_501_);
return v___x_502_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1(){
_start:
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_509_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_510_ = ((lean_object*)(l_Lean_Fmt_fmtExistsKeyword___closed__1));
v___x_511_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___closed__1));
v___x_512_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtExistsKeyword), 1, 0);
v___x_513_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_509_, v___x_510_, v___x_511_, v___x_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1___boxed(lean_object* v_a_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1();
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSigma(lean_object* v_x_519_){
_start:
{
lean_object* v___x_520_; uint8_t v___x_521_; 
v___x_520_ = ((lean_object*)(l_Lean_Fmt_fmtSigma___closed__1));
lean_inc(v_x_519_);
v___x_521_ = l_Lean_Syntax_isOfKind(v_x_519_, v___x_520_);
if (v___x_521_ == 0)
{
lean_object* v___x_522_; 
lean_dec(v_x_519_);
v___x_522_ = lean_box(0);
return v___x_522_;
}
else
{
lean_object* v___x_523_; lean_object* v_bs_524_; lean_object* v___x_525_; uint8_t v___x_526_; 
v___x_523_ = lean_unsigned_to_nat(1u);
v_bs_524_ = l_Lean_Syntax_getArg(v_x_519_, v___x_523_);
v___x_525_ = ((lean_object*)(l_Lean_Fmt_explicitBindersToGroup___closed__1));
lean_inc(v_bs_524_);
v___x_526_ = l_Lean_Syntax_isOfKind(v_bs_524_, v___x_525_);
if (v___x_526_ == 0)
{
lean_object* v___x_527_; 
lean_dec(v_bs_524_);
lean_dec(v_x_519_);
v___x_527_ = lean_box(0);
return v___x_527_;
}
else
{
lean_object* v___x_528_; lean_object* v_sigmaTk_529_; lean_object* v___x_530_; lean_object* v_commaTk_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_528_ = lean_unsigned_to_nat(0u);
v_sigmaTk_529_ = l_Lean_Syntax_getArg(v_x_519_, v___x_528_);
v___x_530_ = lean_unsigned_to_nat(2u);
v_commaTk_531_ = l_Lean_Syntax_getArg(v_x_519_, v___x_530_);
v___x_532_ = lean_unsigned_to_nat(3u);
v___x_533_ = l_Lean_Syntax_getArg(v_x_519_, v___x_532_);
lean_dec(v_x_519_);
v___x_534_ = l_Lean_Fmt_explicitBindersToGroup(v_bs_524_);
v___x_535_ = lean_mk_empty_array_with_capacity(v___x_523_);
lean_inc_ref(v___x_535_);
v___x_536_ = lean_array_push(v___x_535_, v___x_534_);
v___x_537_ = lean_array_push(v___x_535_, v___x_536_);
v___x_538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_538_, 0, v___x_537_);
v___x_539_ = lean_box(0);
v___x_540_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_540_, 0, v_sigmaTk_529_);
lean_ctor_set(v___x_540_, 1, v___x_538_);
lean_ctor_set(v___x_540_, 2, v___x_539_);
lean_ctor_set(v___x_540_, 3, v___x_539_);
lean_ctor_set(v___x_540_, 4, v_commaTk_531_);
v___x_541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_541_, 0, v___x_540_);
lean_ctor_set(v___x_541_, 1, v___x_533_);
v___x_542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_542_, 0, v___x_541_);
return v___x_542_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1(){
_start:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_549_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_550_ = ((lean_object*)(l_Lean_Fmt_fmtSigma___closed__1));
v___x_551_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___closed__1));
v___x_552_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSigma), 1, 0);
v___x_553_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_549_, v___x_550_, v___x_551_, v___x_552_);
return v___x_553_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1___boxed(lean_object* v_a_554_){
_start:
{
lean_object* v_res_555_; 
v_res_555_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1();
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPSigma(lean_object* v_x_559_){
_start:
{
lean_object* v___x_560_; uint8_t v___x_561_; 
v___x_560_ = ((lean_object*)(l_Lean_Fmt_fmtPSigma___closed__1));
lean_inc(v_x_559_);
v___x_561_ = l_Lean_Syntax_isOfKind(v_x_559_, v___x_560_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; 
lean_dec(v_x_559_);
v___x_562_ = lean_box(0);
return v___x_562_;
}
else
{
lean_object* v___x_563_; lean_object* v_bs_564_; lean_object* v___x_565_; uint8_t v___x_566_; 
v___x_563_ = lean_unsigned_to_nat(1u);
v_bs_564_ = l_Lean_Syntax_getArg(v_x_559_, v___x_563_);
v___x_565_ = ((lean_object*)(l_Lean_Fmt_explicitBindersToGroup___closed__1));
lean_inc(v_bs_564_);
v___x_566_ = l_Lean_Syntax_isOfKind(v_bs_564_, v___x_565_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; 
lean_dec(v_bs_564_);
lean_dec(v_x_559_);
v___x_567_ = lean_box(0);
return v___x_567_;
}
else
{
lean_object* v___x_568_; lean_object* v_psigmaTk_569_; lean_object* v___x_570_; lean_object* v_commaTk_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_568_ = lean_unsigned_to_nat(0u);
v_psigmaTk_569_ = l_Lean_Syntax_getArg(v_x_559_, v___x_568_);
v___x_570_ = lean_unsigned_to_nat(2u);
v_commaTk_571_ = l_Lean_Syntax_getArg(v_x_559_, v___x_570_);
v___x_572_ = lean_unsigned_to_nat(3u);
v___x_573_ = l_Lean_Syntax_getArg(v_x_559_, v___x_572_);
lean_dec(v_x_559_);
v___x_574_ = l_Lean_Fmt_explicitBindersToGroup(v_bs_564_);
v___x_575_ = lean_mk_empty_array_with_capacity(v___x_563_);
lean_inc_ref(v___x_575_);
v___x_576_ = lean_array_push(v___x_575_, v___x_574_);
v___x_577_ = lean_array_push(v___x_575_, v___x_576_);
v___x_578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_578_, 0, v___x_577_);
v___x_579_ = lean_box(0);
v___x_580_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_580_, 0, v_psigmaTk_569_);
lean_ctor_set(v___x_580_, 1, v___x_578_);
lean_ctor_set(v___x_580_, 2, v___x_579_);
lean_ctor_set(v___x_580_, 3, v___x_579_);
lean_ctor_set(v___x_580_, 4, v_commaTk_571_);
v___x_581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_581_, 0, v___x_580_);
lean_ctor_set(v___x_581_, 1, v___x_573_);
v___x_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
return v___x_582_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1(){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_589_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_590_ = ((lean_object*)(l_Lean_Fmt_fmtPSigma___closed__1));
v___x_591_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___closed__1));
v___x_592_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPSigma), 1, 0);
v___x_593_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_589_, v___x_590_, v___x_591_, v___x_592_);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1___boxed(lean_object* v_a_594_){
_start:
{
lean_object* v_res_595_; 
v_res_595_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1();
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_596_, lean_object* v_x_597_){
_start:
{
if (!lean_is_scalar(v_x_597_))
{
lean_object* v_key_598_; lean_object* v_value_599_; lean_object* v_tail_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_626_; 
v_key_598_ = lean_ctor_get(v_x_597_, 0);
v_value_599_ = lean_ctor_get(v_x_597_, 1);
v_tail_600_ = lean_ctor_get(v_x_597_, 2);
v_isSharedCheck_626_ = !lean_is_exclusive(v_x_597_);
if (v_isSharedCheck_626_ == 0)
{
v___x_602_ = v_x_597_;
v_isShared_603_ = v_isSharedCheck_626_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_tail_600_);
lean_inc(v_value_599_);
lean_inc(v_key_598_);
lean_dec(v_x_597_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_626_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
lean_object* v___x_604_; uint64_t v___y_606_; 
v___x_604_ = lean_array_get_size(v_x_596_);
if (lean_obj_tag(v_key_598_) == 0)
{
uint64_t v___x_624_; 
v___x_624_ = 1723ULL;
v___y_606_ = v___x_624_;
goto v___jp_605_;
}
else
{
uint64_t v_hash_625_; 
v_hash_625_ = lean_ctor_get_uint64(v_key_598_, sizeof(void*)*2);
v___y_606_ = v_hash_625_;
goto v___jp_605_;
}
v___jp_605_:
{
uint64_t v___x_607_; uint64_t v___x_608_; uint64_t v_fold_609_; uint64_t v___x_610_; uint64_t v___x_611_; uint64_t v___x_612_; size_t v___x_613_; size_t v___x_614_; size_t v___x_615_; size_t v___x_616_; size_t v___x_617_; lean_object* v___x_618_; lean_object* v___x_620_; 
v___x_607_ = 32ULL;
v___x_608_ = lean_uint64_shift_right(v___y_606_, v___x_607_);
v_fold_609_ = lean_uint64_xor(v___y_606_, v___x_608_);
v___x_610_ = 16ULL;
v___x_611_ = lean_uint64_shift_right(v_fold_609_, v___x_610_);
v___x_612_ = lean_uint64_xor(v_fold_609_, v___x_611_);
v___x_613_ = lean_uint64_to_usize(v___x_612_);
v___x_614_ = lean_usize_of_nat(v___x_604_);
v___x_615_ = ((size_t)1ULL);
v___x_616_ = lean_usize_sub(v___x_614_, v___x_615_);
v___x_617_ = lean_usize_land(v___x_613_, v___x_616_);
v___x_618_ = lean_array_uget_borrowed(v_x_596_, v___x_617_);
lean_inc(v___x_618_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 2, v___x_618_);
v___x_620_ = v___x_602_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v_key_598_);
lean_ctor_set(v_reuseFailAlloc_623_, 1, v_value_599_);
lean_ctor_set(v_reuseFailAlloc_623_, 2, v___x_618_);
v___x_620_ = v_reuseFailAlloc_623_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
lean_object* v___x_621_; 
v___x_621_ = lean_array_uset(v_x_596_, v___x_617_, v___x_620_);
v_x_596_ = v___x_621_;
v_x_597_ = v_tail_600_;
goto _start;
}
}
}
}
else
{
return v_x_596_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2___redArg(lean_object* v_i_627_, lean_object* v_source_628_, lean_object* v_target_629_){
_start:
{
lean_object* v___x_630_; uint8_t v___x_631_; 
v___x_630_ = lean_array_get_size(v_source_628_);
v___x_631_ = lean_nat_dec_lt(v_i_627_, v___x_630_);
if (v___x_631_ == 0)
{
lean_dec_ref(v_source_628_);
lean_dec(v_i_627_);
return v_target_629_;
}
else
{
lean_object* v_xs_632_; lean_object* v_es_633_; lean_object* v___x_634_; lean_object* v_source_635_; lean_object* v_target_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v_xs_632_ = lean_ensure_exclusive_array(v_source_628_);
v_es_633_ = lean_array_fget_borrowed(v_xs_632_, v_i_627_);
v___x_634_ = lean_box(0);
v_source_635_ = lean_array_fset_exclusive_no_dec(v_xs_632_, v_i_627_, v___x_634_);
v_target_636_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2_spec__3___redArg(v_target_629_, v_es_633_);
v___x_637_ = lean_unsigned_to_nat(1u);
v___x_638_ = lean_nat_add(v_i_627_, v___x_637_);
lean_dec(v_i_627_);
v_i_627_ = v___x_638_;
v_source_628_ = v_source_635_;
v_target_629_ = v_target_636_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1___redArg(lean_object* v_data_640_){
_start:
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v_nbuckets_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_641_ = lean_array_get_size(v_data_640_);
v___x_642_ = lean_unsigned_to_nat(2u);
v_nbuckets_643_ = lean_nat_mul(v___x_641_, v___x_642_);
v___x_644_ = lean_unsigned_to_nat(0u);
v___x_645_ = lean_box(0);
v___x_646_ = lean_mk_array(v_nbuckets_643_, v___x_645_);
v___x_647_ = lean_array_propagate_mark(v_data_640_, v___x_646_);
v___x_648_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2___redArg(v___x_644_, v_data_640_, v___x_647_);
return v___x_648_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg(lean_object* v_a_649_, lean_object* v_x_650_){
_start:
{
if (!lean_is_scalar(v_x_650_))
{
lean_object* v_key_652_; lean_object* v_tail_653_; uint8_t v___x_654_; 
v_key_652_ = lean_ctor_get(v_x_650_, 0);
v_tail_653_ = lean_ctor_get(v_x_650_, 2);
v___x_654_ = lean_name_eq(v_key_652_, v_a_649_);
if (v___x_654_ == 0)
{
v_x_650_ = v_tail_653_;
goto _start;
}
else
{
return v___x_654_;
}
}
else
{
uint8_t v___x_651_; 
v___x_651_ = 0;
return v___x_651_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg___boxed(lean_object* v_a_656_, lean_object* v_x_657_){
_start:
{
uint8_t v_res_658_; lean_object* v_r_659_; 
v_res_658_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg(v_a_656_, v_x_657_);
lean_dec(v_x_657_);
lean_dec(v_a_656_);
v_r_659_ = lean_box(v_res_658_);
return v_r_659_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(lean_object* v_m_660_, lean_object* v_a_661_, lean_object* v_b_662_){
_start:
{
lean_object* v_size_663_; lean_object* v_buckets_664_; lean_object* v___x_665_; uint64_t v___y_667_; 
v_size_663_ = lean_ctor_get(v_m_660_, 0);
v_buckets_664_ = lean_ctor_get(v_m_660_, 1);
v___x_665_ = lean_array_get_size(v_buckets_664_);
if (lean_obj_tag(v_a_661_) == 0)
{
uint64_t v___x_704_; 
v___x_704_ = 1723ULL;
v___y_667_ = v___x_704_;
goto v___jp_666_;
}
else
{
uint64_t v_hash_705_; 
v_hash_705_ = lean_ctor_get_uint64(v_a_661_, sizeof(void*)*2);
v___y_667_ = v_hash_705_;
goto v___jp_666_;
}
v___jp_666_:
{
uint64_t v___x_668_; uint64_t v___x_669_; uint64_t v_fold_670_; uint64_t v___x_671_; uint64_t v___x_672_; uint64_t v___x_673_; size_t v___x_674_; size_t v___x_675_; size_t v___x_676_; size_t v___x_677_; size_t v___x_678_; lean_object* v_bkt_679_; uint8_t v___x_680_; 
v___x_668_ = 32ULL;
v___x_669_ = lean_uint64_shift_right(v___y_667_, v___x_668_);
v_fold_670_ = lean_uint64_xor(v___y_667_, v___x_669_);
v___x_671_ = 16ULL;
v___x_672_ = lean_uint64_shift_right(v_fold_670_, v___x_671_);
v___x_673_ = lean_uint64_xor(v_fold_670_, v___x_672_);
v___x_674_ = lean_uint64_to_usize(v___x_673_);
v___x_675_ = lean_usize_of_nat(v___x_665_);
v___x_676_ = ((size_t)1ULL);
v___x_677_ = lean_usize_sub(v___x_675_, v___x_676_);
v___x_678_ = lean_usize_land(v___x_674_, v___x_677_);
v_bkt_679_ = lean_array_uget_borrowed(v_buckets_664_, v___x_678_);
v___x_680_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg(v_a_661_, v_bkt_679_);
if (v___x_680_ == 0)
{
lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_701_; 
lean_inc_ref(v_buckets_664_);
lean_inc(v_size_663_);
v_isSharedCheck_701_ = !lean_is_exclusive(v_m_660_);
if (v_isSharedCheck_701_ == 0)
{
lean_object* v_unused_702_; lean_object* v_unused_703_; 
v_unused_702_ = lean_ctor_get(v_m_660_, 1);
lean_dec(v_unused_702_);
v_unused_703_ = lean_ctor_get(v_m_660_, 0);
lean_dec(v_unused_703_);
v___x_682_ = v_m_660_;
v_isShared_683_ = v_isSharedCheck_701_;
goto v_resetjp_681_;
}
else
{
lean_dec(v_m_660_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_701_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_684_; lean_object* v_size_x27_685_; lean_object* v___x_686_; lean_object* v_buckets_x27_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; uint8_t v___x_693_; 
v___x_684_ = lean_unsigned_to_nat(1u);
v_size_x27_685_ = lean_nat_add(v_size_663_, v___x_684_);
lean_dec(v_size_663_);
lean_inc(v_bkt_679_);
v___x_686_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_686_, 0, v_a_661_);
lean_ctor_set(v___x_686_, 1, v_b_662_);
lean_ctor_set(v___x_686_, 2, v_bkt_679_);
v_buckets_x27_687_ = lean_array_uset(v_buckets_664_, v___x_678_, v___x_686_);
v___x_688_ = lean_unsigned_to_nat(4u);
v___x_689_ = lean_nat_mul(v_size_x27_685_, v___x_688_);
v___x_690_ = lean_unsigned_to_nat(3u);
v___x_691_ = lean_nat_div(v___x_689_, v___x_690_);
lean_dec(v___x_689_);
v___x_692_ = lean_array_get_size(v_buckets_x27_687_);
v___x_693_ = lean_nat_dec_le(v___x_691_, v___x_692_);
lean_dec(v___x_691_);
if (v___x_693_ == 0)
{
lean_object* v_val_694_; lean_object* v___x_696_; 
v_val_694_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1___redArg(v_buckets_x27_687_);
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 1, v_val_694_);
lean_ctor_set(v___x_682_, 0, v_size_x27_685_);
v___x_696_ = v___x_682_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_size_x27_685_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v_val_694_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
else
{
lean_object* v___x_699_; 
if (v_isShared_683_ == 0)
{
lean_ctor_set(v___x_682_, 1, v_buckets_x27_687_);
lean_ctor_set(v___x_682_, 0, v_size_x27_685_);
v___x_699_ = v___x_682_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_700_; 
v_reuseFailAlloc_700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_700_, 0, v_size_x27_685_);
lean_ctor_set(v_reuseFailAlloc_700_, 1, v_buckets_x27_687_);
v___x_699_ = v_reuseFailAlloc_700_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
return v___x_699_;
}
}
}
}
else
{
lean_dec(v_b_662_);
lean_dec(v_a_661_);
return v_m_660_;
}
}
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes___closed__4(void){
_start:
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_714_ = lean_box(0);
v___x_715_ = lean_unsigned_to_nat(16u);
v___x_716_ = lean_mk_array(v___x_715_, v___x_714_);
return v___x_716_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes___closed__5(void){
_start:
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; 
v___x_717_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__4, &l_Lean_Fmt_fmtTimes___closed__4_once, _init_l_Lean_Fmt_fmtTimes___closed__4);
v___x_718_ = lean_unsigned_to_nat(0u);
v___x_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_719_, 0, v___x_718_);
lean_ctor_set(v___x_719_, 1, v___x_717_);
return v___x_719_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes___closed__6(void){
_start:
{
lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_720_ = lean_box(0);
v___x_721_ = ((lean_object*)(l_Lean_Fmt_fmtTimes___closed__3));
v___x_722_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__5, &l_Lean_Fmt_fmtTimes___closed__5_once, _init_l_Lean_Fmt_fmtTimes___closed__5);
v___x_723_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(v___x_722_, v___x_721_, v___x_720_);
return v___x_723_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes___closed__7(void){
_start:
{
lean_object* v___x_724_; lean_object* v___x_725_; uint8_t v___x_726_; lean_object* v___x_727_; 
v___x_724_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__6, &l_Lean_Fmt_fmtTimes___closed__6_once, _init_l_Lean_Fmt_fmtTimes___closed__6);
v___x_725_ = ((lean_object*)(l_Lean_Fmt_fmtTimes___closed__1));
v___x_726_ = 0;
v___x_727_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_727_, 0, v___x_725_);
lean_ctor_set(v___x_727_, 1, v___x_724_);
lean_ctor_set_uint8(v___x_727_, sizeof(void*)*2, v___x_726_);
lean_ctor_set_uint8(v___x_727_, sizeof(void*)*2 + 1, v___x_726_);
return v___x_727_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes(void){
_start:
{
lean_object* v___x_728_; 
v___x_728_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__7, &l_Lean_Fmt_fmtTimes___closed__7_once, _init_l_Lean_Fmt_fmtTimes___closed__7);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0(lean_object* v_00_u03b2_729_, lean_object* v_m_730_, lean_object* v_a_731_, lean_object* v_b_732_){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(v_m_730_, v_a_731_, v_b_732_);
return v___x_733_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0(lean_object* v_00_u03b2_734_, lean_object* v_a_735_, lean_object* v_x_736_){
_start:
{
uint8_t v___x_737_; 
v___x_737_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___redArg(v_a_735_, v_x_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0___boxed(lean_object* v_00_u03b2_738_, lean_object* v_a_739_, lean_object* v_x_740_){
_start:
{
uint8_t v_res_741_; lean_object* v_r_742_; 
v_res_741_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__0(v_00_u03b2_738_, v_a_739_, v_x_740_);
lean_dec(v_x_740_);
lean_dec(v_a_739_);
v_r_742_ = lean_box(v_res_741_);
return v_r_742_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1(lean_object* v_00_u03b2_743_, lean_object* v_data_744_){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1___redArg(v_data_744_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_746_, lean_object* v_i_747_, lean_object* v_source_748_, lean_object* v_target_749_){
_start:
{
lean_object* v___x_750_; 
v___x_750_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2___redArg(v_i_747_, v_source_748_, v_target_749_);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_751_, lean_object* v_x_752_, lean_object* v_x_753_){
_start:
{
lean_object* v___x_754_; 
v___x_754_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0_spec__1_spec__2_spec__3___redArg(v_x_752_, v_x_753_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1(){
_start:
{
lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_764_ = l_Lean_Fmt_infixFmtAttribute;
v___x_765_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__1));
v___x_766_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__3));
v___x_767_ = l_Lean_Fmt_fmtTimes;
v___x_768_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_764_, v___x_765_, v___x_766_, v___x_767_);
return v___x_768_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___boxed(lean_object* v_a_769_){
_start:
{
lean_object* v_res_770_; 
v_res_770_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1();
return v_res_770_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSigmaTimes___closed__2(void){
_start:
{
lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_776_ = lean_box(0);
v___x_777_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1___closed__1));
v___x_778_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__5, &l_Lean_Fmt_fmtTimes___closed__5_once, _init_l_Lean_Fmt_fmtTimes___closed__5);
v___x_779_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(v___x_778_, v___x_777_, v___x_776_);
return v___x_779_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSigmaTimes___closed__3(void){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; uint8_t v___x_782_; lean_object* v___x_783_; 
v___x_780_ = lean_obj_once(&l_Lean_Fmt_fmtSigmaTimes___closed__2, &l_Lean_Fmt_fmtSigmaTimes___closed__2_once, _init_l_Lean_Fmt_fmtSigmaTimes___closed__2);
v___x_781_ = ((lean_object*)(l_Lean_Fmt_fmtSigmaTimes___closed__1));
v___x_782_ = 0;
v___x_783_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_783_, 0, v___x_781_);
lean_ctor_set(v___x_783_, 1, v___x_780_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*2, v___x_782_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*2 + 1, v___x_782_);
return v___x_783_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtSigmaTimes(void){
_start:
{
lean_object* v___x_784_; 
v___x_784_ = lean_obj_once(&l_Lean_Fmt_fmtSigmaTimes___closed__3, &l_Lean_Fmt_fmtSigmaTimes___closed__3_once, _init_l_Lean_Fmt_fmtSigmaTimes___closed__3);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1(){
_start:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_791_ = l_Lean_Fmt_infixFmtAttribute;
v___x_792_ = ((lean_object*)(l_Lean_Fmt_fmtTimes___closed__3));
v___x_793_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___closed__1));
v___x_794_ = l_Lean_Fmt_fmtSigmaTimes;
v___x_795_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_791_, v___x_792_, v___x_793_, v___x_794_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1___boxed(lean_object* v_a_796_){
_start:
{
lean_object* v_res_797_; 
v_res_797_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1();
return v_res_797_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes_x27___closed__2(void){
_start:
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_801_ = lean_box(0);
v___x_802_ = ((lean_object*)(l_Lean_Fmt_fmtTimes_x27___closed__1));
v___x_803_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__5, &l_Lean_Fmt_fmtTimes___closed__5_once, _init_l_Lean_Fmt_fmtTimes___closed__5);
v___x_804_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(v___x_803_, v___x_802_, v___x_801_);
return v___x_804_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes_x27___closed__3(void){
_start:
{
lean_object* v___x_805_; lean_object* v___x_806_; uint8_t v___x_807_; lean_object* v___x_808_; 
v___x_805_ = lean_obj_once(&l_Lean_Fmt_fmtTimes_x27___closed__2, &l_Lean_Fmt_fmtTimes_x27___closed__2_once, _init_l_Lean_Fmt_fmtTimes_x27___closed__2);
v___x_806_ = ((lean_object*)(l_Lean_Fmt_fmtTimes___closed__1));
v___x_807_ = 0;
v___x_808_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_808_, 0, v___x_806_);
lean_ctor_set(v___x_808_, 1, v___x_805_);
lean_ctor_set_uint8(v___x_808_, sizeof(void*)*2, v___x_807_);
lean_ctor_set_uint8(v___x_808_, sizeof(void*)*2 + 1, v___x_807_);
return v___x_808_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtTimes_x27(void){
_start:
{
lean_object* v___x_809_; 
v___x_809_ = lean_obj_once(&l_Lean_Fmt_fmtTimes_x27___closed__3, &l_Lean_Fmt_fmtTimes_x27___closed__3_once, _init_l_Lean_Fmt_fmtTimes_x27___closed__3);
return v___x_809_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1(){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_819_ = l_Lean_Fmt_infixFmtAttribute;
v___x_820_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__1));
v___x_821_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__3));
v___x_822_ = l_Lean_Fmt_fmtTimes_x27;
v___x_823_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_819_, v___x_820_, v___x_821_, v___x_822_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___boxed(lean_object* v_a_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1();
return v_res_825_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPSigmaTimes___closed__0(void){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_826_ = lean_box(0);
v___x_827_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1___closed__1));
v___x_828_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__5, &l_Lean_Fmt_fmtTimes___closed__5_once, _init_l_Lean_Fmt_fmtTimes___closed__5);
v___x_829_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtTimes_spec__0___redArg(v___x_828_, v___x_827_, v___x_826_);
return v___x_829_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPSigmaTimes___closed__1(void){
_start:
{
lean_object* v___x_830_; lean_object* v___x_831_; uint8_t v___x_832_; lean_object* v___x_833_; 
v___x_830_ = lean_obj_once(&l_Lean_Fmt_fmtPSigmaTimes___closed__0, &l_Lean_Fmt_fmtPSigmaTimes___closed__0_once, _init_l_Lean_Fmt_fmtPSigmaTimes___closed__0);
v___x_831_ = ((lean_object*)(l_Lean_Fmt_fmtSigmaTimes___closed__1));
v___x_832_ = 0;
v___x_833_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_833_, 0, v___x_831_);
lean_ctor_set(v___x_833_, 1, v___x_830_);
lean_ctor_set_uint8(v___x_833_, sizeof(void*)*2, v___x_832_);
lean_ctor_set_uint8(v___x_833_, sizeof(void*)*2 + 1, v___x_832_);
return v___x_833_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPSigmaTimes(void){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = lean_obj_once(&l_Lean_Fmt_fmtPSigmaTimes___closed__1, &l_Lean_Fmt_fmtPSigmaTimes___closed__1_once, _init_l_Lean_Fmt_fmtPSigmaTimes___closed__1);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1(){
_start:
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_841_ = l_Lean_Fmt_infixFmtAttribute;
v___x_842_ = ((lean_object*)(l_Lean_Fmt_fmtTimes_x27___closed__1));
v___x_843_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___closed__1));
v___x_844_ = l_Lean_Fmt_fmtPSigmaTimes;
v___x_845_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_841_, v___x_842_, v___x_843_, v___x_844_);
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1___boxed(lean_object* v_a_846_){
_start:
{
lean_object* v_res_847_; 
v_res_847_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1();
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSetNotation(lean_object* v_x_851_, lean_object* v_a_852_, lean_object* v_a_853_){
_start:
{
lean_object* v___x_854_; uint8_t v___x_855_; 
v___x_854_ = ((lean_object*)(l_Lean_Fmt_fmtSetNotation___closed__1));
lean_inc(v_x_851_);
v___x_855_ = l_Lean_Syntax_isOfKind(v_x_851_, v___x_854_);
if (v___x_855_ == 0)
{
lean_object* v___x_856_; lean_object* v___x_857_; 
lean_dec(v_x_851_);
v___x_856_ = l_Lean_Fmt_Error_partialFormatter;
v___x_857_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_857_, 0, v___x_856_);
lean_ctor_set(v___x_857_, 1, v_a_853_);
return v___x_857_;
}
else
{
lean_object* v___x_858_; lean_object* v_lbTk_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v_rbTk_863_; lean_object* v_elems_864_; lean_object* v___x_865_; 
v___x_858_ = lean_unsigned_to_nat(0u);
v_lbTk_859_ = l_Lean_Syntax_getArg(v_x_851_, v___x_858_);
v___x_860_ = lean_unsigned_to_nat(1u);
v___x_861_ = l_Lean_Syntax_getArg(v_x_851_, v___x_860_);
v___x_862_ = lean_unsigned_to_nat(2u);
v_rbTk_863_ = l_Lean_Syntax_getArg(v_x_851_, v___x_862_);
lean_dec(v_x_851_);
v_elems_864_ = l_Lean_Syntax_getArgs(v___x_861_);
lean_dec(v___x_861_);
v___x_865_ = l_Lean_Fmt_fmtArrayLit___redArg(v_lbTk_859_, v_elems_864_, v_rbTk_863_, v_a_852_, v_a_853_);
lean_dec_ref(v_elems_864_);
return v___x_865_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSetNotation___boxed(lean_object* v_x_866_, lean_object* v_a_867_, lean_object* v_a_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_Lean_Fmt_fmtSetNotation(v_x_866_, v_a_867_, v_a_868_);
lean_dec_ref(v_a_867_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1(){
_start:
{
lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; 
v___x_876_ = l_Lean_Fmt_fmtAttribute;
v___x_877_ = ((lean_object*)(l_Lean_Fmt_fmtSetNotation___closed__1));
v___x_878_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___closed__1));
v___x_879_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSetNotation___boxed), 3, 0);
v___x_880_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_876_, v___x_877_, v___x_878_, v___x_879_);
return v___x_880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1___boxed(lean_object* v_a_881_){
_start:
{
lean_object* v_res_882_; 
v_res_882_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1();
return v_res_882_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtUnifConstraint___closed__2(void){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v___x_889_; uint8_t v___x_890_; lean_object* v___x_891_; 
v___x_887_ = lean_obj_once(&l_Lean_Fmt_fmtTimes___closed__5, &l_Lean_Fmt_fmtTimes___closed__5_once, _init_l_Lean_Fmt_fmtTimes___closed__5);
v___x_888_ = ((lean_object*)(l_Lean_Fmt_fmtUnifConstraint___closed__1));
v___x_889_ = 0;
v___x_890_ = 1;
v___x_891_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_891_, 0, v___x_888_);
lean_ctor_set(v___x_891_, 1, v___x_887_);
lean_ctor_set_uint8(v___x_891_, sizeof(void*)*2, v___x_890_);
lean_ctor_set_uint8(v___x_891_, sizeof(void*)*2 + 1, v___x_889_);
return v___x_891_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtUnifConstraint(void){
_start:
{
lean_object* v___x_892_; 
v___x_892_ = lean_obj_once(&l_Lean_Fmt_fmtUnifConstraint___closed__2, &l_Lean_Fmt_fmtUnifConstraint___closed__2_once, _init_l_Lean_Fmt_fmtUnifConstraint___closed__2);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1(){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v___x_903_ = l_Lean_Fmt_infixFmtAttribute;
v___x_904_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1));
v___x_905_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__3));
v___x_906_ = l_Lean_Fmt_fmtUnifConstraint;
v___x_907_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_903_, v___x_904_, v___x_905_, v___x_906_);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___boxed(lean_object* v_a_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1();
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4(size_t v_sz_910_, size_t v_i_911_, lean_object* v_bs_912_){
_start:
{
uint8_t v___x_913_; 
v___x_913_ = lean_usize_dec_lt(v_i_911_, v_sz_910_);
if (v___x_913_ == 0)
{
return v_bs_912_;
}
else
{
lean_object* v_v_914_; lean_object* v___x_915_; lean_object* v_bs_x27_916_; size_t v___x_917_; size_t v___x_918_; lean_object* v___x_919_; 
v_v_914_ = lean_array_uget(v_bs_912_, v_i_911_);
v___x_915_ = lean_unsigned_to_nat(0u);
v_bs_x27_916_ = lean_array_uset(v_bs_912_, v_i_911_, v___x_915_);
v___x_917_ = ((size_t)1ULL);
v___x_918_ = lean_usize_add(v_i_911_, v___x_917_);
v___x_919_ = lean_array_uset(v_bs_x27_916_, v_i_911_, v_v_914_);
v_i_911_ = v___x_918_;
v_bs_912_ = v___x_919_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4___boxed(lean_object* v_sz_921_, lean_object* v_i_922_, lean_object* v_bs_923_){
_start:
{
size_t v_sz_boxed_924_; size_t v_i_boxed_925_; lean_object* v_res_926_; 
v_sz_boxed_924_ = lean_unbox_usize(v_sz_921_);
lean_dec(v_sz_921_);
v_i_boxed_925_ = lean_unbox_usize(v_i_922_);
lean_dec(v_i_922_);
v_res_926_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4(v_sz_boxed_924_, v_i_boxed_925_, v_bs_923_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2(size_t v_sz_927_, size_t v_i_928_, lean_object* v_bs_929_){
_start:
{
uint8_t v___x_930_; 
v___x_930_ = lean_usize_dec_lt(v_i_928_, v_sz_927_);
if (v___x_930_ == 0)
{
return v_bs_929_;
}
else
{
lean_object* v_v_931_; lean_object* v_fst_932_; lean_object* v___x_933_; lean_object* v_bs_x27_934_; size_t v___x_935_; size_t v___x_936_; lean_object* v___x_937_; 
v_v_931_ = lean_array_uget_borrowed(v_bs_929_, v_i_928_);
v_fst_932_ = lean_ctor_get(v_v_931_, 0);
lean_inc(v_fst_932_);
v___x_933_ = lean_unsigned_to_nat(0u);
v_bs_x27_934_ = lean_array_uset(v_bs_929_, v_i_928_, v___x_933_);
v___x_935_ = ((size_t)1ULL);
v___x_936_ = lean_usize_add(v_i_928_, v___x_935_);
v___x_937_ = lean_array_uset(v_bs_x27_934_, v_i_928_, v_fst_932_);
v_i_928_ = v___x_936_;
v_bs_929_ = v___x_937_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2___boxed(lean_object* v_sz_939_, lean_object* v_i_940_, lean_object* v_bs_941_){
_start:
{
size_t v_sz_boxed_942_; size_t v_i_boxed_943_; lean_object* v_res_944_; 
v_sz_boxed_942_ = lean_unbox_usize(v_sz_939_);
lean_dec(v_sz_939_);
v_i_boxed_943_ = lean_unbox_usize(v_i_940_);
lean_dec(v_i_940_);
v_res_944_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2(v_sz_boxed_942_, v_i_boxed_943_, v_bs_941_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1(size_t v_sz_945_, size_t v_i_946_, lean_object* v_bs_947_){
_start:
{
uint8_t v___x_948_; 
v___x_948_ = lean_usize_dec_lt(v_i_946_, v_sz_945_);
if (v___x_948_ == 0)
{
return v_bs_947_;
}
else
{
lean_object* v_v_949_; lean_object* v_snd_950_; lean_object* v___x_951_; lean_object* v_bs_x27_952_; size_t v___x_953_; size_t v___x_954_; lean_object* v___x_955_; 
v_v_949_ = lean_array_uget_borrowed(v_bs_947_, v_i_946_);
v_snd_950_ = lean_ctor_get(v_v_949_, 1);
lean_inc(v_snd_950_);
v___x_951_ = lean_unsigned_to_nat(0u);
v_bs_x27_952_ = lean_array_uset(v_bs_947_, v_i_946_, v___x_951_);
v___x_953_ = ((size_t)1ULL);
v___x_954_ = lean_usize_add(v_i_946_, v___x_953_);
v___x_955_ = lean_array_uset(v_bs_x27_952_, v_i_946_, v_snd_950_);
v_i_946_ = v___x_954_;
v_bs_947_ = v___x_955_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1___boxed(lean_object* v_sz_957_, lean_object* v_i_958_, lean_object* v_bs_959_){
_start:
{
size_t v_sz_boxed_960_; size_t v_i_boxed_961_; lean_object* v_res_962_; 
v_sz_boxed_960_ = lean_unbox_usize(v_sz_957_);
lean_dec(v_sz_957_);
v_i_boxed_961_ = lean_unbox_usize(v_i_958_);
lean_dec(v_i_958_);
v_res_962_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1(v_sz_boxed_960_, v_i_boxed_961_, v_bs_959_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0(size_t v_sz_967_, size_t v_i_968_, lean_object* v_bs_969_){
_start:
{
uint8_t v___x_970_; 
v___x_970_ = lean_usize_dec_lt(v_i_968_, v_sz_967_);
if (v___x_970_ == 0)
{
lean_object* v___x_971_; 
v___x_971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_971_, 0, v_bs_969_);
return v___x_971_;
}
else
{
lean_object* v_v_972_; lean_object* v___x_973_; uint8_t v___x_974_; 
v_v_972_ = lean_array_uget(v_bs_969_, v_i_968_);
v___x_973_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___closed__1));
lean_inc(v_v_972_);
v___x_974_ = l_Lean_Syntax_isOfKind(v_v_972_, v___x_973_);
if (v___x_974_ == 0)
{
lean_object* v___x_975_; 
lean_dec(v_v_972_);
lean_dec_ref(v_bs_969_);
v___x_975_ = lean_box(0);
return v___x_975_;
}
else
{
lean_object* v___x_976_; lean_object* v_constraints_977_; lean_object* v___x_978_; uint8_t v___x_979_; 
v___x_976_ = lean_unsigned_to_nat(0u);
v_constraints_977_ = l_Lean_Syntax_getArg(v_v_972_, v___x_976_);
v___x_978_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1));
lean_inc(v_constraints_977_);
v___x_979_ = l_Lean_Syntax_isOfKind(v_constraints_977_, v___x_978_);
if (v___x_979_ == 0)
{
lean_object* v___x_980_; 
lean_dec(v_constraints_977_);
lean_dec(v_v_972_);
lean_dec_ref(v_bs_969_);
v___x_980_ = lean_box(0);
return v___x_980_;
}
else
{
lean_object* v___x_981_; lean_object* v_bs_x27_982_; lean_object* v_commaTks_984_; lean_object* v___x_990_; uint8_t v___x_991_; 
v___x_981_ = lean_unsigned_to_nat(1u);
v_bs_x27_982_ = lean_array_uset(v_bs_969_, v_i_968_, v___x_976_);
v___x_990_ = l_Lean_Syntax_getArg(v_v_972_, v___x_981_);
lean_dec(v_v_972_);
v___x_991_ = l_Lean_Syntax_isNone(v___x_990_);
if (v___x_991_ == 0)
{
uint8_t v___x_992_; 
lean_inc(v___x_990_);
v___x_992_ = l_Lean_Syntax_matchesNull(v___x_990_, v___x_981_);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; 
lean_dec(v___x_990_);
lean_dec_ref(v_bs_x27_982_);
lean_dec(v_constraints_977_);
v___x_993_ = lean_box(0);
return v___x_993_;
}
else
{
lean_object* v_commaTks_994_; lean_object* v___x_995_; 
v_commaTks_994_ = l_Lean_Syntax_getArg(v___x_990_, v___x_976_);
lean_dec(v___x_990_);
v___x_995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_995_, 0, v_commaTks_994_);
v_commaTks_984_ = v___x_995_;
goto v___jp_983_;
}
}
else
{
lean_object* v___x_996_; 
lean_dec(v___x_990_);
v___x_996_ = lean_box(0);
v_commaTks_984_ = v___x_996_;
goto v___jp_983_;
}
v___jp_983_:
{
lean_object* v___x_985_; size_t v___x_986_; size_t v___x_987_; lean_object* v___x_988_; 
v___x_985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_985_, 0, v_constraints_977_);
lean_ctor_set(v___x_985_, 1, v_commaTks_984_);
v___x_986_ = ((size_t)1ULL);
v___x_987_ = lean_usize_add(v_i_968_, v___x_986_);
v___x_988_ = lean_array_uset(v_bs_x27_982_, v_i_968_, v___x_985_);
v_i_968_ = v___x_987_;
v_bs_969_ = v___x_988_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0___boxed(lean_object* v_sz_997_, lean_object* v_i_998_, lean_object* v_bs_999_){
_start:
{
size_t v_sz_boxed_1000_; size_t v_i_boxed_1001_; lean_object* v_res_1002_; 
v_sz_boxed_1000_ = lean_unbox_usize(v_sz_997_);
lean_dec(v_sz_997_);
v_i_boxed_1001_ = lean_unbox_usize(v_i_998_);
lean_dec(v_i_998_);
v_res_1002_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0(v_sz_boxed_1000_, v_i_boxed_1001_, v_bs_999_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3(size_t v_sz_1003_, size_t v_i_1004_, lean_object* v_bs_1005_){
_start:
{
uint8_t v___x_1006_; 
v___x_1006_ = lean_usize_dec_lt(v_i_1004_, v_sz_1003_);
if (v___x_1006_ == 0)
{
return v_bs_1005_;
}
else
{
lean_object* v_v_1007_; lean_object* v___x_1008_; lean_object* v_bs_x27_1009_; size_t v___x_1010_; size_t v___x_1011_; lean_object* v___x_1012_; 
v_v_1007_ = lean_array_uget(v_bs_1005_, v_i_1004_);
v___x_1008_ = lean_unsigned_to_nat(0u);
v_bs_x27_1009_ = lean_array_uset(v_bs_1005_, v_i_1004_, v___x_1008_);
v___x_1010_ = ((size_t)1ULL);
v___x_1011_ = lean_usize_add(v_i_1004_, v___x_1010_);
v___x_1012_ = lean_array_uset(v_bs_x27_1009_, v_i_1004_, v_v_1007_);
v_i_1004_ = v___x_1011_;
v_bs_1005_ = v___x_1012_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3___boxed(lean_object* v_sz_1014_, lean_object* v_i_1015_, lean_object* v_bs_1016_){
_start:
{
size_t v_sz_boxed_1017_; size_t v_i_boxed_1018_; lean_object* v_res_1019_; 
v_sz_boxed_1017_ = lean_unbox_usize(v_sz_1014_);
lean_dec(v_sz_1014_);
v_i_boxed_1018_ = lean_unbox_usize(v_i_1015_);
lean_dec(v_i_1015_);
v_res_1019_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3(v_sz_boxed_1017_, v_i_boxed_1018_, v_bs_1016_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnifHint(lean_object* v_x_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_){
_start:
{
lean_object* v___x_1046_; uint8_t v___x_1047_; lean_object* v___y_1049_; lean_object* v___y_1050_; lean_object* v___y_1051_; lean_object* v___y_1052_; lean_object* v___y_1053_; lean_object* v___y_1054_; lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v___y_1059_; lean_object* v___y_1060_; size_t v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1115_; lean_object* v___y_1116_; lean_object* v___y_1117_; lean_object* v___y_1118_; lean_object* v___y_1119_; lean_object* v___y_1120_; lean_object* v___y_1121_; lean_object* v___y_1122_; lean_object* v___y_1123_; lean_object* v___y_1124_; lean_object* v___y_1125_; size_t v___y_1126_; lean_object* v___y_1127_; lean_object* v___y_1128_; lean_object* v___y_1145_; lean_object* v___y_1146_; lean_object* v___y_1147_; lean_object* v___y_1148_; lean_object* v_declId_x3f_1149_; lean_object* v___y_1150_; lean_object* v___y_1151_; 
v___x_1046_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__1));
lean_inc(v_x_1043_);
v___x_1047_ = l_Lean_Syntax_isOfKind(v_x_1043_, v___x_1046_);
if (v___x_1047_ == 0)
{
lean_object* v___x_1185_; lean_object* v___x_1186_; 
lean_dec(v_x_1043_);
v___x_1185_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1186_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1185_);
lean_ctor_set(v___x_1186_, 1, v_a_1045_);
return v___x_1186_;
}
else
{
lean_object* v___x_1187_; lean_object* v_docComment_x3f_1189_; lean_object* v___y_1190_; lean_object* v___y_1191_; lean_object* v___x_1213_; uint8_t v___x_1214_; 
v___x_1187_ = lean_unsigned_to_nat(0u);
v___x_1213_ = l_Lean_Syntax_getArg(v_x_1043_, v___x_1187_);
v___x_1214_ = l_Lean_Syntax_isNone(v___x_1213_);
if (v___x_1214_ == 0)
{
lean_object* v___x_1215_; uint8_t v___x_1216_; 
v___x_1215_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1213_);
v___x_1216_ = l_Lean_Syntax_matchesNull(v___x_1213_, v___x_1215_);
if (v___x_1216_ == 0)
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
lean_dec(v___x_1213_);
lean_dec(v_x_1043_);
v___x_1217_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1218_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1217_);
lean_ctor_set(v___x_1218_, 1, v_a_1045_);
return v___x_1218_;
}
else
{
lean_object* v_docComment_x3f_1219_; lean_object* v___x_1220_; uint8_t v___x_1221_; 
v_docComment_x3f_1219_ = l_Lean_Syntax_getArg(v___x_1213_, v___x_1187_);
lean_dec(v___x_1213_);
v___x_1220_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__11));
lean_inc(v_docComment_x3f_1219_);
v___x_1221_ = l_Lean_Syntax_isOfKind(v_docComment_x3f_1219_, v___x_1220_);
if (v___x_1221_ == 0)
{
lean_object* v___x_1222_; lean_object* v___x_1223_; 
lean_dec(v_docComment_x3f_1219_);
lean_dec(v_x_1043_);
v___x_1222_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1223_, 0, v___x_1222_);
lean_ctor_set(v___x_1223_, 1, v_a_1045_);
return v___x_1223_;
}
else
{
lean_object* v___x_1224_; 
v___x_1224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1224_, 0, v_docComment_x3f_1219_);
v_docComment_x3f_1189_ = v___x_1224_;
v___y_1190_ = v_a_1044_;
v___y_1191_ = v_a_1045_;
goto v___jp_1188_;
}
}
}
else
{
lean_object* v___x_1225_; 
lean_dec(v___x_1213_);
v___x_1225_ = lean_box(0);
v_docComment_x3f_1189_ = v___x_1225_;
v___y_1190_ = v_a_1044_;
v___y_1191_ = v_a_1045_;
goto v___jp_1188_;
}
v___jp_1188_:
{
lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; uint8_t v___x_1195_; 
v___x_1192_ = lean_unsigned_to_nat(1u);
v___x_1193_ = l_Lean_Syntax_getArg(v_x_1043_, v___x_1192_);
v___x_1194_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__6));
lean_inc(v___x_1193_);
v___x_1195_ = l_Lean_Syntax_isOfKind(v___x_1193_, v___x_1194_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; lean_object* v___x_1197_; 
lean_dec(v___x_1193_);
lean_dec(v_docComment_x3f_1189_);
lean_dec(v_x_1043_);
v___x_1196_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1197_, 0, v___x_1196_);
lean_ctor_set(v___x_1197_, 1, v___y_1191_);
return v___x_1197_;
}
else
{
lean_object* v___x_1198_; lean_object* v_unifHintTk_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; uint8_t v___x_1202_; 
v___x_1198_ = lean_unsigned_to_nat(2u);
v_unifHintTk_1199_ = l_Lean_Syntax_getArg(v_x_1043_, v___x_1198_);
v___x_1200_ = lean_unsigned_to_nat(3u);
v___x_1201_ = l_Lean_Syntax_getArg(v_x_1043_, v___x_1200_);
v___x_1202_ = l_Lean_Syntax_isNone(v___x_1201_);
if (v___x_1202_ == 0)
{
uint8_t v___x_1203_; 
lean_inc(v___x_1201_);
v___x_1203_ = l_Lean_Syntax_matchesNull(v___x_1201_, v___x_1192_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; lean_object* v___x_1205_; 
lean_dec(v___x_1201_);
lean_dec(v_unifHintTk_1199_);
lean_dec(v___x_1193_);
lean_dec(v_docComment_x3f_1189_);
lean_dec(v_x_1043_);
v___x_1204_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1205_, 0, v___x_1204_);
lean_ctor_set(v___x_1205_, 1, v___y_1191_);
return v___x_1205_;
}
else
{
lean_object* v_declId_x3f_1206_; lean_object* v___x_1207_; uint8_t v___x_1208_; 
v_declId_x3f_1206_ = l_Lean_Syntax_getArg(v___x_1201_, v___x_1187_);
lean_dec(v___x_1201_);
v___x_1207_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__8));
lean_inc(v_declId_x3f_1206_);
v___x_1208_ = l_Lean_Syntax_isOfKind(v_declId_x3f_1206_, v___x_1207_);
if (v___x_1208_ == 0)
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
lean_dec(v_declId_x3f_1206_);
lean_dec(v_unifHintTk_1199_);
lean_dec(v___x_1193_);
lean_dec(v_docComment_x3f_1189_);
lean_dec(v_x_1043_);
v___x_1209_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1209_);
lean_ctor_set(v___x_1210_, 1, v___y_1191_);
return v___x_1210_;
}
else
{
lean_object* v___x_1211_; 
v___x_1211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1211_, 0, v_declId_x3f_1206_);
v___y_1145_ = v___x_1198_;
v___y_1146_ = v_docComment_x3f_1189_;
v___y_1147_ = v___x_1193_;
v___y_1148_ = v_unifHintTk_1199_;
v_declId_x3f_1149_ = v___x_1211_;
v___y_1150_ = v___y_1190_;
v___y_1151_ = v___y_1191_;
goto v___jp_1144_;
}
}
}
else
{
lean_object* v___x_1212_; 
lean_dec(v___x_1201_);
v___x_1212_ = lean_box(0);
v___y_1145_ = v___x_1198_;
v___y_1146_ = v_docComment_x3f_1189_;
v___y_1147_ = v___x_1193_;
v___y_1148_ = v_unifHintTk_1199_;
v_declId_x3f_1149_ = v___x_1212_;
v___y_1150_ = v___y_1190_;
v___y_1151_ = v___y_1191_;
goto v___jp_1144_;
}
}
}
}
v___jp_1048_:
{
size_t v_sz_1063_; lean_object* v___x_1064_; size_t v_sz_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; 
v_sz_1063_ = lean_array_size(v___y_1057_);
v___x_1064_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3(v_sz_1063_, v___y_1061_, v___y_1057_);
v_sz_1065_ = lean_array_size(v___x_1064_);
v___x_1066_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4(v_sz_1065_, v___y_1061_, v___x_1064_);
lean_inc_n(v___y_1053_, 2);
v___x_1067_ = l_Lean_Fmt_fmtDeclarationSignature(v___y_1059_, v___y_1053_, v___y_1062_, v___x_1066_, v___y_1053_, v___y_1053_, v___y_1051_, v___y_1058_);
if (lean_ptr_tag(v___x_1067_) == 0)
{
lean_object* v_a_1068_; lean_object* v_a_1069_; lean_object* v___x_1070_; 
v_a_1068_ = lean_ctor_get(v___x_1067_, 0);
lean_inc(v_a_1068_);
v_a_1069_ = lean_ctor_get(v___x_1067_, 1);
lean_inc(v_a_1069_);
lean_dec_ref_known(v___x_1067_, 2);
v___x_1070_ = l_Lean_Fmt_fmt(v___y_1052_, v___y_1051_, v_a_1069_);
if (lean_ptr_tag(v___x_1070_) == 0)
{
lean_object* v_a_1071_; lean_object* v_a_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v_a_1071_ = lean_ctor_get(v___x_1070_, 0);
lean_inc(v_a_1071_);
v_a_1072_ = lean_ctor_get(v___x_1070_, 1);
lean_inc(v_a_1072_);
lean_dec_ref_known(v___x_1070_, 2);
v___x_1073_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___redArg(v___y_1054_, v___y_1060_);
lean_dec_ref(v___y_1060_);
lean_dec_ref(v___y_1054_);
v___x_1074_ = l_Lean_Fmt_fmtTSepArray___redArg(v___x_1073_, v___y_1051_, v_a_1072_);
if (lean_ptr_tag(v___x_1074_) == 0)
{
lean_object* v_a_1075_; lean_object* v_a_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; 
v_a_1075_ = lean_ctor_get(v___x_1074_, 0);
lean_inc(v_a_1075_);
v_a_1076_ = lean_ctor_get(v___x_1074_, 1);
lean_inc(v_a_1076_);
lean_dec_ref_known(v___x_1074_, 2);
v___x_1077_ = l_Lean_Syntax_getArg(v_x_1043_, v___y_1049_);
lean_dec(v_x_1043_);
v___x_1078_ = l_Lean_Fmt_fmtAtomic(v___x_1077_, v___y_1051_, v_a_1076_);
if (lean_ptr_tag(v___x_1078_) == 0)
{
lean_object* v_a_1079_; lean_object* v_a_1080_; lean_object* v___x_1081_; 
v_a_1079_ = lean_ctor_get(v___x_1078_, 0);
lean_inc(v_a_1079_);
v_a_1080_ = lean_ctor_get(v___x_1078_, 1);
lean_inc(v_a_1080_);
lean_dec_ref_known(v___x_1078_, 2);
v___x_1081_ = l_Lean_Fmt_fmt(v___y_1056_, v___y_1051_, v_a_1080_);
if (lean_ptr_tag(v___x_1081_) == 0)
{
lean_object* v_a_1082_; lean_object* v_a_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1104_; 
v_a_1082_ = lean_ctor_get(v___x_1081_, 0);
v_a_1083_ = lean_ctor_get(v___x_1081_, 1);
v_isSharedCheck_1104_ = !lean_is_exclusive(v___x_1081_);
if (v_isSharedCheck_1104_ == 0)
{
v___x_1085_ = v___x_1081_;
v_isShared_1086_ = v_isSharedCheck_1104_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_a_1083_);
lean_inc(v_a_1082_);
lean_dec(v___x_1081_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1104_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
lean_object* v___x_1087_; uint8_t v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1102_; 
v___x_1087_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__2));
v___x_1088_ = 0;
v___x_1089_ = l_Lean_Fmt_Layouts_sepLines(v___x_1087_, v_a_1075_, v___x_1088_);
lean_dec(v_a_1075_);
v___x_1090_ = lean_unsigned_to_nat(3u);
v___x_1091_ = lean_mk_empty_array_with_capacity(v___x_1090_);
v___x_1092_ = lean_array_push(v___x_1091_, v___x_1089_);
v___x_1093_ = lean_array_push(v___x_1092_, v_a_1079_);
v___x_1094_ = lean_array_push(v___x_1093_, v_a_1082_);
v___x_1095_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_1094_, v___x_1047_);
lean_dec_ref(v___x_1094_);
v___x_1096_ = l_Lean_Fmt_Layouts_whereDeclaration(v_a_1068_, v_a_1071_, v___x_1095_);
v___x_1097_ = lean_mk_empty_array_with_capacity(v___y_1050_);
v___x_1098_ = lean_array_push(v___x_1097_, v___y_1055_);
v___x_1099_ = lean_array_push(v___x_1098_, v___x_1096_);
v___x_1100_ = l_Lean_Fmt_Layouts_lines(v___x_1099_);
lean_dec_ref(v___x_1099_);
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 0, v___x_1100_);
v___x_1102_ = v___x_1085_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1103_; 
v_reuseFailAlloc_1103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1103_, 0, v___x_1100_);
lean_ctor_set(v_reuseFailAlloc_1103_, 1, v_a_1083_);
v___x_1102_ = v_reuseFailAlloc_1103_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
return v___x_1102_;
}
}
}
else
{
lean_dec(v_a_1079_);
lean_dec(v_a_1075_);
lean_dec(v_a_1071_);
lean_dec(v_a_1068_);
lean_dec_ref(v___y_1055_);
return v___x_1081_;
}
}
else
{
lean_dec(v_a_1075_);
lean_dec(v_a_1071_);
lean_dec(v_a_1068_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
return v___x_1078_;
}
}
else
{
lean_object* v_a_1105_; lean_object* v_a_1106_; lean_object* v___x_1108_; uint8_t v_isShared_1109_; uint8_t v_isSharedCheck_1113_; 
lean_dec(v_a_1071_);
lean_dec(v_a_1068_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v_x_1043_);
v_a_1105_ = lean_ctor_get(v___x_1074_, 0);
v_a_1106_ = lean_ctor_get(v___x_1074_, 1);
v_isSharedCheck_1113_ = !lean_is_exclusive(v___x_1074_);
if (v_isSharedCheck_1113_ == 0)
{
v___x_1108_ = v___x_1074_;
v_isShared_1109_ = v_isSharedCheck_1113_;
goto v_resetjp_1107_;
}
else
{
lean_inc(v_a_1106_);
lean_inc(v_a_1105_);
lean_dec(v___x_1074_);
v___x_1108_ = lean_box(0);
v_isShared_1109_ = v_isSharedCheck_1113_;
goto v_resetjp_1107_;
}
v_resetjp_1107_:
{
lean_object* v___x_1111_; 
if (v_isShared_1109_ == 0)
{
v___x_1111_ = v___x_1108_;
goto v_reusejp_1110_;
}
else
{
lean_object* v_reuseFailAlloc_1112_; 
v_reuseFailAlloc_1112_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1112_, 0, v_a_1105_);
lean_ctor_set(v_reuseFailAlloc_1112_, 1, v_a_1106_);
v___x_1111_ = v_reuseFailAlloc_1112_;
goto v_reusejp_1110_;
}
v_reusejp_1110_:
{
return v___x_1111_;
}
}
}
}
else
{
lean_dec(v_a_1068_);
lean_dec_ref(v___y_1060_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec(v_x_1043_);
return v___x_1070_;
}
}
else
{
lean_dec_ref(v___y_1060_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec(v___y_1052_);
lean_dec(v_x_1043_);
return v___x_1067_;
}
}
v___jp_1114_:
{
lean_object* v___x_1129_; 
v___x_1129_ = l_Lean_Fmt_fmt_x3f(v___y_1128_, v___y_1117_, v___y_1122_);
if (lean_ptr_tag(v___x_1129_) == 0)
{
lean_object* v_a_1130_; lean_object* v_a_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
v_a_1130_ = lean_ctor_get(v___x_1129_, 0);
lean_inc(v_a_1130_);
v_a_1131_ = lean_ctor_get(v___x_1129_, 1);
lean_inc(v_a_1131_);
lean_dec_ref_known(v___x_1129_, 2);
v___x_1132_ = lean_mk_empty_array_with_capacity(v___y_1116_);
v___x_1133_ = lean_array_push(v___x_1132_, v___y_1120_);
v___x_1134_ = lean_array_push(v___x_1133_, v___y_1127_);
v___x_1135_ = lean_box(0);
if (!lean_is_scalar(v___y_1124_))
{
lean_object* v_val_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1143_; 
v_val_1136_ = lean_ctor_get(v___y_1124_, 0);
v_isSharedCheck_1143_ = !lean_is_exclusive(v___y_1124_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_1138_ = v___y_1124_;
v_isShared_1139_ = v_isSharedCheck_1143_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_val_1136_);
lean_dec(v___y_1124_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1143_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v___x_1141_; 
if (v_isShared_1139_ == 0)
{
v___x_1141_ = v___x_1138_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v_val_1136_);
v___x_1141_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
v___y_1049_ = v___y_1115_;
v___y_1050_ = v___y_1116_;
v___y_1051_ = v___y_1117_;
v___y_1052_ = v___y_1118_;
v___y_1053_ = v___x_1135_;
v___y_1054_ = v___y_1119_;
v___y_1055_ = v_a_1130_;
v___y_1056_ = v___y_1121_;
v___y_1057_ = v___y_1123_;
v___y_1058_ = v_a_1131_;
v___y_1059_ = v___x_1134_;
v___y_1060_ = v___y_1125_;
v___y_1061_ = v___y_1126_;
v___y_1062_ = v___x_1141_;
goto v___jp_1048_;
}
}
}
else
{
v___y_1049_ = v___y_1115_;
v___y_1050_ = v___y_1116_;
v___y_1051_ = v___y_1117_;
v___y_1052_ = v___y_1118_;
v___y_1053_ = v___x_1135_;
v___y_1054_ = v___y_1119_;
v___y_1055_ = v_a_1130_;
v___y_1056_ = v___y_1121_;
v___y_1057_ = v___y_1123_;
v___y_1058_ = v_a_1131_;
v___y_1059_ = v___x_1134_;
v___y_1060_ = v___y_1125_;
v___y_1061_ = v___y_1126_;
v___y_1062_ = v___x_1135_;
goto v___jp_1048_;
}
}
else
{
lean_dec(v___y_1127_);
lean_dec_ref(v___y_1125_);
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec_ref(v___y_1119_);
lean_dec(v___y_1118_);
lean_dec(v_x_1043_);
return v___x_1129_;
}
}
v___jp_1144_:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; size_t v_sz_1155_; size_t v___x_1156_; lean_object* v___x_1157_; 
v___x_1152_ = lean_unsigned_to_nat(6u);
v___x_1153_ = l_Lean_Syntax_getArg(v_x_1043_, v___x_1152_);
v___x_1154_ = l_Lean_Syntax_getArgs(v___x_1153_);
lean_dec(v___x_1153_);
v_sz_1155_ = lean_array_size(v___x_1154_);
v___x_1156_ = ((size_t)0ULL);
v___x_1157_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__0(v_sz_1155_, v___x_1156_, v___x_1154_);
if (!lean_is_scalar(v___x_1157_))
{
lean_object* v_val_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; uint8_t v___x_1164_; 
v_val_1160_ = lean_ctor_get(v___x_1157_, 0);
lean_inc(v_val_1160_);
lean_dec_ref_known(v___x_1157_, 1);
v___x_1161_ = lean_unsigned_to_nat(8u);
v___x_1162_ = l_Lean_Syntax_getArg(v_x_1043_, v___x_1161_);
v___x_1163_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1___closed__1));
lean_inc(v___x_1162_);
v___x_1164_ = l_Lean_Syntax_isOfKind(v___x_1162_, v___x_1163_);
if (v___x_1164_ == 0)
{
lean_object* v___x_1165_; lean_object* v___x_1166_; 
lean_dec(v___x_1162_);
lean_dec(v_val_1160_);
lean_dec(v_declId_x3f_1149_);
lean_dec(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec(v___y_1146_);
lean_dec(v_x_1043_);
v___x_1165_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1166_, 0, v___x_1165_);
lean_ctor_set(v___x_1166_, 1, v___y_1151_);
return v___x_1166_;
}
else
{
size_t v_sz_1167_; lean_object* v_commaTks_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v_whereTk_1172_; lean_object* v_constraints_1173_; lean_object* v___x_1174_; lean_object* v_binders_1175_; 
v_sz_1167_ = lean_array_size(v_val_1160_);
lean_inc(v_val_1160_);
v_commaTks_1168_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1(v_sz_1167_, v___x_1156_, v_val_1160_);
v___x_1169_ = lean_unsigned_to_nat(4u);
v___x_1170_ = l_Lean_Syntax_getArg(v_x_1043_, v___x_1169_);
v___x_1171_ = lean_unsigned_to_nat(5u);
v_whereTk_1172_ = l_Lean_Syntax_getArg(v_x_1043_, v___x_1171_);
v_constraints_1173_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2(v_sz_1167_, v___x_1156_, v_val_1160_);
v___x_1174_ = lean_unsigned_to_nat(7u);
v_binders_1175_ = l_Lean_Syntax_getArgs(v___x_1170_);
lean_dec(v___x_1170_);
if (!lean_is_scalar(v___y_1146_))
{
lean_object* v_val_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1184_; 
v_val_1177_ = lean_ctor_get(v___y_1146_, 0);
v_isSharedCheck_1184_ = !lean_is_exclusive(v___y_1146_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1179_ = v___y_1146_;
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_val_1177_);
lean_dec(v___y_1146_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1182_; 
if (v_isShared_1180_ == 0)
{
v___x_1182_ = v___x_1179_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v_val_1177_);
v___x_1182_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
v___y_1115_ = v___x_1174_;
v___y_1116_ = v___y_1145_;
v___y_1117_ = v___y_1150_;
v___y_1118_ = v_whereTk_1172_;
v___y_1119_ = v_constraints_1173_;
v___y_1120_ = v___y_1147_;
v___y_1121_ = v___x_1162_;
v___y_1122_ = v___y_1151_;
v___y_1123_ = v_binders_1175_;
v___y_1124_ = v_declId_x3f_1149_;
v___y_1125_ = v_commaTks_1168_;
v___y_1126_ = v___x_1156_;
v___y_1127_ = v___y_1148_;
v___y_1128_ = v___x_1182_;
goto v___jp_1114_;
}
}
}
else
{
lean_object* v___x_1176_; 
v___x_1176_ = lean_box(0);
v___y_1115_ = v___x_1174_;
v___y_1116_ = v___y_1145_;
v___y_1117_ = v___y_1150_;
v___y_1118_ = v_whereTk_1172_;
v___y_1119_ = v_constraints_1173_;
v___y_1120_ = v___y_1147_;
v___y_1121_ = v___x_1162_;
v___y_1122_ = v___y_1151_;
v___y_1123_ = v_binders_1175_;
v___y_1124_ = v_declId_x3f_1149_;
v___y_1125_ = v_commaTks_1168_;
v___y_1126_ = v___x_1156_;
v___y_1127_ = v___y_1148_;
v___y_1128_ = v___x_1176_;
goto v___jp_1114_;
}
}
}
else
{
lean_object* v___x_1158_; lean_object* v___x_1159_; 
lean_dec(v_declId_x3f_1149_);
lean_dec(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec(v___y_1146_);
lean_dec(v_x_1043_);
v___x_1158_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
lean_ctor_set(v___x_1159_, 1, v___y_1151_);
return v___x_1159_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtUnifHint___boxed(lean_object* v_x_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v_res_1229_; 
v_res_1229_ = l_Lean_Fmt_fmtUnifHint(v_x_1226_, v_a_1227_, v_a_1228_);
lean_dec_ref(v_a_1227_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1(){
_start:
{
lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; 
v___x_1236_ = l_Lean_Fmt_fmtAttribute;
v___x_1237_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__1));
v___x_1238_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___closed__1));
v___x_1239_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtUnifHint___boxed), 3, 0);
v___x_1240_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1236_, v___x_1237_, v___x_1238_, v___x_1239_);
return v___x_1240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1___boxed(lean_object* v_a_1241_){
_start:
{
lean_object* v_res_1242_; 
v_res_1242_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1();
return v_res_1242_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0(size_t v_sz_1246_, size_t v_i_1247_, lean_object* v_bs_1248_){
_start:
{
uint8_t v___x_1249_; 
v___x_1249_ = lean_usize_dec_lt(v_i_1247_, v_sz_1246_);
if (v___x_1249_ == 0)
{
lean_object* v___x_1250_; 
v___x_1250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1250_, 0, v_bs_1248_);
return v___x_1250_;
}
else
{
lean_object* v_v_1251_; lean_object* v___x_1252_; uint8_t v___x_1253_; 
v_v_1251_ = lean_array_uget(v_bs_1248_, v_i_1247_);
v___x_1252_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__1));
lean_inc(v_v_1251_);
v___x_1253_ = l_Lean_Syntax_isOfKind(v_v_1251_, v___x_1252_);
if (v___x_1253_ == 0)
{
lean_object* v___x_1254_; 
lean_dec(v_v_1251_);
lean_dec_ref(v_bs_1248_);
v___x_1254_ = lean_box(0);
return v___x_1254_;
}
else
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v_bs_x27_1257_; lean_object* v_parents_1258_; lean_object* v_commaTks_1260_; lean_object* v___x_1266_; uint8_t v___x_1267_; 
v___x_1255_ = lean_unsigned_to_nat(0u);
v___x_1256_ = lean_unsigned_to_nat(1u);
v_bs_x27_1257_ = lean_array_uset(v_bs_1248_, v_i_1247_, v___x_1255_);
v_parents_1258_ = l_Lean_Syntax_getArg(v_v_1251_, v___x_1255_);
v___x_1266_ = l_Lean_Syntax_getArg(v_v_1251_, v___x_1256_);
lean_dec(v_v_1251_);
v___x_1267_ = l_Lean_Syntax_isNone(v___x_1266_);
if (v___x_1267_ == 0)
{
uint8_t v___x_1268_; 
lean_inc(v___x_1266_);
v___x_1268_ = l_Lean_Syntax_matchesNull(v___x_1266_, v___x_1256_);
if (v___x_1268_ == 0)
{
lean_object* v___x_1269_; 
lean_dec(v___x_1266_);
lean_dec(v_parents_1258_);
lean_dec_ref(v_bs_x27_1257_);
v___x_1269_ = lean_box(0);
return v___x_1269_;
}
else
{
lean_object* v_commaTks_1270_; lean_object* v___x_1271_; 
v_commaTks_1270_ = l_Lean_Syntax_getArg(v___x_1266_, v___x_1255_);
lean_dec(v___x_1266_);
v___x_1271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1271_, 0, v_commaTks_1270_);
v_commaTks_1260_ = v___x_1271_;
goto v___jp_1259_;
}
}
else
{
lean_object* v___x_1272_; 
lean_dec(v___x_1266_);
v___x_1272_ = lean_box(0);
v_commaTks_1260_ = v___x_1272_;
goto v___jp_1259_;
}
v___jp_1259_:
{
lean_object* v___x_1261_; size_t v___x_1262_; size_t v___x_1263_; lean_object* v___x_1264_; 
v___x_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1261_, 0, v_parents_1258_);
lean_ctor_set(v___x_1261_, 1, v_commaTks_1260_);
v___x_1262_ = ((size_t)1ULL);
v___x_1263_ = lean_usize_add(v_i_1247_, v___x_1262_);
v___x_1264_ = lean_array_uset(v_bs_x27_1257_, v_i_1247_, v___x_1261_);
v_i_1247_ = v___x_1263_;
v_bs_1248_ = v___x_1264_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___boxed(lean_object* v_sz_1273_, lean_object* v_i_1274_, lean_object* v_bs_1275_){
_start:
{
size_t v_sz_boxed_1276_; size_t v_i_boxed_1277_; lean_object* v_res_1278_; 
v_sz_boxed_1276_ = lean_unbox_usize(v_sz_1273_);
lean_dec(v_sz_1273_);
v_i_boxed_1277_ = lean_unbox_usize(v_i_1274_);
lean_dec(v_i_1274_);
v_res_1278_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0(v_sz_boxed_1276_, v_i_boxed_1277_, v_bs_1275_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtClassAbbrev(lean_object* v_x_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v___x_1300_; uint8_t v___x_1301_; 
v___x_1300_ = ((lean_object*)(l_Lean_Fmt_fmtClassAbbrev___closed__1));
lean_inc(v_x_1297_);
v___x_1301_ = l_Lean_Syntax_isOfKind(v_x_1297_, v___x_1300_);
if (v___x_1301_ == 0)
{
lean_object* v___x_1302_; lean_object* v___x_1303_; 
lean_dec(v_x_1297_);
v___x_1302_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1303_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1302_);
lean_ctor_set(v___x_1303_, 1, v_a_1299_);
return v___x_1303_;
}
else
{
lean_object* v___x_1304_; lean_object* v_mods_1305_; lean_object* v___y_1307_; lean_object* v___y_1308_; lean_object* v___y_1309_; lean_object* v___y_1310_; lean_object* v___y_1311_; lean_object* v___y_1312_; lean_object* v___y_1313_; lean_object* v___y_1314_; lean_object* v___y_1315_; lean_object* v___y_1316_; lean_object* v___y_1317_; lean_object* v___x_1342_; uint8_t v___x_1343_; 
v___x_1304_ = lean_unsigned_to_nat(0u);
v_mods_1305_ = l_Lean_Syntax_getArg(v_x_1297_, v___x_1304_);
v___x_1342_ = ((lean_object*)(l_Lean_Fmt_fmtClassAbbrev___closed__3));
lean_inc(v_mods_1305_);
v___x_1343_ = l_Lean_Syntax_isOfKind(v_mods_1305_, v___x_1342_);
if (v___x_1343_ == 0)
{
lean_object* v___x_1344_; lean_object* v___x_1345_; 
lean_dec(v_mods_1305_);
lean_dec(v_x_1297_);
v___x_1344_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1344_);
lean_ctor_set(v___x_1345_, 1, v_a_1299_);
return v___x_1345_;
}
else
{
lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; uint8_t v___x_1349_; 
v___x_1346_ = lean_unsigned_to_nat(3u);
v___x_1347_ = l_Lean_Syntax_getArg(v_x_1297_, v___x_1346_);
v___x_1348_ = ((lean_object*)(l_Lean_Fmt_fmtClassAbbrev___closed__5));
lean_inc(v___x_1347_);
v___x_1349_ = l_Lean_Syntax_isOfKind(v___x_1347_, v___x_1348_);
if (v___x_1349_ == 0)
{
lean_object* v___x_1350_; lean_object* v___x_1351_; 
lean_dec(v___x_1347_);
lean_dec(v_mods_1305_);
lean_dec(v_x_1297_);
v___x_1350_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1351_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1351_, 0, v___x_1350_);
lean_ctor_set(v___x_1351_, 1, v_a_1299_);
return v___x_1351_;
}
else
{
lean_object* v___x_1352_; lean_object* v_classTk_1353_; lean_object* v___x_1354_; lean_object* v_abbrevTk_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v_typeAscriptionTk_x3f_1359_; lean_object* v_type_x3f_1360_; lean_object* v___y_1361_; lean_object* v___y_1362_; lean_object* v___x_1401_; lean_object* v___x_1402_; uint8_t v___x_1403_; 
v___x_1352_ = lean_unsigned_to_nat(1u);
v_classTk_1353_ = l_Lean_Syntax_getArg(v_x_1297_, v___x_1352_);
v___x_1354_ = lean_unsigned_to_nat(2u);
v_abbrevTk_1355_ = l_Lean_Syntax_getArg(v_x_1297_, v___x_1354_);
v___x_1356_ = lean_unsigned_to_nat(4u);
v___x_1357_ = l_Lean_Syntax_getArg(v_x_1297_, v___x_1356_);
v___x_1401_ = lean_unsigned_to_nat(5u);
v___x_1402_ = l_Lean_Syntax_getArg(v_x_1297_, v___x_1401_);
v___x_1403_ = l_Lean_Syntax_isNone(v___x_1402_);
if (v___x_1403_ == 0)
{
uint8_t v___x_1404_; 
lean_inc(v___x_1402_);
v___x_1404_ = l_Lean_Syntax_matchesNull(v___x_1402_, v___x_1354_);
if (v___x_1404_ == 0)
{
lean_object* v___x_1405_; lean_object* v___x_1406_; 
lean_dec(v___x_1402_);
lean_dec(v___x_1357_);
lean_dec(v_abbrevTk_1355_);
lean_dec(v_classTk_1353_);
lean_dec(v___x_1347_);
lean_dec(v_mods_1305_);
lean_dec(v_x_1297_);
v___x_1405_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1405_);
lean_ctor_set(v___x_1406_, 1, v_a_1299_);
return v___x_1406_;
}
else
{
lean_object* v_typeAscriptionTk_x3f_1407_; lean_object* v_type_x3f_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v_typeAscriptionTk_x3f_1407_ = l_Lean_Syntax_getArg(v___x_1402_, v___x_1304_);
v_type_x3f_1408_ = l_Lean_Syntax_getArg(v___x_1402_, v___x_1352_);
lean_dec(v___x_1402_);
v___x_1409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1409_, 0, v_typeAscriptionTk_x3f_1407_);
v___x_1410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1410_, 0, v_type_x3f_1408_);
v_typeAscriptionTk_x3f_1359_ = v___x_1409_;
v_type_x3f_1360_ = v___x_1410_;
v___y_1361_ = v_a_1298_;
v___y_1362_ = v_a_1299_;
goto v___jp_1358_;
}
}
else
{
lean_object* v___x_1411_; 
lean_dec(v___x_1402_);
v___x_1411_ = lean_box(0);
v_typeAscriptionTk_x3f_1359_ = v___x_1411_;
v_type_x3f_1360_ = v___x_1411_;
v___y_1361_ = v_a_1298_;
v___y_1362_ = v_a_1299_;
goto v___jp_1358_;
}
v___jp_1358_:
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; size_t v_sz_1366_; size_t v___x_1367_; lean_object* v___x_1368_; 
v___x_1363_ = lean_unsigned_to_nat(7u);
v___x_1364_ = l_Lean_Syntax_getArg(v_x_1297_, v___x_1363_);
v___x_1365_ = l_Lean_Syntax_getArgs(v___x_1364_);
lean_dec(v___x_1364_);
v_sz_1366_ = lean_array_size(v___x_1365_);
v___x_1367_ = ((size_t)0ULL);
v___x_1368_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0(v_sz_1366_, v___x_1367_, v___x_1365_);
if (!lean_is_scalar(v___x_1368_))
{
lean_object* v_val_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1400_; 
v_val_1371_ = lean_ctor_get(v___x_1368_, 0);
v_isSharedCheck_1400_ = !lean_is_exclusive(v___x_1368_);
if (v_isSharedCheck_1400_ == 0)
{
v___x_1373_ = v___x_1368_;
v_isShared_1374_ = v_isSharedCheck_1400_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_val_1371_);
lean_dec(v___x_1368_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1400_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1375_; lean_object* v_colonEqTk_1376_; size_t v_sz_1377_; lean_object* v_commaTks_1378_; lean_object* v_parents_1379_; lean_object* v_binders_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1386_; 
v___x_1375_ = lean_unsigned_to_nat(6u);
v_colonEqTk_1376_ = l_Lean_Syntax_getArg(v_x_1297_, v___x_1375_);
lean_dec(v_x_1297_);
v_sz_1377_ = lean_array_size(v_val_1371_);
lean_inc(v_val_1371_);
v_commaTks_1378_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__1(v_sz_1377_, v___x_1367_, v_val_1371_);
v_parents_1379_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__2(v_sz_1377_, v___x_1367_, v_val_1371_);
v_binders_1380_ = l_Lean_Syntax_getArgs(v___x_1357_);
lean_dec(v___x_1357_);
v___x_1381_ = lean_mk_empty_array_with_capacity(v___x_1354_);
v___x_1382_ = lean_array_push(v___x_1381_, v_classTk_1353_);
v___x_1383_ = lean_array_push(v___x_1382_, v_abbrevTk_1355_);
v___x_1384_ = lean_box(0);
if (v_isShared_1374_ == 0)
{
lean_ctor_set(v___x_1373_, 0, v___x_1347_);
v___x_1386_ = v___x_1373_;
goto v_reusejp_1385_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v___x_1347_);
v___x_1386_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1385_;
}
v_reusejp_1385_:
{
size_t v_sz_1387_; lean_object* v___x_1388_; size_t v_sz_1389_; lean_object* v___x_1390_; 
v_sz_1387_ = lean_array_size(v_binders_1380_);
v___x_1388_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__3(v_sz_1387_, v___x_1367_, v_binders_1380_);
v_sz_1389_ = lean_array_size(v___x_1388_);
v___x_1390_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtUnifHint_spec__4(v_sz_1389_, v___x_1367_, v___x_1388_);
if (!lean_is_scalar(v_type_x3f_1360_))
{
lean_object* v_val_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1398_; 
v_val_1391_ = lean_ctor_get(v_type_x3f_1360_, 0);
v_isSharedCheck_1398_ = !lean_is_exclusive(v_type_x3f_1360_);
if (v_isSharedCheck_1398_ == 0)
{
v___x_1393_ = v_type_x3f_1360_;
v_isShared_1394_ = v_isSharedCheck_1398_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_val_1391_);
lean_dec(v_type_x3f_1360_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1398_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1396_; 
if (v_isShared_1394_ == 0)
{
v___x_1396_ = v___x_1393_;
goto v_reusejp_1395_;
}
else
{
lean_object* v_reuseFailAlloc_1397_; 
v_reuseFailAlloc_1397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1397_, 0, v_val_1391_);
v___x_1396_ = v_reuseFailAlloc_1397_;
goto v_reusejp_1395_;
}
v_reusejp_1395_:
{
v___y_1307_ = v___x_1384_;
v___y_1308_ = v_typeAscriptionTk_x3f_1359_;
v___y_1309_ = v_commaTks_1378_;
v___y_1310_ = v_parents_1379_;
v___y_1311_ = v___x_1390_;
v___y_1312_ = v_colonEqTk_1376_;
v___y_1313_ = v___x_1383_;
v___y_1314_ = v___y_1362_;
v___y_1315_ = v___x_1386_;
v___y_1316_ = v___y_1361_;
v___y_1317_ = v___x_1396_;
goto v___jp_1306_;
}
}
}
else
{
v___y_1307_ = v___x_1384_;
v___y_1308_ = v_typeAscriptionTk_x3f_1359_;
v___y_1309_ = v_commaTks_1378_;
v___y_1310_ = v_parents_1379_;
v___y_1311_ = v___x_1390_;
v___y_1312_ = v_colonEqTk_1376_;
v___y_1313_ = v___x_1383_;
v___y_1314_ = v___y_1362_;
v___y_1315_ = v___x_1386_;
v___y_1316_ = v___y_1361_;
v___y_1317_ = v___x_1384_;
goto v___jp_1306_;
}
}
}
}
else
{
lean_object* v___x_1369_; lean_object* v___x_1370_; 
lean_dec(v_type_x3f_1360_);
lean_dec(v_typeAscriptionTk_x3f_1359_);
lean_dec(v___x_1357_);
lean_dec(v_abbrevTk_1355_);
lean_dec(v_classTk_1353_);
lean_dec(v___x_1347_);
lean_dec(v_mods_1305_);
lean_dec(v_x_1297_);
v___x_1369_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1369_);
lean_ctor_set(v___x_1370_, 1, v___y_1362_);
return v___x_1370_;
}
}
}
}
v___jp_1306_:
{
lean_object* v___x_1318_; 
v___x_1318_ = l_Lean_Fmt_fmtDeclarationSignature(v___y_1313_, v___y_1307_, v___y_1315_, v___y_1311_, v___y_1308_, v___y_1317_, v___y_1316_, v___y_1314_);
if (lean_ptr_tag(v___x_1318_) == 0)
{
lean_object* v_a_1319_; lean_object* v_a_1320_; lean_object* v___x_1321_; 
v_a_1319_ = lean_ctor_get(v___x_1318_, 0);
lean_inc(v_a_1319_);
v_a_1320_ = lean_ctor_get(v___x_1318_, 1);
lean_inc(v_a_1320_);
lean_dec_ref_known(v___x_1318_, 2);
v___x_1321_ = l_Lean_Fmt_fmt(v___y_1312_, v___y_1316_, v_a_1320_);
if (lean_ptr_tag(v___x_1321_) == 0)
{
lean_object* v_a_1322_; lean_object* v_a_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; 
v_a_1322_ = lean_ctor_get(v___x_1321_, 0);
lean_inc(v_a_1322_);
v_a_1323_ = lean_ctor_get(v___x_1321_, 1);
lean_inc(v_a_1323_);
lean_dec_ref_known(v___x_1321_, 2);
v___x_1324_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Syntax_TSepArray_ofElemsAndSeps___redArg(v___y_1310_, v___y_1309_);
lean_dec_ref(v___y_1309_);
lean_dec_ref(v___y_1310_);
v___x_1325_ = l_Lean_Fmt_fmtTSepArray___redArg(v___x_1324_, v___y_1316_, v_a_1323_);
if (lean_ptr_tag(v___x_1325_) == 0)
{
lean_object* v_a_1326_; lean_object* v_a_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; uint8_t v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; 
v_a_1326_ = lean_ctor_get(v___x_1325_, 0);
lean_inc(v_a_1326_);
v_a_1327_ = lean_ctor_get(v___x_1325_, 1);
lean_inc(v_a_1327_);
lean_dec_ref_known(v___x_1325_, 2);
v___x_1328_ = ((lean_object*)(l_Lean_Fmt_fmtUnifHint___closed__2));
v___x_1329_ = l_Lean_Fmt_Layouts_sepFill(v___x_1328_, v_a_1326_);
lean_dec(v_a_1326_);
v___x_1330_ = 0;
v___x_1331_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1319_, v_a_1322_, v___x_1329_, v___x_1330_);
v___x_1332_ = l_Lean_Fmt_fmtDeclWithDeclModifiers(v_mods_1305_, v___x_1331_, v___y_1316_, v_a_1327_);
return v___x_1332_;
}
else
{
lean_object* v_a_1333_; lean_object* v_a_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1341_; 
lean_dec(v_a_1322_);
lean_dec(v_a_1319_);
lean_dec(v_mods_1305_);
v_a_1333_ = lean_ctor_get(v___x_1325_, 0);
v_a_1334_ = lean_ctor_get(v___x_1325_, 1);
v_isSharedCheck_1341_ = !lean_is_exclusive(v___x_1325_);
if (v_isSharedCheck_1341_ == 0)
{
v___x_1336_ = v___x_1325_;
v_isShared_1337_ = v_isSharedCheck_1341_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_a_1334_);
lean_inc(v_a_1333_);
lean_dec(v___x_1325_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1341_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___x_1339_; 
if (v_isShared_1337_ == 0)
{
v___x_1339_ = v___x_1336_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v_a_1333_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v_a_1334_);
v___x_1339_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
return v___x_1339_;
}
}
}
}
else
{
lean_dec(v_a_1319_);
lean_dec_ref(v___y_1310_);
lean_dec_ref(v___y_1309_);
lean_dec(v_mods_1305_);
return v___x_1321_;
}
}
else
{
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1310_);
lean_dec_ref(v___y_1309_);
lean_dec(v_mods_1305_);
return v___x_1318_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtClassAbbrev___boxed(lean_object* v_x_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_){
_start:
{
lean_object* v_res_1415_; 
v_res_1415_ = l_Lean_Fmt_fmtClassAbbrev(v_x_1412_, v_a_1413_, v_a_1414_);
lean_dec_ref(v_a_1413_);
return v_res_1415_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1(){
_start:
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; 
v___x_1422_ = l_Lean_Fmt_fmtAttribute;
v___x_1423_ = ((lean_object*)(l_Lean_Fmt_fmtClassAbbrev___closed__1));
v___x_1424_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___closed__1));
v___x_1425_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtClassAbbrev___boxed), 3, 0);
v___x_1426_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1422_, v___x_1423_, v___x_1424_, v___x_1425_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1___boxed(lean_object* v_a_1427_){
_start:
{
lean_object* v_res_1428_; 
v_res_1428_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1();
return v_res_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFunext(lean_object* v_x_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_){
_start:
{
lean_object* v___x_1435_; uint8_t v___x_1436_; 
v___x_1435_ = ((lean_object*)(l_Lean_Fmt_fmtFunext___closed__1));
lean_inc(v_x_1432_);
v___x_1436_ = l_Lean_Syntax_isOfKind(v_x_1432_, v___x_1435_);
if (v___x_1436_ == 0)
{
lean_object* v___x_1437_; lean_object* v___x_1438_; 
lean_dec(v_x_1432_);
v___x_1437_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1438_, 0, v___x_1437_);
lean_ctor_set(v___x_1438_, 1, v_a_1434_);
return v___x_1438_;
}
else
{
lean_object* v___x_1439_; lean_object* v_funextTk_1440_; lean_object* v___x_1441_; 
v___x_1439_ = lean_unsigned_to_nat(0u);
v_funextTk_1440_ = l_Lean_Syntax_getArg(v_x_1432_, v___x_1439_);
v___x_1441_ = l_Lean_Fmt_fmt(v_funextTk_1440_, v_a_1433_, v_a_1434_);
if (lean_ptr_tag(v___x_1441_) == 0)
{
lean_object* v_a_1442_; lean_object* v_a_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v_args_1446_; lean_object* v___x_1447_; 
v_a_1442_ = lean_ctor_get(v___x_1441_, 0);
lean_inc(v_a_1442_);
v_a_1443_ = lean_ctor_get(v___x_1441_, 1);
lean_inc(v_a_1443_);
lean_dec_ref_known(v___x_1441_, 2);
v___x_1444_ = lean_unsigned_to_nat(1u);
v___x_1445_ = l_Lean_Syntax_getArg(v_x_1432_, v___x_1444_);
lean_dec(v_x_1432_);
v_args_1446_ = l_Lean_Syntax_getArgs(v___x_1445_);
lean_dec(v___x_1445_);
v___x_1447_ = l_Lean_Fmt_fmtArray___redArg(v_args_1446_, v_a_1433_, v_a_1443_);
if (lean_ptr_tag(v___x_1447_) == 0)
{
lean_object* v_a_1448_; lean_object* v_a_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1462_; 
v_a_1448_ = lean_ctor_get(v___x_1447_, 0);
v_a_1449_ = lean_ctor_get(v___x_1447_, 1);
v_isSharedCheck_1462_ = !lean_is_exclusive(v___x_1447_);
if (v_isSharedCheck_1462_ == 0)
{
v___x_1451_ = v___x_1447_;
v_isShared_1452_ = v_isSharedCheck_1462_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_a_1449_);
lean_inc(v_a_1448_);
lean_dec(v___x_1447_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1462_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; uint8_t v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1460_; 
v___x_1453_ = lean_mk_empty_array_with_capacity(v___x_1444_);
v___x_1454_ = lean_array_push(v___x_1453_, v_a_1442_);
v___x_1455_ = l_Array_append___redArg(v___x_1454_, v_a_1448_);
lean_dec(v_a_1448_);
v___x_1456_ = 0;
v___x_1457_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_1457_, 0, v___x_1436_);
lean_ctor_set_uint8(v___x_1457_, 1, v___x_1456_);
lean_ctor_set_uint8(v___x_1457_, 2, v___x_1436_);
lean_ctor_set_uint8(v___x_1457_, 3, v___x_1456_);
v___x_1458_ = l_Lean_Fmt_Layouts_pseudoApplication(v___x_1455_, v___x_1457_);
if (v_isShared_1452_ == 0)
{
lean_ctor_set(v___x_1451_, 0, v___x_1458_);
v___x_1460_ = v___x_1451_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___x_1458_);
lean_ctor_set(v_reuseFailAlloc_1461_, 1, v_a_1449_);
v___x_1460_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
return v___x_1460_;
}
}
}
else
{
lean_object* v_a_1463_; lean_object* v_a_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1471_; 
lean_dec(v_a_1442_);
v_a_1463_ = lean_ctor_get(v___x_1447_, 0);
v_a_1464_ = lean_ctor_get(v___x_1447_, 1);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___x_1447_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1466_ = v___x_1447_;
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_a_1464_);
lean_inc(v_a_1463_);
lean_dec(v___x_1447_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1471_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1469_; 
if (v_isShared_1467_ == 0)
{
v___x_1469_ = v___x_1466_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v_a_1463_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v_a_1464_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
}
else
{
lean_dec(v_x_1432_);
return v___x_1441_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtFunext___boxed(lean_object* v_x_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_){
_start:
{
lean_object* v_res_1475_; 
v_res_1475_ = l_Lean_Fmt_fmtFunext(v_x_1472_, v_a_1473_, v_a_1474_);
lean_dec_ref(v_a_1473_);
return v_res_1475_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1(){
_start:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; 
v___x_1482_ = l_Lean_Fmt_fmtAttribute;
v___x_1483_ = ((lean_object*)(l_Lean_Fmt_fmtFunext___closed__1));
v___x_1484_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___closed__1));
v___x_1485_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtFunext___boxed), 3, 0);
v___x_1486_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1482_, v___x_1483_, v___x_1484_, v___x_1485_);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1___boxed(lean_object* v_a_1487_){
_start:
{
lean_object* v_res_1488_; 
v_res_1488_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1();
return v_res_1488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCdotTactic(lean_object* v_x_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_){
_start:
{
lean_object* v___x_1507_; uint8_t v___x_1508_; 
v___x_1507_ = ((lean_object*)(l_Lean_Fmt_fmtCdotTactic___closed__1));
lean_inc(v_x_1504_);
v___x_1508_ = l_Lean_Syntax_isOfKind(v_x_1504_, v___x_1507_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1509_; lean_object* v___x_1510_; 
lean_dec(v_x_1504_);
v___x_1509_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1510_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1510_, 0, v___x_1509_);
lean_ctor_set(v___x_1510_, 1, v_a_1506_);
return v___x_1510_;
}
else
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; uint8_t v___x_1514_; 
v___x_1511_ = lean_unsigned_to_nat(0u);
v___x_1512_ = l_Lean_Syntax_getArg(v_x_1504_, v___x_1511_);
v___x_1513_ = ((lean_object*)(l_Lean_Fmt_fmtCdotTactic___closed__3));
lean_inc(v___x_1512_);
v___x_1514_ = l_Lean_Syntax_isOfKind(v___x_1512_, v___x_1513_);
if (v___x_1514_ == 0)
{
lean_object* v___x_1515_; lean_object* v___x_1516_; 
lean_dec(v___x_1512_);
lean_dec(v_x_1504_);
v___x_1515_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1516_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1515_);
lean_ctor_set(v___x_1516_, 1, v_a_1506_);
return v___x_1516_;
}
else
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; uint8_t v___x_1520_; 
v___x_1517_ = lean_unsigned_to_nat(1u);
v___x_1518_ = l_Lean_Syntax_getArg(v_x_1504_, v___x_1517_);
lean_dec(v_x_1504_);
v___x_1519_ = ((lean_object*)(l_Lean_Fmt_fmtCdotTactic___closed__6));
lean_inc(v___x_1518_);
v___x_1520_ = l_Lean_Syntax_isOfKind(v___x_1518_, v___x_1519_);
if (v___x_1520_ == 0)
{
lean_object* v___x_1521_; lean_object* v___x_1522_; 
lean_dec(v___x_1518_);
lean_dec(v___x_1512_);
v___x_1521_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
lean_ctor_set(v___x_1522_, 1, v_a_1506_);
return v___x_1522_;
}
else
{
lean_object* v_cdotTk_1523_; lean_object* v___x_1524_; 
v_cdotTk_1523_ = l_Lean_Syntax_getArg(v___x_1512_, v___x_1511_);
lean_dec(v___x_1512_);
v___x_1524_ = l_Lean_Fmt_fmt(v_cdotTk_1523_, v_a_1505_, v_a_1506_);
if (lean_ptr_tag(v___x_1524_) == 0)
{
lean_object* v_a_1525_; lean_object* v_a_1526_; lean_object* v___x_1527_; 
v_a_1525_ = lean_ctor_get(v___x_1524_, 0);
lean_inc(v_a_1525_);
v_a_1526_ = lean_ctor_get(v___x_1524_, 1);
lean_inc(v_a_1526_);
lean_dec_ref_known(v___x_1524_, 2);
v___x_1527_ = l_Lean_Fmt_fmt(v___x_1518_, v_a_1505_, v_a_1526_);
if (lean_ptr_tag(v___x_1527_) == 0)
{
lean_object* v_a_1528_; lean_object* v_a_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1544_; 
v_a_1528_ = lean_ctor_get(v___x_1527_, 0);
v_a_1529_ = lean_ctor_get(v___x_1527_, 1);
v_isSharedCheck_1544_ = !lean_is_exclusive(v___x_1527_);
if (v_isSharedCheck_1544_ == 0)
{
v___x_1531_ = v___x_1527_;
v_isShared_1532_ = v_isSharedCheck_1544_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_a_1529_);
lean_inc(v_a_1528_);
lean_dec(v___x_1527_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1544_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; uint8_t v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1542_; 
v___x_1533_ = lean_unsigned_to_nat(2u);
v___x_1534_ = lean_mk_empty_array_with_capacity(v___x_1533_);
v___x_1535_ = lean_array_push(v___x_1534_, v_a_1525_);
v___x_1536_ = lean_array_push(v___x_1535_, v_a_1528_);
v___x_1537_ = l_Lean_Fmt_Layouts_softSpacedAtomic(v___x_1536_);
lean_dec_ref(v___x_1536_);
v___x_1538_ = l_Lean_Fmt_TaggedDoc_nested(v___x_1537_);
v___x_1539_ = 0;
v___x_1540_ = l_Lean_Fmt_TaggedDoc_pseudoAligned(v___x_1538_, v___x_1539_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1540_);
v___x_1542_ = v___x_1531_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v___x_1540_);
lean_ctor_set(v_reuseFailAlloc_1543_, 1, v_a_1529_);
v___x_1542_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
return v___x_1542_;
}
}
}
else
{
lean_dec(v_a_1525_);
return v___x_1527_;
}
}
else
{
lean_dec(v___x_1518_);
return v___x_1524_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCdotTactic___boxed(lean_object* v_x_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_){
_start:
{
lean_object* v_res_1548_; 
v_res_1548_ = l_Lean_Fmt_fmtCdotTactic(v_x_1545_, v_a_1546_, v_a_1547_);
lean_dec_ref(v_a_1546_);
return v_res_1548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1(){
_start:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1555_ = l_Lean_Fmt_fmtAttribute;
v___x_1556_ = ((lean_object*)(l_Lean_Fmt_fmtCdotTactic___closed__1));
v___x_1557_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___closed__1));
v___x_1558_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCdotTactic___boxed), 3, 0);
v___x_1559_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1555_, v___x_1556_, v___x_1557_, v___x_1558_);
return v___x_1559_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1___boxed(lean_object* v_a_1560_){
_start:
{
lean_object* v_res_1561_; 
v_res_1561_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1();
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__1(size_t v_sz_1562_, size_t v_i_1563_, lean_object* v_bs_1564_){
_start:
{
uint8_t v___x_1565_; 
v___x_1565_ = lean_usize_dec_lt(v_i_1563_, v_sz_1562_);
if (v___x_1565_ == 0)
{
return v_bs_1564_;
}
else
{
lean_object* v_v_1566_; lean_object* v_snd_1567_; lean_object* v___x_1568_; lean_object* v_bs_x27_1569_; size_t v___x_1570_; size_t v___x_1571_; lean_object* v___x_1572_; 
v_v_1566_ = lean_array_uget_borrowed(v_bs_1564_, v_i_1563_);
v_snd_1567_ = lean_ctor_get(v_v_1566_, 1);
lean_inc(v_snd_1567_);
v___x_1568_ = lean_unsigned_to_nat(0u);
v_bs_x27_1569_ = lean_array_uset(v_bs_1564_, v_i_1563_, v___x_1568_);
v___x_1570_ = ((size_t)1ULL);
v___x_1571_ = lean_usize_add(v_i_1563_, v___x_1570_);
v___x_1572_ = lean_array_uset(v_bs_x27_1569_, v_i_1563_, v_snd_1567_);
v_i_1563_ = v___x_1571_;
v_bs_1564_ = v___x_1572_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__1___boxed(lean_object* v_sz_1574_, lean_object* v_i_1575_, lean_object* v_bs_1576_){
_start:
{
size_t v_sz_boxed_1577_; size_t v_i_boxed_1578_; lean_object* v_res_1579_; 
v_sz_boxed_1577_ = lean_unbox_usize(v_sz_1574_);
lean_dec(v_sz_1574_);
v_i_boxed_1578_ = lean_unbox_usize(v_i_1575_);
lean_dec(v_i_1575_);
v_res_1579_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__1(v_sz_boxed_1577_, v_i_boxed_1578_, v_bs_1576_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__0(size_t v_sz_1580_, size_t v_i_1581_, lean_object* v_bs_1582_){
_start:
{
uint8_t v___x_1583_; 
v___x_1583_ = lean_usize_dec_lt(v_i_1581_, v_sz_1580_);
if (v___x_1583_ == 0)
{
lean_object* v___x_1584_; 
v___x_1584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1584_, 0, v_bs_1582_);
return v___x_1584_;
}
else
{
lean_object* v_v_1585_; lean_object* v___x_1586_; uint8_t v___x_1587_; 
v_v_1585_ = lean_array_uget(v_bs_1582_, v_i_1581_);
v___x_1586_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtClassAbbrev_spec__0___closed__1));
lean_inc(v_v_1585_);
v___x_1587_ = l_Lean_Syntax_isOfKind(v_v_1585_, v___x_1586_);
if (v___x_1587_ == 0)
{
lean_object* v___x_1588_; 
lean_dec(v_v_1585_);
lean_dec_ref(v_bs_1582_);
v___x_1588_ = lean_box(0);
return v___x_1588_;
}
else
{
lean_object* v___x_1589_; lean_object* v_tacticSeqs_1590_; lean_object* v___x_1591_; uint8_t v___x_1592_; 
v___x_1589_ = lean_unsigned_to_nat(1u);
v_tacticSeqs_1590_ = l_Lean_Syntax_getArg(v_v_1585_, v___x_1589_);
v___x_1591_ = ((lean_object*)(l_Lean_Fmt_fmtCdotTactic___closed__6));
lean_inc(v_tacticSeqs_1590_);
v___x_1592_ = l_Lean_Syntax_isOfKind(v_tacticSeqs_1590_, v___x_1591_);
if (v___x_1592_ == 0)
{
lean_object* v___x_1593_; 
lean_dec(v_tacticSeqs_1590_);
lean_dec(v_v_1585_);
lean_dec_ref(v_bs_1582_);
v___x_1593_ = lean_box(0);
return v___x_1593_;
}
else
{
lean_object* v___x_1594_; lean_object* v_bs_x27_1595_; lean_object* v_barTks_1596_; lean_object* v___x_1597_; size_t v___x_1598_; size_t v___x_1599_; lean_object* v___x_1600_; 
v___x_1594_ = lean_unsigned_to_nat(0u);
v_bs_x27_1595_ = lean_array_uset(v_bs_1582_, v_i_1581_, v___x_1594_);
v_barTks_1596_ = l_Lean_Syntax_getArg(v_v_1585_, v___x_1594_);
lean_dec(v_v_1585_);
v___x_1597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1597_, 0, v_barTks_1596_);
lean_ctor_set(v___x_1597_, 1, v_tacticSeqs_1590_);
v___x_1598_ = ((size_t)1ULL);
v___x_1599_ = lean_usize_add(v_i_1581_, v___x_1598_);
v___x_1600_ = lean_array_uset(v_bs_x27_1595_, v_i_1581_, v___x_1597_);
v_i_1581_ = v___x_1599_;
v_bs_1582_ = v___x_1600_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__0___boxed(lean_object* v_sz_1602_, lean_object* v_i_1603_, lean_object* v_bs_1604_){
_start:
{
size_t v_sz_boxed_1605_; size_t v_i_boxed_1606_; lean_object* v_res_1607_; 
v_sz_boxed_1605_ = lean_unbox_usize(v_sz_1602_);
lean_dec(v_sz_1602_);
v_i_boxed_1606_ = lean_unbox_usize(v_i_1603_);
lean_dec(v_i_1603_);
v_res_1607_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__0(v_sz_boxed_1605_, v_i_boxed_1606_, v_bs_1604_);
return v_res_1607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__2(size_t v_sz_1608_, size_t v_i_1609_, lean_object* v_bs_1610_){
_start:
{
uint8_t v___x_1611_; 
v___x_1611_ = lean_usize_dec_lt(v_i_1609_, v_sz_1608_);
if (v___x_1611_ == 0)
{
return v_bs_1610_;
}
else
{
lean_object* v_v_1612_; lean_object* v_fst_1613_; lean_object* v___x_1614_; lean_object* v_bs_x27_1615_; size_t v___x_1616_; size_t v___x_1617_; lean_object* v___x_1618_; 
v_v_1612_ = lean_array_uget_borrowed(v_bs_1610_, v_i_1609_);
v_fst_1613_ = lean_ctor_get(v_v_1612_, 0);
lean_inc(v_fst_1613_);
v___x_1614_ = lean_unsigned_to_nat(0u);
v_bs_x27_1615_ = lean_array_uset(v_bs_1610_, v_i_1609_, v___x_1614_);
v___x_1616_ = ((size_t)1ULL);
v___x_1617_ = lean_usize_add(v_i_1609_, v___x_1616_);
v___x_1618_ = lean_array_uset(v_bs_x27_1615_, v_i_1609_, v_fst_1613_);
v_i_1609_ = v___x_1617_;
v_bs_1610_ = v___x_1618_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__2___boxed(lean_object* v_sz_1620_, lean_object* v_i_1621_, lean_object* v_bs_1622_){
_start:
{
size_t v_sz_boxed_1623_; size_t v_i_boxed_1624_; lean_object* v_res_1625_; 
v_sz_boxed_1623_ = lean_unbox_usize(v_sz_1620_);
lean_dec(v_sz_1620_);
v_i_boxed_1624_ = lean_unbox_usize(v_i_1621_);
lean_dec(v_i_1621_);
v_res_1625_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__2(v_sz_boxed_1623_, v_i_boxed_1624_, v_bs_1622_);
return v_res_1625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSolve(lean_object* v_x_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_){
_start:
{
lean_object* v___x_1633_; uint8_t v___x_1634_; 
v___x_1633_ = ((lean_object*)(l_Lean_Fmt_fmtSolve___closed__1));
lean_inc(v_x_1630_);
v___x_1634_ = l_Lean_Syntax_isOfKind(v_x_1630_, v___x_1633_);
if (v___x_1634_ == 0)
{
lean_object* v___x_1635_; lean_object* v___x_1636_; 
lean_dec(v_x_1630_);
v___x_1635_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1636_, 0, v___x_1635_);
lean_ctor_set(v___x_1636_, 1, v_a_1632_);
return v___x_1636_;
}
else
{
lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; size_t v_sz_1640_; size_t v___x_1641_; lean_object* v___x_1642_; 
v___x_1637_ = lean_unsigned_to_nat(1u);
v___x_1638_ = l_Lean_Syntax_getArg(v_x_1630_, v___x_1637_);
v___x_1639_ = l_Lean_Syntax_getArgs(v___x_1638_);
lean_dec(v___x_1638_);
v_sz_1640_ = lean_array_size(v___x_1639_);
v___x_1641_ = ((size_t)0ULL);
v___x_1642_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__0(v_sz_1640_, v___x_1641_, v___x_1639_);
if (!lean_is_scalar(v___x_1642_))
{
lean_object* v_val_1645_; lean_object* v___x_1646_; lean_object* v_solveTk_1647_; size_t v_sz_1648_; lean_object* v_tacticSeqs_1649_; lean_object* v_barTks_1650_; lean_object* v___x_1651_; 
v_val_1645_ = lean_ctor_get(v___x_1642_, 0);
lean_inc_n(v_val_1645_, 2);
lean_dec_ref_known(v___x_1642_, 1);
v___x_1646_ = lean_unsigned_to_nat(0u);
v_solveTk_1647_ = l_Lean_Syntax_getArg(v_x_1630_, v___x_1646_);
lean_dec(v_x_1630_);
v_sz_1648_ = lean_array_size(v_val_1645_);
v_tacticSeqs_1649_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__1(v_sz_1648_, v___x_1641_, v_val_1645_);
v_barTks_1650_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtSolve_spec__2(v_sz_1648_, v___x_1641_, v_val_1645_);
v___x_1651_ = l_Lean_Fmt_fmtAltsTactic___redArg(v_solveTk_1647_, v_barTks_1650_, v_tacticSeqs_1649_, v_a_1631_, v_a_1632_);
lean_dec_ref(v_tacticSeqs_1649_);
lean_dec_ref(v_barTks_1650_);
return v___x_1651_;
}
else
{
lean_object* v___x_1643_; lean_object* v___x_1644_; 
lean_dec(v_x_1630_);
v___x_1643_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1644_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1643_);
lean_ctor_set(v___x_1644_, 1, v_a_1632_);
return v___x_1644_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSolve___boxed(lean_object* v_x_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_){
_start:
{
lean_object* v_res_1655_; 
v_res_1655_ = l_Lean_Fmt_fmtSolve(v_x_1652_, v_a_1653_, v_a_1654_);
lean_dec_ref(v_a_1653_);
return v_res_1655_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1(){
_start:
{
lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1662_ = l_Lean_Fmt_fmtAttribute;
v___x_1663_ = ((lean_object*)(l_Lean_Fmt_fmtSolve___closed__1));
v___x_1664_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___closed__1));
v___x_1665_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtSolve___boxed), 3, 0);
v___x_1666_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1662_, v___x_1663_, v___x_1664_, v___x_1665_);
return v___x_1666_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1___boxed(lean_object* v_a_1667_){
_start:
{
lean_object* v_res_1668_; 
v_res_1668_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1();
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStepLike(lean_object* v_pred_1669_, lean_object* v_colonEqTk_x3f_1670_, lean_object* v_proof_x3f_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_){
_start:
{
lean_object* v___x_1674_; 
v___x_1674_ = l_Lean_Fmt_fmt_x3f(v_colonEqTk_x3f_1670_, v_a_1672_, v_a_1673_);
if (lean_ptr_tag(v___x_1674_) == 0)
{
lean_object* v_a_1675_; lean_object* v_a_1676_; lean_object* v___x_1677_; 
v_a_1675_ = lean_ctor_get(v___x_1674_, 0);
lean_inc(v_a_1675_);
v_a_1676_ = lean_ctor_get(v___x_1674_, 1);
lean_inc(v_a_1676_);
lean_dec_ref_known(v___x_1674_, 2);
v___x_1677_ = l_Lean_Fmt_fmt_x3f(v_proof_x3f_1671_, v_a_1672_, v_a_1676_);
if (lean_ptr_tag(v___x_1677_) == 0)
{
lean_object* v_a_1678_; lean_object* v_a_1679_; uint8_t v___x_1680_; 
v_a_1678_ = lean_ctor_get(v___x_1677_, 0);
lean_inc(v_a_1678_);
v_a_1679_ = lean_ctor_get(v___x_1677_, 1);
lean_inc(v_a_1679_);
lean_dec_ref_known(v___x_1677_, 2);
v___x_1680_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1675_);
if (v___x_1680_ == 0)
{
uint8_t v___x_1681_; 
v___x_1681_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1678_);
if (v___x_1681_ == 0)
{
lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; uint8_t v___x_1685_; 
v___x_1682_ = l_Lean_Syntax_getArgs(v_pred_1669_);
v___x_1683_ = lean_array_get_size(v___x_1682_);
lean_dec_ref(v___x_1682_);
v___x_1684_ = lean_unsigned_to_nat(3u);
v___x_1685_ = lean_nat_dec_eq(v___x_1683_, v___x_1684_);
if (v___x_1685_ == 0)
{
lean_object* v___x_1686_; 
v___x_1686_ = l_Lean_Fmt_fmt(v_pred_1669_, v_a_1672_, v_a_1679_);
if (lean_ptr_tag(v___x_1686_) == 0)
{
lean_object* v_a_1687_; lean_object* v_a_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1696_; 
v_a_1687_ = lean_ctor_get(v___x_1686_, 0);
v_a_1688_ = lean_ctor_get(v___x_1686_, 1);
v_isSharedCheck_1696_ = !lean_is_exclusive(v___x_1686_);
if (v_isSharedCheck_1696_ == 0)
{
v___x_1690_ = v___x_1686_;
v_isShared_1691_ = v_isSharedCheck_1696_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_a_1688_);
lean_inc(v_a_1687_);
lean_dec(v___x_1686_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1696_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1692_; lean_object* v___x_1694_; 
v___x_1692_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v_a_1687_, v_a_1675_, v_a_1678_, v___x_1681_);
if (v_isShared_1691_ == 0)
{
lean_ctor_set(v___x_1690_, 0, v___x_1692_);
v___x_1694_ = v___x_1690_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v___x_1692_);
lean_ctor_set(v_reuseFailAlloc_1695_, 1, v_a_1688_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
}
else
{
lean_dec(v_a_1678_);
lean_dec(v_a_1675_);
return v___x_1686_;
}
}
else
{
lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; 
v___x_1697_ = lean_unsigned_to_nat(0u);
v___x_1698_ = l_Lean_Syntax_getArg(v_pred_1669_, v___x_1697_);
v___x_1699_ = l_Lean_Fmt_fmt(v___x_1698_, v_a_1672_, v_a_1679_);
if (lean_ptr_tag(v___x_1699_) == 0)
{
lean_object* v_a_1700_; lean_object* v_a_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; 
v_a_1700_ = lean_ctor_get(v___x_1699_, 0);
lean_inc(v_a_1700_);
v_a_1701_ = lean_ctor_get(v___x_1699_, 1);
lean_inc(v_a_1701_);
lean_dec_ref_known(v___x_1699_, 2);
v___x_1702_ = lean_unsigned_to_nat(1u);
v___x_1703_ = l_Lean_Syntax_getArg(v_pred_1669_, v___x_1702_);
v___x_1704_ = l_Lean_Fmt_fmt(v___x_1703_, v_a_1672_, v_a_1701_);
if (lean_ptr_tag(v___x_1704_) == 0)
{
lean_object* v_a_1705_; lean_object* v_a_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
v_a_1705_ = lean_ctor_get(v___x_1704_, 0);
lean_inc(v_a_1705_);
v_a_1706_ = lean_ctor_get(v___x_1704_, 1);
lean_inc(v_a_1706_);
lean_dec_ref_known(v___x_1704_, 2);
v___x_1707_ = lean_unsigned_to_nat(2u);
v___x_1708_ = l_Lean_Syntax_getArg(v_pred_1669_, v___x_1707_);
lean_dec(v_pred_1669_);
v___x_1709_ = l_Lean_Fmt_fmt(v___x_1708_, v_a_1672_, v_a_1706_);
if (lean_ptr_tag(v___x_1709_) == 0)
{
lean_object* v_a_1710_; lean_object* v_a_1711_; lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1743_; 
v_a_1710_ = lean_ctor_get(v___x_1709_, 0);
v_a_1711_ = lean_ctor_get(v___x_1709_, 1);
v_isSharedCheck_1743_ = !lean_is_exclusive(v___x_1709_);
if (v_isSharedCheck_1743_ == 0)
{
v___x_1713_ = v___x_1709_;
v_isShared_1714_ = v_isSharedCheck_1743_;
goto v_resetjp_1712_;
}
else
{
lean_inc(v_a_1711_);
lean_inc(v_a_1710_);
lean_dec(v___x_1709_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1743_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1741_; 
lean_inc(v_a_1710_);
v___x_1715_ = l_Lean_Fmt_TaggedDoc_flattened(v_a_1710_);
v___x_1716_ = lean_mk_empty_array_with_capacity(v___x_1684_);
lean_inc_ref(v___x_1716_);
v___x_1717_ = lean_array_push(v___x_1716_, v_a_1700_);
v___x_1718_ = lean_array_push(v___x_1717_, v_a_1705_);
lean_inc_ref(v___x_1718_);
v___x_1719_ = lean_array_push(v___x_1718_, v___x_1715_);
v___x_1720_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_1720_, 0, v___x_1685_);
lean_ctor_set_uint8(v___x_1720_, 1, v___x_1681_);
lean_ctor_set_uint8(v___x_1720_, 2, v___x_1685_);
lean_ctor_set_uint8(v___x_1720_, 3, v___x_1685_);
lean_ctor_set_uint8(v___x_1720_, 4, v___x_1681_);
v___x_1721_ = l_Lean_Fmt_Layouts_infixOperator(v___x_1719_, v___x_1720_);
lean_dec_ref_known(v___x_1720_, 0);
v___x_1722_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1722_, 0, v___x_1721_);
v___x_1723_ = lean_obj_once(&l_Lean_Fmt_fmtTermMatches___closed__4, &l_Lean_Fmt_fmtTermMatches___closed__4_once, _init_l_Lean_Fmt_fmtTermMatches___closed__4);
v___x_1724_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_1722_, v___x_1723_);
lean_inc(v_a_1675_);
v___x_1725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1725_, 0, v_a_1675_);
v___x_1726_ = l_Lean_Fmt_TaggedDoc_Component_withSepAfter(v___x_1725_, v___x_1723_);
v___x_1727_ = lean_box(0);
lean_inc(v_a_1678_);
v___x_1728_ = l_Lean_Fmt_TaggedDoc_flattened(v_a_1678_);
v___x_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1728_);
v___x_1730_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1727_);
lean_ctor_set(v___x_1730_, 1, v___x_1729_);
lean_ctor_set(v___x_1730_, 2, v___x_1727_);
v___x_1731_ = lean_array_push(v___x_1716_, v___x_1724_);
v___x_1732_ = lean_array_push(v___x_1731_, v___x_1726_);
v___x_1733_ = lean_array_push(v___x_1732_, v___x_1730_);
v___x_1734_ = l_Lean_Fmt_TaggedDoc_combine(v___x_1733_);
lean_dec_ref(v___x_1733_);
v___x_1735_ = lean_array_push(v___x_1718_, v_a_1710_);
v___x_1736_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_1736_, 0, v___x_1685_);
lean_ctor_set_uint8(v___x_1736_, 1, v___x_1681_);
lean_ctor_set_uint8(v___x_1736_, 2, v___x_1685_);
lean_ctor_set_uint8(v___x_1736_, 3, v___x_1681_);
lean_ctor_set_uint8(v___x_1736_, 4, v___x_1681_);
v___x_1737_ = l_Lean_Fmt_Layouts_infixOperator(v___x_1735_, v___x_1736_);
lean_dec_ref_known(v___x_1736_, 0);
v___x_1738_ = l_Lean_Fmt_Layouts_assignmentDeclaration(v___x_1737_, v_a_1675_, v_a_1678_, v___x_1681_);
v___x_1739_ = l_Lean_Fmt_TaggedDoc_fallbackOnOverflow(v___x_1734_, v___x_1738_);
if (v_isShared_1714_ == 0)
{
lean_ctor_set(v___x_1713_, 0, v___x_1739_);
v___x_1741_ = v___x_1713_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1742_; 
v_reuseFailAlloc_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1742_, 0, v___x_1739_);
lean_ctor_set(v_reuseFailAlloc_1742_, 1, v_a_1711_);
v___x_1741_ = v_reuseFailAlloc_1742_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
return v___x_1741_;
}
}
}
else
{
lean_dec(v_a_1705_);
lean_dec(v_a_1700_);
lean_dec(v_a_1678_);
lean_dec(v_a_1675_);
return v___x_1709_;
}
}
else
{
lean_dec(v_a_1700_);
lean_dec(v_a_1678_);
lean_dec(v_a_1675_);
lean_dec(v_pred_1669_);
return v___x_1704_;
}
}
else
{
lean_dec(v_a_1678_);
lean_dec(v_a_1675_);
lean_dec(v_pred_1669_);
return v___x_1699_;
}
}
}
else
{
lean_object* v___x_1744_; 
lean_dec(v_a_1678_);
lean_dec(v_a_1675_);
v___x_1744_ = l_Lean_Fmt_fmt(v_pred_1669_, v_a_1672_, v_a_1679_);
return v___x_1744_;
}
}
else
{
lean_object* v___x_1745_; 
lean_dec(v_a_1678_);
lean_dec(v_a_1675_);
v___x_1745_ = l_Lean_Fmt_fmt(v_pred_1669_, v_a_1672_, v_a_1679_);
return v___x_1745_;
}
}
else
{
lean_dec(v_a_1675_);
lean_dec(v_pred_1669_);
return v___x_1677_;
}
}
else
{
lean_dec(v_proof_x3f_1671_);
lean_dec(v_pred_1669_);
return v___x_1674_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStepLike___boxed(lean_object* v_pred_1746_, lean_object* v_colonEqTk_x3f_1747_, lean_object* v_proof_x3f_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_){
_start:
{
lean_object* v_res_1751_; 
v_res_1751_ = l_Lean_Fmt_fmtCalcStepLike(v_pred_1746_, v_colonEqTk_x3f_1747_, v_proof_x3f_1748_, v_a_1749_, v_a_1750_);
lean_dec_ref(v_a_1749_);
return v_res_1751_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcFirstStep(lean_object* v_x_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_){
_start:
{
lean_object* v___x_1759_; uint8_t v___x_1760_; 
v___x_1759_ = ((lean_object*)(l_Lean_Fmt_fmtCalcFirstStep___closed__1));
lean_inc(v_x_1756_);
v___x_1760_ = l_Lean_Syntax_isOfKind(v_x_1756_, v___x_1759_);
if (v___x_1760_ == 0)
{
lean_object* v___x_1761_; lean_object* v___x_1762_; 
lean_dec(v_x_1756_);
v___x_1761_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1761_);
lean_ctor_set(v___x_1762_, 1, v_a_1758_);
return v___x_1762_;
}
else
{
lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; uint8_t v___x_1767_; 
v___x_1763_ = lean_unsigned_to_nat(0u);
v___x_1764_ = l_Lean_Syntax_getArg(v_x_1756_, v___x_1763_);
v___x_1765_ = lean_unsigned_to_nat(1u);
v___x_1766_ = l_Lean_Syntax_getArg(v_x_1756_, v___x_1765_);
lean_dec(v_x_1756_);
v___x_1767_ = l_Lean_Syntax_isNone(v___x_1766_);
if (v___x_1767_ == 0)
{
lean_object* v___x_1768_; uint8_t v___x_1769_; 
v___x_1768_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1766_);
v___x_1769_ = l_Lean_Syntax_matchesNull(v___x_1766_, v___x_1768_);
if (v___x_1769_ == 0)
{
lean_object* v___x_1770_; lean_object* v___x_1771_; 
lean_dec(v___x_1766_);
lean_dec(v___x_1764_);
v___x_1770_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1770_);
lean_ctor_set(v___x_1771_, 1, v_a_1758_);
return v___x_1771_;
}
else
{
lean_object* v_colonEqTk_x3f_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; 
v_colonEqTk_x3f_1772_ = l_Lean_Syntax_getArg(v___x_1766_, v___x_1763_);
v___x_1773_ = l_Lean_Syntax_getArg(v___x_1766_, v___x_1765_);
lean_dec(v___x_1766_);
v___x_1774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1774_, 0, v_colonEqTk_x3f_1772_);
v___x_1775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1773_);
v___x_1776_ = l_Lean_Fmt_fmtCalcStepLike(v___x_1764_, v___x_1774_, v___x_1775_, v_a_1757_, v_a_1758_);
return v___x_1776_;
}
}
else
{
lean_object* v___x_1777_; lean_object* v___x_1778_; 
lean_dec(v___x_1766_);
v___x_1777_ = lean_box(0);
v___x_1778_ = l_Lean_Fmt_fmtCalcStepLike(v___x_1764_, v___x_1777_, v___x_1777_, v_a_1757_, v_a_1758_);
return v___x_1778_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcFirstStep___boxed(lean_object* v_x_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_){
_start:
{
lean_object* v_res_1782_; 
v_res_1782_ = l_Lean_Fmt_fmtCalcFirstStep(v_x_1779_, v_a_1780_, v_a_1781_);
lean_dec_ref(v_a_1780_);
return v_res_1782_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1(){
_start:
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; 
v___x_1789_ = l_Lean_Fmt_fmtAttribute;
v___x_1790_ = ((lean_object*)(l_Lean_Fmt_fmtCalcFirstStep___closed__1));
v___x_1791_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___closed__1));
v___x_1792_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCalcFirstStep___boxed), 3, 0);
v___x_1793_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1789_, v___x_1790_, v___x_1791_, v___x_1792_);
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1___boxed(lean_object* v_a_1794_){
_start:
{
lean_object* v_res_1795_; 
v_res_1795_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1();
return v_res_1795_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStep(lean_object* v_x_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_){
_start:
{
lean_object* v___x_1803_; uint8_t v___x_1804_; 
v___x_1803_ = ((lean_object*)(l_Lean_Fmt_fmtCalcStep___closed__1));
lean_inc(v_x_1800_);
v___x_1804_ = l_Lean_Syntax_isOfKind(v_x_1800_, v___x_1803_);
if (v___x_1804_ == 0)
{
lean_object* v___x_1805_; lean_object* v___x_1806_; 
lean_dec(v_x_1800_);
v___x_1805_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1806_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1806_, 0, v___x_1805_);
lean_ctor_set(v___x_1806_, 1, v_a_1802_);
return v___x_1806_;
}
else
{
lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v_colonEqTk_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1807_ = lean_unsigned_to_nat(0u);
v___x_1808_ = l_Lean_Syntax_getArg(v_x_1800_, v___x_1807_);
v___x_1809_ = lean_unsigned_to_nat(1u);
v_colonEqTk_1810_ = l_Lean_Syntax_getArg(v_x_1800_, v___x_1809_);
v___x_1811_ = lean_unsigned_to_nat(2u);
v___x_1812_ = l_Lean_Syntax_getArg(v_x_1800_, v___x_1811_);
lean_dec(v_x_1800_);
v___x_1813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1813_, 0, v_colonEqTk_1810_);
v___x_1814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1812_);
v___x_1815_ = l_Lean_Fmt_fmtCalcStepLike(v___x_1808_, v___x_1813_, v___x_1814_, v_a_1801_, v_a_1802_);
return v___x_1815_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcStep___boxed(lean_object* v_x_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_){
_start:
{
lean_object* v_res_1819_; 
v_res_1819_ = l_Lean_Fmt_fmtCalcStep(v_x_1816_, v_a_1817_, v_a_1818_);
lean_dec_ref(v_a_1817_);
return v_res_1819_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1(){
_start:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; 
v___x_1826_ = l_Lean_Fmt_fmtAttribute;
v___x_1827_ = ((lean_object*)(l_Lean_Fmt_fmtCalcStep___closed__1));
v___x_1828_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___closed__1));
v___x_1829_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCalcStep___boxed), 3, 0);
v___x_1830_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1826_, v___x_1827_, v___x_1828_, v___x_1829_);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1___boxed(lean_object* v_a_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1();
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCalcSteps_spec__0(size_t v_sz_1833_, size_t v_i_1834_, lean_object* v_bs_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_){
_start:
{
uint8_t v___x_1838_; 
v___x_1838_ = lean_usize_dec_lt(v_i_1834_, v_sz_1833_);
if (v___x_1838_ == 0)
{
lean_object* v___x_1839_; 
v___x_1839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1839_, 0, v_bs_1835_);
lean_ctor_set(v___x_1839_, 1, v___y_1837_);
return v___x_1839_;
}
else
{
lean_object* v_v_1840_; lean_object* v___x_1841_; 
v_v_1840_ = lean_array_uget_borrowed(v_bs_1835_, v_i_1834_);
lean_inc(v_v_1840_);
v___x_1841_ = l_Lean_Fmt_fmt(v_v_1840_, v___y_1836_, v___y_1837_);
if (lean_ptr_tag(v___x_1841_) == 0)
{
lean_object* v_a_1842_; lean_object* v_a_1843_; lean_object* v___x_1844_; lean_object* v_bs_x27_1845_; size_t v___x_1846_; size_t v___x_1847_; lean_object* v___x_1848_; 
v_a_1842_ = lean_ctor_get(v___x_1841_, 0);
lean_inc(v_a_1842_);
v_a_1843_ = lean_ctor_get(v___x_1841_, 1);
lean_inc(v_a_1843_);
lean_dec_ref_known(v___x_1841_, 2);
v___x_1844_ = lean_unsigned_to_nat(0u);
v_bs_x27_1845_ = lean_array_uset(v_bs_1835_, v_i_1834_, v___x_1844_);
v___x_1846_ = ((size_t)1ULL);
v___x_1847_ = lean_usize_add(v_i_1834_, v___x_1846_);
v___x_1848_ = lean_array_uset(v_bs_x27_1845_, v_i_1834_, v_a_1842_);
v_i_1834_ = v___x_1847_;
v_bs_1835_ = v___x_1848_;
v___y_1837_ = v_a_1843_;
goto _start;
}
else
{
lean_object* v_a_1850_; lean_object* v_a_1851_; lean_object* v___x_1853_; uint8_t v_isShared_1854_; uint8_t v_isSharedCheck_1858_; 
lean_dec_ref(v_bs_1835_);
v_a_1850_ = lean_ctor_get(v___x_1841_, 0);
v_a_1851_ = lean_ctor_get(v___x_1841_, 1);
v_isSharedCheck_1858_ = !lean_is_exclusive(v___x_1841_);
if (v_isSharedCheck_1858_ == 0)
{
v___x_1853_ = v___x_1841_;
v_isShared_1854_ = v_isSharedCheck_1858_;
goto v_resetjp_1852_;
}
else
{
lean_inc(v_a_1851_);
lean_inc(v_a_1850_);
lean_dec(v___x_1841_);
v___x_1853_ = lean_box(0);
v_isShared_1854_ = v_isSharedCheck_1858_;
goto v_resetjp_1852_;
}
v_resetjp_1852_:
{
lean_object* v___x_1856_; 
if (v_isShared_1854_ == 0)
{
v___x_1856_ = v___x_1853_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1857_; 
v_reuseFailAlloc_1857_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1857_, 0, v_a_1850_);
lean_ctor_set(v_reuseFailAlloc_1857_, 1, v_a_1851_);
v___x_1856_ = v_reuseFailAlloc_1857_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
return v___x_1856_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCalcSteps_spec__0___boxed(lean_object* v_sz_1859_, lean_object* v_i_1860_, lean_object* v_bs_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_){
_start:
{
size_t v_sz_boxed_1864_; size_t v_i_boxed_1865_; lean_object* v_res_1866_; 
v_sz_boxed_1864_ = lean_unbox_usize(v_sz_1859_);
lean_dec(v_sz_1859_);
v_i_boxed_1865_ = lean_unbox_usize(v_i_1860_);
lean_dec(v_i_1860_);
v_res_1866_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCalcSteps_spec__0(v_sz_boxed_1864_, v_i_boxed_1865_, v_bs_1861_, v___y_1862_, v___y_1863_);
lean_dec_ref(v___y_1862_);
return v_res_1866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcSteps(lean_object* v_calcSteps_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_){
_start:
{
lean_object* v___x_1870_; lean_object* v___x_1871_; 
v___x_1870_ = lean_unsigned_to_nat(0u);
v___x_1871_ = l_Lean_Fmt_getStxArg_x21___redArg(v_calcSteps_1867_, v___x_1870_, v_a_1869_);
if (lean_ptr_tag(v___x_1871_) == 0)
{
lean_object* v_a_1872_; lean_object* v_a_1873_; lean_object* v___x_1874_; 
v_a_1872_ = lean_ctor_get(v___x_1871_, 0);
lean_inc(v_a_1872_);
v_a_1873_ = lean_ctor_get(v___x_1871_, 1);
lean_inc(v_a_1873_);
lean_dec_ref_known(v___x_1871_, 2);
v___x_1874_ = l_Lean_Fmt_fmt(v_a_1872_, v_a_1868_, v_a_1873_);
if (lean_ptr_tag(v___x_1874_) == 0)
{
lean_object* v_a_1875_; lean_object* v_a_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v_a_1875_ = lean_ctor_get(v___x_1874_, 0);
lean_inc(v_a_1875_);
v_a_1876_ = lean_ctor_get(v___x_1874_, 1);
lean_inc(v_a_1876_);
lean_dec_ref_known(v___x_1874_, 2);
v___x_1877_ = lean_unsigned_to_nat(1u);
v___x_1878_ = l_Lean_Fmt_getStxArg_x21___redArg(v_calcSteps_1867_, v___x_1877_, v_a_1876_);
if (lean_ptr_tag(v___x_1878_) == 0)
{
lean_object* v_a_1879_; lean_object* v_a_1880_; lean_object* v___x_1881_; size_t v_sz_1882_; size_t v___x_1883_; lean_object* v___x_1884_; 
v_a_1879_ = lean_ctor_get(v___x_1878_, 0);
lean_inc(v_a_1879_);
v_a_1880_ = lean_ctor_get(v___x_1878_, 1);
lean_inc(v_a_1880_);
lean_dec_ref_known(v___x_1878_, 2);
v___x_1881_ = l_Lean_Syntax_getArgs(v_a_1879_);
lean_dec(v_a_1879_);
v_sz_1882_ = lean_array_size(v___x_1881_);
v___x_1883_ = ((size_t)0ULL);
v___x_1884_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtCalcSteps_spec__0(v_sz_1882_, v___x_1883_, v___x_1881_, v_a_1868_, v_a_1880_);
if (lean_ptr_tag(v___x_1884_) == 0)
{
lean_object* v_a_1885_; lean_object* v_a_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1896_; 
v_a_1885_ = lean_ctor_get(v___x_1884_, 0);
v_a_1886_ = lean_ctor_get(v___x_1884_, 1);
v_isSharedCheck_1896_ = !lean_is_exclusive(v___x_1884_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1888_ = v___x_1884_;
v_isShared_1889_ = v_isSharedCheck_1896_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_a_1886_);
lean_inc(v_a_1885_);
lean_dec(v___x_1884_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1896_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1894_; 
v___x_1890_ = lean_mk_empty_array_with_capacity(v___x_1877_);
v___x_1891_ = lean_array_push(v___x_1890_, v_a_1875_);
v___x_1892_ = l_Array_append___redArg(v___x_1891_, v_a_1885_);
lean_dec(v_a_1885_);
if (v_isShared_1889_ == 0)
{
lean_ctor_set(v___x_1888_, 0, v___x_1892_);
v___x_1894_ = v___x_1888_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v___x_1892_);
lean_ctor_set(v_reuseFailAlloc_1895_, 1, v_a_1886_);
v___x_1894_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
return v___x_1894_;
}
}
}
else
{
lean_dec(v_a_1875_);
return v___x_1884_;
}
}
else
{
lean_object* v_a_1897_; lean_object* v_a_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1905_; 
lean_dec(v_a_1875_);
v_a_1897_ = lean_ctor_get(v___x_1878_, 0);
v_a_1898_ = lean_ctor_get(v___x_1878_, 1);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1878_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1900_ = v___x_1878_;
v_isShared_1901_ = v_isSharedCheck_1905_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_a_1898_);
lean_inc(v_a_1897_);
lean_dec(v___x_1878_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1905_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v___x_1903_; 
if (v_isShared_1901_ == 0)
{
v___x_1903_ = v___x_1900_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v_a_1897_);
lean_ctor_set(v_reuseFailAlloc_1904_, 1, v_a_1898_);
v___x_1903_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
return v___x_1903_;
}
}
}
}
else
{
lean_object* v_a_1906_; lean_object* v_a_1907_; lean_object* v___x_1909_; uint8_t v_isShared_1910_; uint8_t v_isSharedCheck_1914_; 
v_a_1906_ = lean_ctor_get(v___x_1874_, 0);
v_a_1907_ = lean_ctor_get(v___x_1874_, 1);
v_isSharedCheck_1914_ = !lean_is_exclusive(v___x_1874_);
if (v_isSharedCheck_1914_ == 0)
{
v___x_1909_ = v___x_1874_;
v_isShared_1910_ = v_isSharedCheck_1914_;
goto v_resetjp_1908_;
}
else
{
lean_inc(v_a_1907_);
lean_inc(v_a_1906_);
lean_dec(v___x_1874_);
v___x_1909_ = lean_box(0);
v_isShared_1910_ = v_isSharedCheck_1914_;
goto v_resetjp_1908_;
}
v_resetjp_1908_:
{
lean_object* v___x_1912_; 
if (v_isShared_1910_ == 0)
{
v___x_1912_ = v___x_1909_;
goto v_reusejp_1911_;
}
else
{
lean_object* v_reuseFailAlloc_1913_; 
v_reuseFailAlloc_1913_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1913_, 0, v_a_1906_);
lean_ctor_set(v_reuseFailAlloc_1913_, 1, v_a_1907_);
v___x_1912_ = v_reuseFailAlloc_1913_;
goto v_reusejp_1911_;
}
v_reusejp_1911_:
{
return v___x_1912_;
}
}
}
}
else
{
lean_object* v_a_1915_; lean_object* v_a_1916_; lean_object* v___x_1918_; uint8_t v_isShared_1919_; uint8_t v_isSharedCheck_1923_; 
v_a_1915_ = lean_ctor_get(v___x_1871_, 0);
v_a_1916_ = lean_ctor_get(v___x_1871_, 1);
v_isSharedCheck_1923_ = !lean_is_exclusive(v___x_1871_);
if (v_isSharedCheck_1923_ == 0)
{
v___x_1918_ = v___x_1871_;
v_isShared_1919_ = v_isSharedCheck_1923_;
goto v_resetjp_1917_;
}
else
{
lean_inc(v_a_1916_);
lean_inc(v_a_1915_);
lean_dec(v___x_1871_);
v___x_1918_ = lean_box(0);
v_isShared_1919_ = v_isSharedCheck_1923_;
goto v_resetjp_1917_;
}
v_resetjp_1917_:
{
lean_object* v___x_1921_; 
if (v_isShared_1919_ == 0)
{
v___x_1921_ = v___x_1918_;
goto v_reusejp_1920_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_a_1915_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v_a_1916_);
v___x_1921_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1920_;
}
v_reusejp_1920_:
{
return v___x_1921_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcSteps___boxed(lean_object* v_calcSteps_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_){
_start:
{
lean_object* v_res_1927_; 
v_res_1927_ = l_Lean_Fmt_fmtCalcSteps(v_calcSteps_1924_, v_a_1925_, v_a_1926_);
lean_dec_ref(v_a_1925_);
lean_dec(v_calcSteps_1924_);
return v_res_1927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalc(lean_object* v_calcTk_1928_, lean_object* v_calcSteps_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_){
_start:
{
lean_object* v___x_1932_; 
v___x_1932_ = l_Lean_Fmt_fmt(v_calcTk_1928_, v_a_1930_, v_a_1931_);
if (lean_ptr_tag(v___x_1932_) == 0)
{
lean_object* v_a_1933_; lean_object* v_a_1934_; lean_object* v___x_1935_; 
v_a_1933_ = lean_ctor_get(v___x_1932_, 0);
lean_inc(v_a_1933_);
v_a_1934_ = lean_ctor_get(v___x_1932_, 1);
lean_inc(v_a_1934_);
lean_dec_ref_known(v___x_1932_, 2);
v___x_1935_ = l_Lean_Fmt_fmtCalcSteps(v_calcSteps_1929_, v_a_1930_, v_a_1934_);
if (lean_ptr_tag(v___x_1935_) == 0)
{
lean_object* v_a_1936_; lean_object* v_a_1937_; lean_object* v___x_1939_; uint8_t v_isShared_1940_; uint8_t v_isSharedCheck_1948_; 
v_a_1936_ = lean_ctor_get(v___x_1935_, 0);
v_a_1937_ = lean_ctor_get(v___x_1935_, 1);
v_isSharedCheck_1948_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_1948_ == 0)
{
v___x_1939_ = v___x_1935_;
v_isShared_1940_ = v_isSharedCheck_1948_;
goto v_resetjp_1938_;
}
else
{
lean_inc(v_a_1937_);
lean_inc(v_a_1936_);
lean_dec(v___x_1935_);
v___x_1939_ = lean_box(0);
v_isShared_1940_ = v_isSharedCheck_1948_;
goto v_resetjp_1938_;
}
v_resetjp_1938_:
{
lean_object* v___x_1941_; lean_object* v___x_1942_; uint8_t v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1946_; 
v___x_1941_ = l_Lean_Fmt_Layouts_lines(v_a_1936_);
lean_dec(v_a_1936_);
v___x_1942_ = l_Lean_Fmt_TaggedDoc_withPosition(v___x_1941_);
v___x_1943_ = 1;
v___x_1944_ = l_Lean_Fmt_Layouts_keywordPrefixedSeq(v_a_1933_, v___x_1942_, v___x_1943_);
if (v_isShared_1940_ == 0)
{
lean_ctor_set(v___x_1939_, 0, v___x_1944_);
v___x_1946_ = v___x_1939_;
goto v_reusejp_1945_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v___x_1944_);
lean_ctor_set(v_reuseFailAlloc_1947_, 1, v_a_1937_);
v___x_1946_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1945_;
}
v_reusejp_1945_:
{
return v___x_1946_;
}
}
}
else
{
lean_object* v_a_1949_; lean_object* v_a_1950_; lean_object* v___x_1952_; uint8_t v_isShared_1953_; uint8_t v_isSharedCheck_1957_; 
lean_dec(v_a_1933_);
v_a_1949_ = lean_ctor_get(v___x_1935_, 0);
v_a_1950_ = lean_ctor_get(v___x_1935_, 1);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1952_ = v___x_1935_;
v_isShared_1953_ = v_isSharedCheck_1957_;
goto v_resetjp_1951_;
}
else
{
lean_inc(v_a_1950_);
lean_inc(v_a_1949_);
lean_dec(v___x_1935_);
v___x_1952_ = lean_box(0);
v_isShared_1953_ = v_isSharedCheck_1957_;
goto v_resetjp_1951_;
}
v_resetjp_1951_:
{
lean_object* v___x_1955_; 
if (v_isShared_1953_ == 0)
{
v___x_1955_ = v___x_1952_;
goto v_reusejp_1954_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v_a_1949_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v_a_1950_);
v___x_1955_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1954_;
}
v_reusejp_1954_:
{
return v___x_1955_;
}
}
}
}
else
{
return v___x_1932_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalc___boxed(lean_object* v_calcTk_1958_, lean_object* v_calcSteps_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_){
_start:
{
lean_object* v_res_1962_; 
v_res_1962_ = l_Lean_Fmt_fmtCalc(v_calcTk_1958_, v_calcSteps_1959_, v_a_1960_, v_a_1961_);
lean_dec_ref(v_a_1960_);
lean_dec(v_calcSteps_1959_);
return v_res_1962_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTerm(lean_object* v_x_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_){
_start:
{
lean_object* v___x_1974_; uint8_t v___x_1975_; 
v___x_1974_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTerm___closed__1));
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
lean_object* v___x_1978_; lean_object* v_steps_1979_; lean_object* v___x_1980_; uint8_t v___x_1981_; 
v___x_1978_ = lean_unsigned_to_nat(1u);
v_steps_1979_ = l_Lean_Syntax_getArg(v_x_1971_, v___x_1978_);
v___x_1980_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTerm___closed__3));
lean_inc(v_steps_1979_);
v___x_1981_ = l_Lean_Syntax_isOfKind(v_steps_1979_, v___x_1980_);
if (v___x_1981_ == 0)
{
lean_object* v___x_1982_; lean_object* v___x_1983_; 
lean_dec(v_steps_1979_);
lean_dec(v_x_1971_);
v___x_1982_ = l_Lean_Fmt_Error_partialFormatter;
v___x_1983_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1982_);
lean_ctor_set(v___x_1983_, 1, v_a_1973_);
return v___x_1983_;
}
else
{
lean_object* v___x_1984_; lean_object* v_calcTk_1985_; lean_object* v___x_1986_; 
v___x_1984_ = lean_unsigned_to_nat(0u);
v_calcTk_1985_ = l_Lean_Syntax_getArg(v_x_1971_, v___x_1984_);
lean_dec(v_x_1971_);
v___x_1986_ = l_Lean_Fmt_fmtCalc(v_calcTk_1985_, v_steps_1979_, v_a_1972_, v_a_1973_);
lean_dec(v_steps_1979_);
return v___x_1986_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTerm___boxed(lean_object* v_x_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_){
_start:
{
lean_object* v_res_1990_; 
v_res_1990_ = l_Lean_Fmt_fmtCalcTerm(v_x_1987_, v_a_1988_, v_a_1989_);
lean_dec_ref(v_a_1988_);
return v_res_1990_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1(){
_start:
{
lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_1997_ = l_Lean_Fmt_fmtAttribute;
v___x_1998_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTerm___closed__1));
v___x_1999_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___closed__1));
v___x_2000_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCalcTerm___boxed), 3, 0);
v___x_2001_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1997_, v___x_1998_, v___x_1999_, v___x_2000_);
return v___x_2001_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1___boxed(lean_object* v_a_2002_){
_start:
{
lean_object* v_res_2003_; 
v_res_2003_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1();
return v_res_2003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTactic(lean_object* v_x_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_){
_start:
{
lean_object* v___x_2011_; uint8_t v___x_2012_; 
v___x_2011_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTactic___closed__1));
lean_inc(v_x_2008_);
v___x_2012_ = l_Lean_Syntax_isOfKind(v_x_2008_, v___x_2011_);
if (v___x_2012_ == 0)
{
lean_object* v___x_2013_; lean_object* v___x_2014_; 
lean_dec(v_x_2008_);
v___x_2013_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2014_, 0, v___x_2013_);
lean_ctor_set(v___x_2014_, 1, v_a_2010_);
return v___x_2014_;
}
else
{
lean_object* v___x_2015_; lean_object* v_steps_2016_; lean_object* v___x_2017_; uint8_t v___x_2018_; 
v___x_2015_ = lean_unsigned_to_nat(1u);
v_steps_2016_ = l_Lean_Syntax_getArg(v_x_2008_, v___x_2015_);
v___x_2017_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTerm___closed__3));
lean_inc(v_steps_2016_);
v___x_2018_ = l_Lean_Syntax_isOfKind(v_steps_2016_, v___x_2017_);
if (v___x_2018_ == 0)
{
lean_object* v___x_2019_; lean_object* v___x_2020_; 
lean_dec(v_steps_2016_);
lean_dec(v_x_2008_);
v___x_2019_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2020_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2020_, 0, v___x_2019_);
lean_ctor_set(v___x_2020_, 1, v_a_2010_);
return v___x_2020_;
}
else
{
lean_object* v___x_2021_; lean_object* v_calcTk_2022_; lean_object* v___x_2023_; 
v___x_2021_ = lean_unsigned_to_nat(0u);
v_calcTk_2022_ = l_Lean_Syntax_getArg(v_x_2008_, v___x_2021_);
lean_dec(v_x_2008_);
v___x_2023_ = l_Lean_Fmt_fmtCalc(v_calcTk_2022_, v_steps_2016_, v_a_2009_, v_a_2010_);
lean_dec(v_steps_2016_);
return v___x_2023_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtCalcTactic___boxed(lean_object* v_x_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_){
_start:
{
lean_object* v_res_2027_; 
v_res_2027_ = l_Lean_Fmt_fmtCalcTactic(v_x_2024_, v_a_2025_, v_a_2026_);
lean_dec_ref(v_a_2025_);
return v_res_2027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1(){
_start:
{
lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; 
v___x_2034_ = l_Lean_Fmt_fmtAttribute;
v___x_2035_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTactic___closed__1));
v___x_2036_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___closed__1));
v___x_2037_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtCalcTactic___boxed), 3, 0);
v___x_2038_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2034_, v___x_2035_, v___x_2036_, v___x_2037_);
return v___x_2038_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1___boxed(lean_object* v_a_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1();
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCalc(lean_object* v_x_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_){
_start:
{
lean_object* v___x_2048_; uint8_t v___x_2049_; 
v___x_2048_ = ((lean_object*)(l_Lean_Fmt_fmtConvCalc___closed__1));
lean_inc(v_x_2045_);
v___x_2049_ = l_Lean_Syntax_isOfKind(v_x_2045_, v___x_2048_);
if (v___x_2049_ == 0)
{
lean_object* v___x_2050_; lean_object* v___x_2051_; 
lean_dec(v_x_2045_);
v___x_2050_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2051_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2051_, 0, v___x_2050_);
lean_ctor_set(v___x_2051_, 1, v_a_2047_);
return v___x_2051_;
}
else
{
lean_object* v___x_2052_; lean_object* v_steps_2053_; lean_object* v___x_2054_; uint8_t v___x_2055_; 
v___x_2052_ = lean_unsigned_to_nat(1u);
v_steps_2053_ = l_Lean_Syntax_getArg(v_x_2045_, v___x_2052_);
v___x_2054_ = ((lean_object*)(l_Lean_Fmt_fmtCalcTerm___closed__3));
lean_inc(v_steps_2053_);
v___x_2055_ = l_Lean_Syntax_isOfKind(v_steps_2053_, v___x_2054_);
if (v___x_2055_ == 0)
{
lean_object* v___x_2056_; lean_object* v___x_2057_; 
lean_dec(v_steps_2053_);
lean_dec(v_x_2045_);
v___x_2056_ = l_Lean_Fmt_Error_partialFormatter;
v___x_2057_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2057_, 0, v___x_2056_);
lean_ctor_set(v___x_2057_, 1, v_a_2047_);
return v___x_2057_;
}
else
{
lean_object* v___x_2058_; lean_object* v_calcTk_2059_; lean_object* v___x_2060_; 
v___x_2058_ = lean_unsigned_to_nat(0u);
v_calcTk_2059_ = l_Lean_Syntax_getArg(v_x_2045_, v___x_2058_);
lean_dec(v_x_2045_);
v___x_2060_ = l_Lean_Fmt_fmtCalc(v_calcTk_2059_, v_steps_2053_, v_a_2046_, v_a_2047_);
lean_dec(v_steps_2053_);
return v___x_2060_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConvCalc___boxed(lean_object* v_x_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_){
_start:
{
lean_object* v_res_2064_; 
v_res_2064_ = l_Lean_Fmt_fmtConvCalc(v_x_2061_, v_a_2062_, v_a_2063_);
lean_dec_ref(v_a_2062_);
return v_res_2064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1(){
_start:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; 
v___x_2071_ = l_Lean_Fmt_fmtAttribute;
v___x_2072_ = ((lean_object*)(l_Lean_Fmt_fmtConvCalc___closed__1));
v___x_2073_ = ((lean_object*)(l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___closed__1));
v___x_2074_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtConvCalc___boxed), 3, 0);
v___x_2075_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_2071_, v___x_2072_, v___x_2073_, v___x_2074_);
return v___x_2075_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1___boxed(lean_object* v_a_2076_){
_start:
{
lean_object* v_res_2077_; 
v_res_2077_ = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1();
return v_res_2077_;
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
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTermMatches___regBuiltin_Lean_Fmt_fmtTermMatches__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnbracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtUnbracketedExplicitBinders__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtBracketedExplicitBinders___regBuiltin_Lean_Fmt_fmtBracketedExplicitBinders__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExists___regBuiltin_Lean_Fmt_fmtExists__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtExistsKeyword___regBuiltin_Lean_Fmt_fmtExistsKeyword__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigma___regBuiltin_Lean_Fmt_fmtSigma__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigma___regBuiltin_Lean_Fmt_fmtPSigma__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtTimes = _init_l_Lean_Fmt_fmtTimes();
lean_mark_persistent(l_Lean_Fmt_fmtTimes);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes___regBuiltin_Lean_Fmt_fmtTimes__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtSigmaTimes = _init_l_Lean_Fmt_fmtSigmaTimes();
lean_mark_persistent(l_Lean_Fmt_fmtSigmaTimes);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSigmaTimes___regBuiltin_Lean_Fmt_fmtSigmaTimes__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtTimes_x27 = _init_l_Lean_Fmt_fmtTimes_x27();
lean_mark_persistent(l_Lean_Fmt_fmtTimes_x27);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtTimes_x27___regBuiltin_Lean_Fmt_fmtTimes_x27__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtPSigmaTimes = _init_l_Lean_Fmt_fmtPSigmaTimes();
lean_mark_persistent(l_Lean_Fmt_fmtPSigmaTimes);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtPSigmaTimes___regBuiltin_Lean_Fmt_fmtPSigmaTimes__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSetNotation___regBuiltin_Lean_Fmt_fmtSetNotation__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Fmt_fmtUnifConstraint = _init_l_Lean_Fmt_fmtUnifConstraint();
lean_mark_persistent(l_Lean_Fmt_fmtUnifConstraint);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifConstraint___regBuiltin_Lean_Fmt_fmtUnifConstraint__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtUnifHint___regBuiltin_Lean_Fmt_fmtUnifHint__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtClassAbbrev___regBuiltin_Lean_Fmt_fmtClassAbbrev__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtFunext___regBuiltin_Lean_Fmt_fmtFunext__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCdotTactic___regBuiltin_Lean_Fmt_fmtCdotTactic__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtSolve___regBuiltin_Lean_Fmt_fmtSolve__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcFirstStep___regBuiltin_Lean_Fmt_fmtCalcFirstStep__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcStep___regBuiltin_Lean_Fmt_fmtCalcStep__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTerm___regBuiltin_Lean_Fmt_fmtCalcTerm__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtCalcTactic___regBuiltin_Lean_Fmt_fmtCalcTactic__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_Formatters_Init_NotationExtra_0__Lean_Fmt_fmtConvCalc___regBuiltin_Lean_Fmt_fmtConvCalc__1();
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
