// Lean compiler output
// Module: Lean.Fmt.FmtM.Basic
// Imports: public import Lean.Fmt.FmtM.Layouts import Lean.Fmt.Util.RangeTree import Lean.Fmt.FmtM.Comments meta import Lean.Parser.Term.Basic import Init.Data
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
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
extern lean_object* l_Lean_Fmt_quantifierFmtAttribute;
lean_object* l_Lean_KeyedDeclsAttribute_getValues___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_head_x3f___redArg(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_fmtAttribute;
lean_object* l_Lean_Fmt_keyedFmtProvider___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_instInhabitedComment_default;
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_hardNl;
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_Range_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Comment_render(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_Lean_Fmt_Doc_text___override___redArg(lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_hardNl___redArg();
lean_object* l_Lean_Fmt_Doc_joinUsing___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_untagged(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_oneOf(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_free(lean_object*);
uint8_t l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(lean_object*);
uint8_t l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(lean_object*);
lean_object* l_Lean_Fmt_Doc_append___override___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_parseComments(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Syntax_getTrailing_x3f(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_taggedWhitespace___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_join(lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_empty;
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isAtom(lean_object*);
extern lean_object* l_Lean_Fmt_infixFmtAttribute;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_CommentCollector_Context_trailingComments(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailInfo(lean_object*);
lean_object* l_Lean_SourceInfo_getRange_x3f(uint8_t, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Nat_decLt___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_binSearchRightmost___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_Error_partialFormatter;
uint8_t l_Lean_Syntax_isMissing(lean_object*);
extern lean_object* l_Lean_Fmt_TaggedDoc_failure;
lean_object* l_Lean_Fmt_getFmtProviders(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_mkRawFallback(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_markMultiLineRaw(lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_nested(lean_object*);
lean_object* l_Lean_Fmt_Doc_aligned___override___redArg(lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_instInhabitedError_default;
lean_object* l_EStateM_instInhabited___redArg___lam__0(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_instInhabitedSyntaxLineInfo_default;
lean_object* l_String_Pos_Raw_offsetOfPosAux(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Substring_Raw_splitOn(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getLeading_x3f(lean_object*);
extern lean_object* l_instInhabitedRaw__1;
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Doc_unindented___override___redArg(uint8_t, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_taggedText___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_text___redArg(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Syntax_instHashableRange_hash(lean_object*);
uint8_t l_Lean_Syntax_instBEqRange_beq(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_tag___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_ShareCommon_objectFactory;
lean_object* lean_state_sharecommon(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_postfixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getAtomVal(lean_object*);
extern uint32_t l_Lean_idEndEscape;
extern uint32_t l_Lean_idBeginEscape;
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_Lean_isLetterLike(uint32_t);
uint8_t l_Lean_isSubScriptAlnum(uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
extern lean_object* l_String_instInhabitedSlice;
lean_object* l_Substring_Raw_nextn(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(lean_object*, lean_object*);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(lean_object*);
uint8_t l_Lean_Fmt_instBEqInfixOperationPrecs_beq(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_infixOperator(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
uint8_t l_Lean_Fmt_TaggedDoc_isRawFallback(lean_object*);
lean_object* l_Lean_Fmt_PtrKey_ofKey___redArg(lean_object*);
uint8_t l_Lean_Fmt_instBEqDefaultCost_beq___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_horizontalOrVertical(lean_object*, uint8_t);
lean_object* l_Lean_Fmt_Layouts_quantified(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_Layouts_sepArray(lean_object*, lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_obj_tag_nat(lean_object*);
extern lean_object* l_Lean_Fmt_conditionalFmtAttribute;
lean_object* l_Lean_Fmt_Layouts_prefixOperator(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_instInhabitedTaggedDoc_default;
lean_object* l_Lean_Fmt_Layouts_conditional(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Fmt_addBuiltinFmtProvider(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x3f(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_taggedNode___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Fmt_addBuiltinCommentCollector(lean_object*, lean_object*);
extern lean_object* l_Lean_Fmt_firstSyntaxTagId;
lean_object* l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces_spec__0(lean_object*, lean_object*);
static const lean_string_object l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__1 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__1_value;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__2;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__3;
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__4;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Fmt_FmtM_Basic_0__String_deindent___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__String_deindent___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__String_deindent___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__String_deindent(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FmtM_Result_ofFinalState___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FmtM_Result_ofFinalState(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_FmtM_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_FmtM_run___redArg___closed__0;
static lean_once_cell_t l_Lean_FmtM_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_FmtM_run___redArg___closed__1;
static lean_once_cell_t l_Lean_FmtM_run___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_FmtM_run___redArg___closed__2;
static lean_once_cell_t l_Lean_FmtM_run___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_FmtM_run___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_FmtM_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FmtM_run___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_FmtM_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FmtM_run___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_FormattedWhitespace_merge(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__0___boxed(lean_object*);
static const lean_string_object l_Lean_Fmt_getLineInfo_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Fmt.FmtM.Basic"};
static const lean_object* l_Lean_Fmt_getLineInfo_x21___closed__0 = (const lean_object*)&l_Lean_Fmt_getLineInfo_x21___closed__0_value;
static const lean_string_object l_Lean_Fmt_getLineInfo_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Fmt.getLineInfo!"};
static const lean_object* l_Lean_Fmt_getLineInfo_x21___closed__1 = (const lean_object*)&l_Lean_Fmt_getLineInfo_x21___closed__1_value;
static const lean_string_object l_Lean_Fmt_getLineInfo_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 75, .m_capacity = 75, .m_length = 74, .m_data = "assertion violation: lineInfo.startPos <= pos && pos <= lineInfo.endPos\n  "};
static const lean_object* l_Lean_Fmt_getLineInfo_x21___closed__2 = (const lean_object*)&l_Lean_Fmt_getLineInfo_x21___closed__2_value;
static lean_once_cell_t l_Lean_Fmt_getLineInfo_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_getLineInfo_x21___closed__3;
static const lean_closure_object l_Lean_Fmt_getLineInfo_x21___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_getLineInfo_x21___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_getLineInfo_x21___closed__4 = (const lean_object*)&l_Lean_Fmt_getLineInfo_x21___closed__4_value;
static const lean_closure_object l_Lean_Fmt_getLineInfo_x21___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_decLt___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_getLineInfo_x21___closed__5 = (const lean_object*)&l_Lean_Fmt_getLineInfo_x21___closed__5_value;
static const lean_string_object l_Lean_Fmt_getLineInfo_x21___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Lean_Fmt_getLineInfo_x21___closed__6 = (const lean_object*)&l_Lean_Fmt_getLineInfo_x21___closed__6_value;
static const lean_string_object l_Lean_Fmt_getLineInfo_x21___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Lean_Fmt_getLineInfo_x21___closed__7 = (const lean_object*)&l_Lean_Fmt_getLineInfo_x21___closed__7_value;
static const lean_string_object l_Lean_Fmt_getLineInfo_x21___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Lean_Fmt_getLineInfo_x21___closed__8 = (const lean_object*)&l_Lean_Fmt_getLineInfo_x21___closed__8_value;
static lean_once_cell_t l_Lean_Fmt_getLineInfo_x21___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_getLineInfo_x21___closed__9;
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfos_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfos_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_getLineInfos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_getLineInfos___closed__0 = (const lean_object*)&l_Lean_Fmt_getLineInfos___closed__0_value;
static const lean_string_object l_Lean_Fmt_getLineInfos___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Fmt.getLineInfos"};
static const lean_object* l_Lean_Fmt_getLineInfos___closed__1 = (const lean_object*)&l_Lean_Fmt_getLineInfos___closed__1_value;
static const lean_string_object l_Lean_Fmt_getLineInfos___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "assertion violation: !lineInfos.isEmpty\n  "};
static const lean_object* l_Lean_Fmt_getLineInfos___closed__2 = (const lean_object*)&l_Lean_Fmt_getLineInfos___closed__2_value;
static lean_once_cell_t l_Lean_Fmt_getLineInfos___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_getLineInfos___closed__3;
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfos(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfos___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getNextLineInfo_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getNextLineInfo_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWhitespace(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWhitespace___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWhitespace(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWhitespace___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ParserDescr"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__5 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__5_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(92, 191, 134, 190, 206, 60, 55, 123)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "TrailingParserDescr"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__7 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__7_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(73, 30, 7, 95, 84, 115, 124, 250)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ws"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 198, 251, 95, 67, 81, 118, 246)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "noWs"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__2_value),LEAN_SCALAR_PTR_LITERAL(92, 29, 204, 148, 167, 109, 242, 21)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__3 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "linebreak"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__4 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__4_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__4_value),LEAN_SCALAR_PTR_LITERAL(74, 147, 100, 44, 136, 108, 159, 66)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__5 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__5_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "colGt"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__6 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__6_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__6_value),LEAN_SCALAR_PTR_LITERAL(185, 236, 32, 153, 169, 213, 53, 244)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__7 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__7_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "colGe"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__8 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__8_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__8_value),LEAN_SCALAR_PTR_LITERAL(119, 36, 80, 74, 173, 106, 150, 68)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__9 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__9_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "colEq"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__10 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__10_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__10_value),LEAN_SCALAR_PTR_LITERAL(105, 155, 248, 3, 115, 223, 12, 139)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__11 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__11_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "lineEq"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__12 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__12_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__12_value),LEAN_SCALAR_PTR_LITERAL(11, 222, 52, 211, 142, 186, 26, 103)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__13 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__13_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ppSpace"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__14 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__14_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__14_value),LEAN_SCALAR_PTR_LITERAL(207, 47, 58, 43, 30, 240, 125, 246)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__15 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__15_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ppLine"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__16 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__16_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__16_value),LEAN_SCALAR_PTR_LITERAL(117, 61, 38, 245, 158, 59, 171, 58)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__17 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__17_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ppHardSpace"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__18 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__18_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__18_value),LEAN_SCALAR_PTR_LITERAL(207, 168, 190, 83, 177, 86, 113, 221)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__19 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__19_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "ppAllowUngrouped"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__20 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__20_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__20_value),LEAN_SCALAR_PTR_LITERAL(254, 56, 209, 55, 154, 125, 240, 2)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__21 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__21_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "ppHardLineUnlessUngrouped"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__22 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__22_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__22_value),LEAN_SCALAR_PTR_LITERAL(68, 165, 69, 201, 179, 176, 38, 97)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__23 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__23_value;
static const lean_array_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*12, .m_other = 0, .m_tag = 246}, .m_size = 12, .m_capacity = 12, .m_data = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__1_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__3_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__5_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__7_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__9_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__11_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__13_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__15_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__17_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__19_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__21_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__23_value)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__24 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__24_value;
LEAN_EXPORT const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases___closed__24_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "atomic"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 145, 113, 208, 127, 167, 216, 55)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__2_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__3 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "patternIgnore"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__4 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__4_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__4_value),LEAN_SCALAR_PTR_LITERAL(195, 83, 213, 191, 208, 4, 123, 240)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__5 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__5_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "withPosition"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__6 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__6_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__6_value),LEAN_SCALAR_PTR_LITERAL(246, 171, 180, 145, 132, 143, 108, 238)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__7 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__7_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "withoutPosition"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__8 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__8_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__8_value),LEAN_SCALAR_PTR_LITERAL(69, 6, 27, 142, 141, 165, 41, 16)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__9 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__9_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "withoutForbidden"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__10 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__10_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__10_value),LEAN_SCALAR_PTR_LITERAL(36, 202, 249, 244, 227, 198, 135, 34)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__11 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__11_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ppGroup"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__12 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__12_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__12_value),LEAN_SCALAR_PTR_LITERAL(149, 180, 65, 169, 196, 28, 141, 221)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__13 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__13_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ppRealGroup"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__14 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__14_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__14_value),LEAN_SCALAR_PTR_LITERAL(86, 184, 190, 137, 27, 87, 63, 174)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__15 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__15_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ppRealFill"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__16 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__16_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__16_value),LEAN_SCALAR_PTR_LITERAL(21, 219, 143, 167, 248, 5, 230, 49)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__17 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__17_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ppIndent"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__18 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__18_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__18_value),LEAN_SCALAR_PTR_LITERAL(240, 142, 232, 190, 100, 212, 29, 41)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__19 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__19_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ppDedent"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__20 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__20_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__20_value),LEAN_SCALAR_PTR_LITERAL(242, 37, 230, 124, 106, 100, 159, 37)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__21 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__21_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "ppDedentIfGrouped"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__22 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__22_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__22_value),LEAN_SCALAR_PTR_LITERAL(195, 164, 225, 181, 149, 187, 81, 113)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__23 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__23_value;
static const lean_array_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*12, .m_other = 0, .m_tag = 246}, .m_size = 12, .m_capacity = 12, .m_data = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__1_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__3_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__5_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__7_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__9_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__11_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__13_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__15_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__17_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__19_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__21_value),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__23_value)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__24 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__24_value;
LEAN_EXPORT const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases___closed__24_value;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "orelse"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(78, 76, 4, 51, 251, 212, 116, 5)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__2_value;
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getConditionalFormatter_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getConditionalFormatter_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getQuantifierFormatter_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getQuantifierFormatter_x3f___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_instInhabitedQuantifierChain_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_instInhabitedQuantifierChain_default___closed__0 = (const lean_object*)&l_Lean_Fmt_instInhabitedQuantifierChain_default___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_instInhabitedQuantifierChain_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Fmt_instInhabitedQuantifierChain_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Fmt_instInhabitedQuantifierChain_default___closed__1 = (const lean_object*)&l_Lean_Fmt_instInhabitedQuantifierChain_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Fmt_instInhabitedQuantifierChain_default = (const lean_object*)&l_Lean_Fmt_instInhabitedQuantifierChain_default___closed__1_value;
LEAN_EXPORT const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_instInhabitedQuantifierChain = (const lean_object*)&l_Lean_Fmt_instInhabitedQuantifierChain_default___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__6_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "_private.Lean.Fmt.FmtM.Basic.0.Lean.Fmt.quantifierChain"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__2_value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtRawAsInSource___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "invalid syntax position"};
static const lean_object* l_Lean_Fmt_fmtRawAsInSource___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtRawAsInSource___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtRawAsInSource___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "Input syntax to the formatter is malformed: invalid syntax position."};
static const lean_object* l_Lean_Fmt_fmtRawAsInSource___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtRawAsInSource___closed__1_value;
static const lean_array_object l_Lean_Fmt_fmtRawAsInSource___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtRawAsInSource___closed__2 = (const lean_object*)&l_Lean_Fmt_fmtRawAsInSource___closed__2_value;
static lean_once_cell_t l_Lean_Fmt_fmtRawAsInSource___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtRawAsInSource___closed__3;
static const lean_string_object l_Lean_Fmt_fmtRawAsInSource___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Fmt_fmtRawAsInSource___closed__4 = (const lean_object*)&l_Lean_Fmt_fmtRawAsInSource___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawAsInSource(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawAsInSource___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__0_value;
static const lean_array_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "choice"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 66, 148, 42, 181, 100, 85, 166)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_fmtRaw_spec__4(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRaw(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRaw___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getFormatterForKind_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getFormatterForKind_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0;
static lean_once_cell_t l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1;
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixOperator(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixOperator___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_fmtPrefixOperator___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtPrefixOperator___closed__0;
static lean_once_cell_t l_Lean_Fmt_fmtPrefixOperator___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_fmtPrefixOperator___closed__1;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixOperator(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixOperator___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixOperator(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixOperator___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3_value_aux_1),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3_value_aux_2),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__4_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5_value_aux_1),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5_value_aux_2),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConditional(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConditional___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderGroups(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderGroups___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithBinderPred(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithBinderPred___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifierHead(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifierHead___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifier(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifier___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAtomic(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_resolveChoiceNodes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fmt"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "fmtChoiceNode"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(196, 97, 186, 28, 58, 175, 99, 37)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "antiquot"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "antiquot_scope"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "antiquot_splice"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__2_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "antiquot_suffix_splice"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__3 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__3_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "token_antiquot"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__4 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__4_value;
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___boxed(lean_object*);
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fmtAtomic"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 89, 152, 45, 219, 206, 174, 0)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "fmtInfixOperator"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__0_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 84, 102, 146, 118, 206, 223, 209)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "fmtPostfixOperator"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__2_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__2_value),LEAN_SCALAR_PTR_LITERAL(208, 119, 87, 59, 92, 236, 3, 41)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3_value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "fmtPrefixOperator"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__6 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__6_value;
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(76, 82, 26, 235, 141, 57, 128, 249)}};
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 164, 120, 136, 13, 122, 50, 33)}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7_value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtInfixOperator___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__1_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__1_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__1_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_;
static const lean_closure_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__4_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtConditional___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__4_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__4_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_;
static const lean_closure_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__6_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtQuantifier___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__6_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__6_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "substring is invalid and cannot be converted to a slice"};
static const lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 101, .m_capacity = 101, .m_length = 100, .m_data = "Input syntax to the formatter is malformed: substring is invalid and cannot be converted to a slice."};
static const lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(lean_object*);
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__0_value;
static const lean_array_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "missing token range"};
static const lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0_value;
static const lean_string_object l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "Input syntax to the formatter is malformed: missing token range."};
static const lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___redArg();
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__0 = (const lean_object*)&l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__0_value),((lean_object*)&l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__0_value)}};
static const lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__1 = (const lean_object*)&l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(2, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(lean_object* v_s_1_){
_start:
{
lean_object* v_startPos_2_; lean_object* v_stopPos_3_; lean_object* v___x_4_; 
v_startPos_2_ = lean_ctor_get(v_s_1_, 1);
v_stopPos_3_ = lean_ctor_get(v_s_1_, 2);
lean_inc(v_stopPos_3_);
lean_inc(v_startPos_2_);
v___x_4_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4_, 0, v_startPos_2_);
lean_ctor_set(v___x_4_, 1, v_stopPos_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring___boxed(lean_object* v_s_5_){
_start:
{
lean_object* v_res_6_; 
v_res_6_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(v_s_5_);
lean_dec_ref(v_s_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0___redArg(lean_object* v_as_7_, lean_object* v_i_8_){
_start:
{
lean_object* v_zero_9_; uint8_t v_isZero_10_; 
v_zero_9_ = lean_unsigned_to_nat(0u);
v_isZero_10_ = lean_nat_dec_eq(v_i_8_, v_zero_9_);
if (v_isZero_10_ == 1)
{
lean_object* v___x_11_; 
lean_dec(v_i_8_);
v___x_11_ = lean_box(0);
return v___x_11_;
}
else
{
lean_object* v_one_12_; lean_object* v_n_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v_one_12_ = lean_unsigned_to_nat(1u);
v_n_13_ = lean_nat_sub(v_i_8_, v_one_12_);
lean_dec(v_i_8_);
v___x_14_ = lean_array_fget_borrowed(v_as_7_, v_n_13_);
lean_inc(v___x_14_);
v___x_15_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f(v___x_14_);
if (!lean_is_scalar(v___x_15_))
{
lean_dec(v_n_13_);
return v___x_15_;
}
else
{
v_i_8_ = v_n_13_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f(lean_object* v_stx_17_){
_start:
{
switch(lean_obj_tag(v_stx_17_))
{
case 0:
{
lean_object* v___x_18_; 
v___x_18_ = lean_box(0);
return v___x_18_;
}
case 1:
{
lean_object* v_args_19_; lean_object* v___x_20_; lean_object* v___x_21_; 
v_args_19_ = lean_ctor_get(v_stx_17_, 2);
lean_inc_ref(v_args_19_);
lean_dec_ref_known(v_stx_17_, 3);
v___x_20_ = lean_array_get_size(v_args_19_);
v___x_21_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0___redArg(v_args_19_, v___x_20_);
lean_dec_ref(v_args_19_);
return v___x_21_;
}
default: 
{
lean_object* v___x_22_; 
v___x_22_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_22_, 0, v_stx_17_);
return v___x_22_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0___redArg___boxed(lean_object* v_as_23_, lean_object* v_i_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0___redArg(v_as_23_, v_i_24_);
lean_dec_ref(v_as_23_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0(lean_object* v_as_26_, lean_object* v_i_27_, lean_object* v_a_28_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0___redArg(v_as_26_, v_i_27_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0___boxed(lean_object* v_as_30_, lean_object* v_i_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
v_res_33_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f_spec__0(v_as_30_, v_i_31_, v_a_32_);
lean_dec_ref(v_as_30_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f(lean_object* v_stx_37_){
_start:
{
switch(lean_obj_tag(v_stx_37_))
{
case 0:
{
lean_object* v___x_38_; 
v___x_38_ = lean_box(0);
return v___x_38_;
}
case 1:
{
lean_object* v_args_39_; lean_object* v___x_40_; lean_object* v___x_41_; size_t v_sz_42_; size_t v___x_43_; lean_object* v___x_44_; lean_object* v_fst_45_; 
v_args_39_ = lean_ctor_get(v_stx_37_, 2);
lean_inc_ref(v_args_39_);
lean_dec_ref_known(v_stx_37_, 3);
v___x_40_ = lean_box(0);
v___x_41_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0___closed__0));
v_sz_42_ = lean_array_size(v_args_39_);
v___x_43_ = ((size_t)0ULL);
v___x_44_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0(v_args_39_, v_sz_42_, v___x_43_, v___x_41_);
lean_dec_ref(v_args_39_);
v_fst_45_ = lean_ctor_get(v___x_44_, 0);
lean_inc(v_fst_45_);
lean_dec_ref(v___x_44_);
if (!lean_is_scalar(v_fst_45_))
{
lean_object* v_val_46_; 
v_val_46_ = lean_ctor_get(v_fst_45_, 0);
lean_inc(v_val_46_);
lean_dec_ref_known(v_fst_45_, 1);
return v_val_46_;
}
else
{
return v___x_40_;
}
}
default: 
{
lean_object* v___x_47_; 
v___x_47_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_47_, 0, v_stx_37_);
return v___x_47_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0(lean_object* v_as_48_, size_t v_sz_49_, size_t v_i_50_, lean_object* v_b_51_){
_start:
{
uint8_t v___x_52_; 
v___x_52_ = lean_usize_dec_lt(v_i_50_, v_sz_49_);
if (v___x_52_ == 0)
{
lean_inc_ref(v_b_51_);
return v_b_51_;
}
else
{
lean_object* v___x_53_; lean_object* v_a_54_; lean_object* v___x_55_; 
v___x_53_ = lean_box(0);
v_a_54_ = lean_array_uget_borrowed(v_as_48_, v_i_50_);
lean_inc(v_a_54_);
v___x_55_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f(v_a_54_);
if (!lean_is_scalar(v___x_55_))
{
lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_60_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_60_, 0, v___x_55_);
v___x_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_60_);
lean_ctor_set(v___x_61_, 1, v___x_53_);
return v___x_61_;
}
else
{
lean_object* v___x_56_; size_t v___x_57_; size_t v___x_58_; 
v___x_56_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0___closed__0));
v___x_57_ = ((size_t)1ULL);
v___x_58_ = lean_usize_add(v_i_50_, v___x_57_);
v_i_50_ = v___x_58_;
v_b_51_ = v___x_56_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0___boxed(lean_object* v_as_62_, lean_object* v_sz_63_, lean_object* v_i_64_, lean_object* v_b_65_){
_start:
{
size_t v_sz_boxed_66_; size_t v_i_boxed_67_; lean_object* v_res_68_; 
v_sz_boxed_66_ = lean_unbox_usize(v_sz_63_);
lean_dec(v_sz_63_);
v_i_boxed_67_ = lean_unbox_usize(v_i_64_);
lean_dec(v_i_64_);
v_res_68_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0(v_as_62_, v_sz_boxed_66_, v_i_boxed_67_, v_b_65_);
lean_dec_ref(v_b_65_);
lean_dec_ref(v_as_62_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces_spec__0___redArg(lean_object* v_a_69_){
_start:
{
lean_object* v_fst_70_; lean_object* v_snd_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_112_; 
v_fst_70_ = lean_ctor_get(v_a_69_, 0);
v_snd_71_ = lean_ctor_get(v_a_69_, 1);
v_isSharedCheck_112_ = !lean_is_exclusive(v_a_69_);
if (v_isSharedCheck_112_ == 0)
{
v___x_73_ = v_a_69_;
v_isShared_74_ = v_isSharedCheck_112_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_snd_71_);
lean_inc(v_fst_70_);
lean_dec(v_a_69_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_112_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___x_75_; uint8_t v___x_76_; 
v___x_75_ = lean_unsigned_to_nat(0u);
v___x_76_ = lean_nat_dec_lt(v___x_75_, v_snd_71_);
if (v___x_76_ == 0)
{
lean_object* v___x_78_; 
if (v_isShared_74_ == 0)
{
v___x_78_ = v___x_73_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v_fst_70_);
lean_ctor_set(v_reuseFailAlloc_79_, 1, v_snd_71_);
v___x_78_ = v_reuseFailAlloc_79_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
return v___x_78_;
}
}
else
{
lean_object* v_str_80_; lean_object* v_startInclusive_81_; lean_object* v_endExclusive_82_; uint32_t v___y_84_; lean_object* v___x_108_; uint8_t v_decide_109_; 
v_str_80_ = lean_ctor_get(v_fst_70_, 0);
v_startInclusive_81_ = lean_ctor_get(v_fst_70_, 1);
v_endExclusive_82_ = lean_ctor_get(v_fst_70_, 2);
v___x_108_ = lean_nat_sub(v_endExclusive_82_, v_startInclusive_81_);
v_decide_109_ = lean_nat_dec_eq(v___x_75_, v___x_108_);
lean_dec(v___x_108_);
if (v_decide_109_ == 0)
{
uint32_t v___x_110_; 
v___x_110_ = lean_string_utf8_get_fast(v_str_80_, v_startInclusive_81_);
v___y_84_ = v___x_110_;
goto v___jp_83_;
}
else
{
uint32_t v___x_111_; 
v___x_111_ = 65;
v___y_84_ = v___x_111_;
goto v___jp_83_;
}
v___jp_83_:
{
uint32_t v___x_85_; uint8_t v___x_86_; 
v___x_85_ = 32;
v___x_86_ = lean_uint32_dec_eq(v___y_84_, v___x_85_);
if (v___x_86_ == 0)
{
lean_object* v___x_88_; 
if (v_isShared_74_ == 0)
{
v___x_88_ = v___x_73_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v_fst_70_);
lean_ctor_set(v_reuseFailAlloc_89_, 1, v_snd_71_);
v___x_88_ = v_reuseFailAlloc_89_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
return v___x_88_;
}
}
else
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_104_; 
lean_inc(v_endExclusive_82_);
lean_inc(v_startInclusive_81_);
lean_inc_ref(v_str_80_);
v___x_90_ = lean_unsigned_to_nat(1u);
v___x_91_ = l_String_Slice_Pos_nextn(v_fst_70_, v___x_75_, v___x_90_);
v_isSharedCheck_104_ = !lean_is_exclusive(v_fst_70_);
if (v_isSharedCheck_104_ == 0)
{
lean_object* v_unused_105_; lean_object* v_unused_106_; lean_object* v_unused_107_; 
v_unused_105_ = lean_ctor_get(v_fst_70_, 2);
lean_dec(v_unused_105_);
v_unused_106_ = lean_ctor_get(v_fst_70_, 1);
lean_dec(v_unused_106_);
v_unused_107_ = lean_ctor_get(v_fst_70_, 0);
lean_dec(v_unused_107_);
v___x_93_ = v_fst_70_;
v_isShared_94_ = v_isSharedCheck_104_;
goto v_resetjp_92_;
}
else
{
lean_dec(v_fst_70_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_104_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v___x_95_; lean_object* v___x_97_; 
v___x_95_ = lean_nat_add(v_startInclusive_81_, v___x_91_);
lean_dec(v___x_91_);
lean_dec(v_startInclusive_81_);
if (v_isShared_94_ == 0)
{
lean_ctor_set(v___x_93_, 1, v___x_95_);
v___x_97_ = v___x_93_;
goto v_reusejp_96_;
}
else
{
lean_object* v_reuseFailAlloc_103_; 
v_reuseFailAlloc_103_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_103_, 0, v_str_80_);
lean_ctor_set(v_reuseFailAlloc_103_, 1, v___x_95_);
lean_ctor_set(v_reuseFailAlloc_103_, 2, v_endExclusive_82_);
v___x_97_ = v_reuseFailAlloc_103_;
goto v_reusejp_96_;
}
v_reusejp_96_:
{
lean_object* v___x_98_; lean_object* v___x_100_; 
v___x_98_ = lean_nat_sub(v_snd_71_, v___x_90_);
lean_dec(v_snd_71_);
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 1, v___x_98_);
lean_ctor_set(v___x_73_, 0, v___x_97_);
v___x_100_ = v___x_73_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v___x_97_);
lean_ctor_set(v_reuseFailAlloc_102_, 1, v___x_98_);
v___x_100_ = v_reuseFailAlloc_102_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
v_a_69_ = v___x_100_;
goto _start;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces(lean_object* v_line_113_, lean_object* v_numSpaces_114_){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v_fst_117_; 
v___x_115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_115_, 0, v_line_113_);
lean_ctor_set(v___x_115_, 1, v_numSpaces_114_);
v___x_116_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces_spec__0___redArg(v___x_115_);
v_fst_117_ = lean_ctor_get(v___x_116_, 0);
lean_inc(v_fst_117_);
lean_dec_ref(v___x_116_);
return v_fst_117_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces_spec__0(lean_object* v_inst_118_, lean_object* v_a_119_){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces_spec__0___redArg(v_a_119_);
return v___x_120_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_126_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__1));
v___x_127_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_126_);
return v___x_127_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_128_ = lean_unsigned_to_nat(0u);
v___x_129_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__2, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__2_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__2);
v___x_130_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__1));
v___x_131_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_131_, 0, v___x_130_);
lean_ctor_set(v___x_131_, 1, v___x_129_);
lean_ctor_set(v___x_131_, 2, v___x_128_);
lean_ctor_set(v___x_131_, 3, v___x_128_);
return v___x_131_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_132_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__3, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__3_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__3);
v___x_133_ = lean_unsigned_to_nat(0u);
v___x_134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_134_, 0, v___x_133_);
lean_ctor_set(v___x_134_, 1, v___x_132_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg(){
_start:
{
lean_object* v___x_136_; 
v___x_136_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__4, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__4_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__4);
return v___x_136_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___boxed(lean_object* v___dummy_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg();
return v_res_138_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0(void){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg();
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0(lean_object* v_s_140_){
_start:
{
lean_object* v___x_141_; 
v___x_141_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___boxed(lean_object* v_s_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0(v_s_142_);
lean_dec_ref(v_s_142_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(lean_object* v_numSpaces_144_, lean_object* v_s_145_, lean_object* v___x_146_, lean_object* v___x_147_, lean_object* v_a_148_, lean_object* v_b_149_){
_start:
{
lean_object* v_it_151_; lean_object* v_startInclusive_152_; lean_object* v_endExclusive_153_; 
if (!lean_is_scalar(v_a_148_))
{
lean_object* v_currPos_159_; lean_object* v_searcher_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_264_; 
v_currPos_159_ = lean_ctor_get(v_a_148_, 0);
v_searcher_160_ = lean_ctor_get(v_a_148_, 1);
v_isSharedCheck_264_ = !lean_is_exclusive(v_a_148_);
if (v_isSharedCheck_264_ == 0)
{
v___x_162_ = v_a_148_;
v_isShared_163_ = v_isSharedCheck_264_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_searcher_160_);
lean_inc(v_currPos_159_);
lean_dec(v_a_148_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_264_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v_it_165_; lean_object* v_it_171_; lean_object* v_startPos_172_; lean_object* v_endPos_173_; 
switch(lean_obj_tag(v_searcher_160_))
{
case 0:
{
lean_object* v_pos_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_198_; 
lean_del_object(v___x_162_);
v_pos_186_ = lean_ctor_get(v_searcher_160_, 0);
v_isSharedCheck_198_ = !lean_is_exclusive(v_searcher_160_);
if (v_isSharedCheck_198_ == 0)
{
v___x_188_ = v_searcher_160_;
v_isShared_189_ = v_isSharedCheck_198_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_pos_186_);
lean_dec(v_searcher_160_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_198_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v_startInclusive_190_; lean_object* v_endExclusive_191_; lean_object* v___x_192_; uint8_t v_decide_193_; 
v_startInclusive_190_ = lean_ctor_get(v___x_146_, 1);
v_endExclusive_191_ = lean_ctor_get(v___x_146_, 2);
v___x_192_ = lean_nat_sub(v_endExclusive_191_, v_startInclusive_190_);
v_decide_193_ = lean_nat_dec_eq(v_pos_186_, v___x_192_);
lean_dec(v___x_192_);
if (v_decide_193_ == 0)
{
lean_object* v___x_195_; 
lean_inc(v_pos_186_);
if (v_isShared_189_ == 0)
{
lean_ctor_set_tag(v___x_188_, 1);
v___x_195_ = v___x_188_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_196_; 
v_reuseFailAlloc_196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_196_, 0, v_pos_186_);
v___x_195_ = v_reuseFailAlloc_196_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
lean_inc(v_pos_186_);
v_it_171_ = v___x_195_;
v_startPos_172_ = v_pos_186_;
v_endPos_173_ = v_pos_186_;
goto v___jp_170_;
}
}
else
{
lean_object* v___x_197_; 
lean_del_object(v___x_188_);
v___x_197_ = lean_box(3);
lean_inc(v_pos_186_);
v_it_171_ = v___x_197_;
v_startPos_172_ = v_pos_186_;
v_endPos_173_ = v_pos_186_;
goto v___jp_170_;
}
}
}
case 1:
{
lean_object* v_pos_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_207_; 
v_pos_199_ = lean_ctor_get(v_searcher_160_, 0);
v_isSharedCheck_207_ = !lean_is_exclusive(v_searcher_160_);
if (v_isSharedCheck_207_ == 0)
{
v___x_201_ = v_searcher_160_;
v_isShared_202_ = v_isSharedCheck_207_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_pos_199_);
lean_dec(v_searcher_160_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_207_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_203_ = lean_string_utf8_next_fast(v_s_145_, v_pos_199_);
lean_dec(v_pos_199_);
if (v_isShared_202_ == 0)
{
lean_ctor_set_tag(v___x_201_, 0);
lean_ctor_set(v___x_201_, 0, v___x_203_);
v___x_205_ = v___x_201_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
v_it_165_ = v___x_205_;
goto v___jp_164_;
}
}
}
case 2:
{
lean_object* v_needle_208_; lean_object* v_table_209_; lean_object* v_stackPos_210_; lean_object* v_needlePos_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_263_; 
v_needle_208_ = lean_ctor_get(v_searcher_160_, 0);
v_table_209_ = lean_ctor_get(v_searcher_160_, 1);
v_stackPos_210_ = lean_ctor_get(v_searcher_160_, 2);
v_needlePos_211_ = lean_ctor_get(v_searcher_160_, 3);
v_isSharedCheck_263_ = !lean_is_exclusive(v_searcher_160_);
if (v_isSharedCheck_263_ == 0)
{
v___x_213_ = v_searcher_160_;
v_isShared_214_ = v_isSharedCheck_263_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_needlePos_211_);
lean_inc(v_stackPos_210_);
lean_inc(v_table_209_);
lean_inc(v_needle_208_);
lean_dec(v_searcher_160_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_263_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v_str_215_; lean_object* v_startInclusive_216_; lean_object* v_endExclusive_217_; lean_object* v_basePos_218_; lean_object* v___x_219_; lean_object* v___x_220_; uint8_t v___x_221_; 
v_str_215_ = lean_ctor_get(v_needle_208_, 0);
v_startInclusive_216_ = lean_ctor_get(v_needle_208_, 1);
v_endExclusive_217_ = lean_ctor_get(v_needle_208_, 2);
v_basePos_218_ = lean_nat_sub(v_stackPos_210_, v_needlePos_211_);
v___x_219_ = lean_nat_sub(v_endExclusive_217_, v_startInclusive_216_);
v___x_220_ = lean_nat_add(v_basePos_218_, v___x_219_);
v___x_221_ = lean_nat_dec_le(v___x_220_, v___x_147_);
lean_dec(v___x_220_);
if (v___x_221_ == 0)
{
uint8_t v___x_222_; 
lean_dec(v___x_219_);
lean_del_object(v___x_213_);
lean_dec(v_needlePos_211_);
lean_dec(v_stackPos_210_);
lean_dec_ref(v_table_209_);
lean_dec_ref(v_needle_208_);
v___x_222_ = lean_nat_dec_lt(v_basePos_218_, v___x_147_);
lean_dec(v_basePos_218_);
if (v___x_222_ == 0)
{
lean_del_object(v___x_162_);
goto v___jp_184_;
}
else
{
lean_object* v___x_223_; 
v___x_223_ = lean_box(3);
v_it_165_ = v___x_223_;
goto v___jp_164_;
}
}
else
{
uint8_t v_stackByte_224_; lean_object* v___x_225_; uint8_t v_patByte_226_; uint8_t v___x_227_; 
lean_dec(v_basePos_218_);
lean_inc(v_stackPos_210_);
v_stackByte_224_ = lean_string_get_byte_fast(v_s_145_, v_stackPos_210_);
v___x_225_ = lean_nat_add(v_startInclusive_216_, v_needlePos_211_);
v_patByte_226_ = lean_string_get_byte_fast(v_str_215_, v___x_225_);
v___x_227_ = lean_uint8_dec_eq(v_stackByte_224_, v_patByte_226_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; uint8_t v_decide_229_; 
lean_dec(v___x_219_);
v___x_228_ = lean_unsigned_to_nat(0u);
v_decide_229_ = lean_nat_dec_eq(v_needlePos_211_, v___x_228_);
if (v_decide_229_ == 0)
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v_newNeedlePos_232_; uint8_t v___x_233_; 
v___x_230_ = lean_unsigned_to_nat(1u);
v___x_231_ = lean_nat_sub(v_needlePos_211_, v___x_230_);
lean_dec(v_needlePos_211_);
v_newNeedlePos_232_ = lean_array_fget_borrowed(v_table_209_, v___x_231_);
lean_dec(v___x_231_);
v___x_233_ = lean_nat_dec_eq(v_newNeedlePos_232_, v___x_228_);
if (v___x_233_ == 0)
{
lean_object* v___x_235_; 
lean_inc(v_newNeedlePos_232_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 3, v_newNeedlePos_232_);
v___x_235_ = v___x_213_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_needle_208_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v_table_209_);
lean_ctor_set(v_reuseFailAlloc_236_, 2, v_stackPos_210_);
lean_ctor_set(v_reuseFailAlloc_236_, 3, v_newNeedlePos_232_);
v___x_235_ = v_reuseFailAlloc_236_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
v_it_165_ = v___x_235_;
goto v___jp_164_;
}
}
else
{
lean_object* v_nextStackPos_237_; lean_object* v___x_239_; 
v_nextStackPos_237_ = l_String_Slice_posGE___redArg(v___x_146_, v_stackPos_210_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 3, v___x_228_);
lean_ctor_set(v___x_213_, 2, v_nextStackPos_237_);
v___x_239_ = v___x_213_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v_needle_208_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v_table_209_);
lean_ctor_set(v_reuseFailAlloc_240_, 2, v_nextStackPos_237_);
lean_ctor_set(v_reuseFailAlloc_240_, 3, v___x_228_);
v___x_239_ = v_reuseFailAlloc_240_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
v_it_165_ = v___x_239_;
goto v___jp_164_;
}
}
}
else
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v_nextStackPos_243_; lean_object* v___x_245_; 
lean_dec(v_needlePos_211_);
v___x_241_ = lean_unsigned_to_nat(1u);
v___x_242_ = lean_nat_add(v_stackPos_210_, v___x_241_);
lean_dec(v_stackPos_210_);
v_nextStackPos_243_ = l_String_Slice_posGE___redArg(v___x_146_, v___x_242_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 3, v___x_228_);
lean_ctor_set(v___x_213_, 2, v_nextStackPos_243_);
v___x_245_ = v___x_213_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v_needle_208_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v_table_209_);
lean_ctor_set(v_reuseFailAlloc_246_, 2, v_nextStackPos_243_);
lean_ctor_set(v_reuseFailAlloc_246_, 3, v___x_228_);
v___x_245_ = v_reuseFailAlloc_246_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
v_it_165_ = v___x_245_;
goto v___jp_164_;
}
}
}
else
{
lean_object* v___x_247_; lean_object* v_nextStackPos_248_; lean_object* v_nextNeedlePos_249_; uint8_t v_decide_250_; 
lean_del_object(v___x_162_);
v___x_247_ = lean_unsigned_to_nat(1u);
v_nextStackPos_248_ = lean_nat_add(v_stackPos_210_, v___x_247_);
lean_dec(v_stackPos_210_);
v_nextNeedlePos_249_ = lean_nat_add(v_needlePos_211_, v___x_247_);
lean_dec(v_needlePos_211_);
v_decide_250_ = lean_nat_dec_eq(v_nextNeedlePos_249_, v___x_219_);
lean_dec(v___x_219_);
if (v_decide_250_ == 0)
{
lean_object* v___x_252_; 
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 3, v_nextNeedlePos_249_);
lean_ctor_set(v___x_213_, 2, v_nextStackPos_248_);
v___x_252_ = v___x_213_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_needle_208_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_table_209_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_nextStackPos_248_);
lean_ctor_set(v_reuseFailAlloc_255_, 3, v_nextNeedlePos_249_);
v___x_252_ = v_reuseFailAlloc_255_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
lean_object* v___x_253_; 
v___x_253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_253_, 0, v_currPos_159_);
lean_ctor_set(v___x_253_, 1, v___x_252_);
v_a_148_ = v___x_253_;
goto _start;
}
}
else
{
lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_261_; 
v___x_256_ = lean_nat_sub(v_nextStackPos_248_, v_nextNeedlePos_249_);
lean_dec(v_nextNeedlePos_249_);
v___x_257_ = l_String_Slice_pos_x21(v___x_146_, v___x_256_);
lean_dec(v___x_256_);
v___x_258_ = l_String_Slice_pos_x21(v___x_146_, v_nextStackPos_248_);
v___x_259_ = lean_unsigned_to_nat(0u);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 3, v___x_259_);
lean_ctor_set(v___x_213_, 2, v_nextStackPos_248_);
v___x_261_ = v___x_213_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v_needle_208_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v_table_209_);
lean_ctor_set(v_reuseFailAlloc_262_, 2, v_nextStackPos_248_);
lean_ctor_set(v_reuseFailAlloc_262_, 3, v___x_259_);
v___x_261_ = v_reuseFailAlloc_262_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
v_it_171_ = v___x_261_;
v_startPos_172_ = v___x_257_;
v_endPos_173_ = v___x_258_;
goto v___jp_170_;
}
}
}
}
}
}
case 3:
{
lean_del_object(v___x_162_);
goto v___jp_184_;
}
default: LEAN_UNREACHABLE();
}
v___jp_164_:
{
lean_object* v___x_167_; 
if (v_isShared_163_ == 0)
{
lean_ctor_set(v___x_162_, 1, v_it_165_);
v___x_167_ = v___x_162_;
goto v_reusejp_166_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_currPos_159_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_it_165_);
v___x_167_ = v_reuseFailAlloc_169_;
goto v_reusejp_166_;
}
v_reusejp_166_:
{
v_a_148_ = v___x_167_;
goto _start;
}
}
v___jp_170_:
{
lean_object* v_slice_174_; lean_object* v_startInclusive_175_; lean_object* v_endExclusive_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_183_; 
v_slice_174_ = l_String_Slice_subslice_x21(v___x_146_, v_currPos_159_, v_startPos_172_);
v_startInclusive_175_ = lean_ctor_get(v_slice_174_, 0);
v_endExclusive_176_ = lean_ctor_get(v_slice_174_, 1);
v_isSharedCheck_183_ = !lean_is_exclusive(v_slice_174_);
if (v_isSharedCheck_183_ == 0)
{
v___x_178_ = v_slice_174_;
v_isShared_179_ = v_isSharedCheck_183_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_endExclusive_176_);
lean_inc(v_startInclusive_175_);
lean_dec(v_slice_174_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_183_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v_nextIt_181_; 
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 1, v_it_171_);
lean_ctor_set(v___x_178_, 0, v_endPos_173_);
v_nextIt_181_ = v___x_178_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_endPos_173_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v_it_171_);
v_nextIt_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
v_it_151_ = v_nextIt_181_;
v_startInclusive_152_ = v_startInclusive_175_;
v_endExclusive_153_ = v_endExclusive_176_;
goto v___jp_150_;
}
}
}
v___jp_184_:
{
lean_object* v___x_185_; 
v___x_185_ = lean_box(1);
lean_inc(v___x_147_);
v_it_151_ = v___x_185_;
v_startInclusive_152_ = v_currPos_159_;
v_endExclusive_153_ = v___x_147_;
goto v___jp_150_;
}
}
}
else
{
lean_dec(v___x_147_);
lean_dec_ref(v_s_145_);
lean_dec(v_numSpaces_144_);
return v_b_149_;
}
v___jp_150_:
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
lean_inc_ref(v_s_145_);
v___x_154_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_154_, 0, v_s_145_);
lean_ctor_set(v___x_154_, 1, v_startInclusive_152_);
lean_ctor_set(v___x_154_, 2, v_endExclusive_153_);
lean_inc(v_numSpaces_144_);
v___x_155_ = l___private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces(v___x_154_, v_numSpaces_144_);
v___x_156_ = l_String_Slice_toString(v___x_155_);
lean_dec_ref(v___x_155_);
v___x_157_ = lean_array_push(v_b_149_, v___x_156_);
v_a_148_ = v_it_151_;
v_b_149_ = v___x_157_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg___boxed(lean_object* v_numSpaces_265_, lean_object* v_s_266_, lean_object* v___x_267_, lean_object* v___x_268_, lean_object* v_a_269_, lean_object* v_b_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(v_numSpaces_265_, v_s_266_, v___x_267_, v___x_268_, v_a_269_, v_b_270_);
lean_dec_ref(v___x_267_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__String_deindent(lean_object* v_s_274_, lean_object* v_numSpaces_275_){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_276_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = lean_string_utf8_byte_size(v_s_274_);
lean_inc_ref(v_s_274_);
v___x_279_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_279_, 0, v_s_274_);
lean_ctor_set(v___x_279_, 1, v___x_277_);
lean_ctor_set(v___x_279_, 2, v___x_278_);
v___x_280_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_281_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__String_deindent___closed__0));
v___x_282_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(v_numSpaces_275_, v_s_274_, v___x_279_, v___x_278_, v___x_280_, v___x_281_);
lean_dec_ref_known(v___x_279_, 3);
v___x_283_ = lean_array_to_list(v___x_282_);
v___x_284_ = l_String_intercalate(v___x_276_, v___x_283_);
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1(lean_object* v_numSpaces_285_, lean_object* v_s_286_, lean_object* v___x_287_, lean_object* v___x_288_, lean_object* v_inst_289_, lean_object* v_R_290_, lean_object* v_a_291_, lean_object* v_b_292_){
_start:
{
lean_object* v___x_293_; 
v___x_293_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(v_numSpaces_285_, v_s_286_, v___x_287_, v___x_288_, v_a_291_, v_b_292_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___boxed(lean_object* v_numSpaces_294_, lean_object* v_s_295_, lean_object* v___x_296_, lean_object* v___x_297_, lean_object* v_inst_298_, lean_object* v_R_299_, lean_object* v_a_300_, lean_object* v_b_301_){
_start:
{
lean_object* v_res_302_; 
v_res_302_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1(v_numSpaces_294_, v_s_295_, v___x_296_, v___x_297_, v_inst_298_, v_R_299_, v_a_300_, v_b_301_);
lean_dec_ref(v___x_296_);
return v_res_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_Result_ofFinalState___redArg(lean_object* v_value_303_, lean_object* v_s_304_){
_start:
{
lean_object* v___x_305_; 
v___x_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_305_, 0, v_s_304_);
lean_ctor_set(v___x_305_, 1, v_value_303_);
return v___x_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_Result_ofFinalState(lean_object* v_00_u03b1_306_, lean_object* v_value_307_, lean_object* v_s_308_){
_start:
{
lean_object* v___x_309_; 
v___x_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_309_, 0, v_s_308_);
lean_ctor_set(v___x_309_, 1, v_value_307_);
return v___x_309_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_310_ = lean_box(0);
v___x_311_ = lean_unsigned_to_nat(16u);
v___x_312_ = lean_mk_array(v___x_311_, v___x_310_);
return v___x_312_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_313_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__0, &l_Lean_FmtM_run___redArg___closed__0_once, _init_l_Lean_FmtM_run___redArg___closed__0);
v___x_314_ = lean_unsigned_to_nat(0u);
v___x_315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_314_);
lean_ctor_set(v___x_315_, 1, v___x_313_);
return v___x_315_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_316_ = l_Lean_ShareCommon_objectFactory;
v___x_317_ = l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(v___x_316_);
return v___x_317_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__3(void){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_318_ = l_Lean_Fmt_firstSyntaxTagId;
v___x_319_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__2, &l_Lean_FmtM_run___redArg___closed__2_once, _init_l_Lean_FmtM_run___redArg___closed__2);
v___x_320_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__1, &l_Lean_FmtM_run___redArg___closed__1_once, _init_l_Lean_FmtM_run___redArg___closed__1);
v___x_321_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_321_, 0, v___x_320_);
lean_ctor_set(v___x_321_, 1, v___x_319_);
lean_ctor_set(v___x_321_, 2, v___x_318_);
lean_ctor_set(v___x_321_, 3, v___x_320_);
lean_ctor_set(v___x_321_, 4, v___x_320_);
lean_ctor_set(v___x_321_, 5, v___x_320_);
return v___x_321_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_FmtM_run___redArg(lean_object* v_ctx_322_, lean_object* v_act_323_){
_start:
{
lean_object* v___x_324_; lean_object* v_r_325_; 
v___x_324_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__3, &l_Lean_FmtM_run___redArg___closed__3_once, _init_l_Lean_FmtM_run___redArg___closed__3);
v_r_325_ = lean_apply_2(v_act_323_, v_ctx_322_, v___x_324_);
if (lean_ptr_tag(v_r_325_) == 0)
{
lean_object* v_a_326_; lean_object* v_a_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_335_; 
v_a_326_ = lean_ctor_get(v_r_325_, 0);
v_a_327_ = lean_ctor_get(v_r_325_, 1);
v_isSharedCheck_335_ = !lean_is_exclusive(v_r_325_);
if (v_isSharedCheck_335_ == 0)
{
v___x_329_ = v_r_325_;
v_isShared_330_ = v_isSharedCheck_335_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_a_327_);
lean_inc(v_a_326_);
lean_dec(v_r_325_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_335_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_332_; 
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 1, v_a_326_);
lean_ctor_set(v___x_329_, 0, v_a_327_);
v___x_332_ = v___x_329_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_a_327_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_a_326_);
v___x_332_ = v_reuseFailAlloc_334_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
uint8_t v_tag_333_; 
v_tag_333_ = 1;
struct lean_results_1 _res = {v___x_332_, v_tag_333_};
return _res;
}
}
}
else
{
lean_object* v_a_336_; uint8_t v_tag_337_; 
v_a_336_ = lean_ctor_get(v_r_325_, 0);
lean_inc(v_a_336_);
lean_dec_ref_known(v_r_325_, 2);
v_tag_337_ = 0;
struct lean_results_1 _res = {v_a_336_, v_tag_337_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_run___redArg___boxed(lean_object* v_ctx_338_, lean_object* v_act_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Lean_FmtM_run___redArg(v_ctx_338_, v_act_339_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_FmtM_run(lean_object* v_00_u03b1_341_, lean_object* v_ctx_342_, lean_object* v_act_343_){
_start:
{
return l_Lean_FmtM_run___redArg(v_ctx_342_, v_act_343_);
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_run___boxed(lean_object* v_00_u03b1_346_, lean_object* v_ctx_347_, lean_object* v_act_348_){
_start:
{
lean_object* v_res_349_; 
{
struct lean_results_1 _res = l_Lean_FmtM_run(v_00_u03b1_346_, v_ctx_347_, v_act_348_);
v_res_349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_349_, 0, _res.v0);
}
return v_res_349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0(lean_object* v_00_u03b1_350_, lean_object* v_v_351_, lean_object* v_x_352_, lean_object* v___y_353_){
_start:
{
lean_object* v_toBacktrackableState_354_; lean_object* v_shareCommonState_355_; lean_object* v_freshTagId_356_; lean_object* v_missingFormatters_357_; lean_object* v_partialFormatters_358_; lean_object* v_missingChoiceResolutions_359_; lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_377_; 
v_toBacktrackableState_354_ = lean_ctor_get(v___y_353_, 0);
v_shareCommonState_355_ = lean_ctor_get(v___y_353_, 1);
v_freshTagId_356_ = lean_ctor_get(v___y_353_, 2);
v_missingFormatters_357_ = lean_ctor_get(v___y_353_, 3);
v_partialFormatters_358_ = lean_ctor_get(v___y_353_, 4);
v_missingChoiceResolutions_359_ = lean_ctor_get(v___y_353_, 5);
v_isSharedCheck_377_ = !lean_is_exclusive(v___y_353_);
if (v_isSharedCheck_377_ == 0)
{
v___x_361_ = v___y_353_;
v_isShared_362_ = v_isSharedCheck_377_;
goto v_resetjp_360_;
}
else
{
lean_inc(v_missingChoiceResolutions_359_);
lean_inc(v_partialFormatters_358_);
lean_inc(v_missingFormatters_357_);
lean_inc(v_freshTagId_356_);
lean_inc(v_shareCommonState_355_);
lean_inc(v_toBacktrackableState_354_);
lean_dec(v___y_353_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_377_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v_fst_365_; lean_object* v_snd_366_; lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_376_; 
v___x_363_ = l_Lean_ShareCommon_objectFactory;
v___x_364_ = lean_state_sharecommon(v___x_363_, v_shareCommonState_355_, v_v_351_);
v_fst_365_ = lean_ctor_get(v___x_364_, 0);
v_snd_366_ = lean_ctor_get(v___x_364_, 1);
v_isSharedCheck_376_ = !lean_is_exclusive(v___x_364_);
if (v_isSharedCheck_376_ == 0)
{
v___x_368_ = v___x_364_;
v_isShared_369_ = v_isSharedCheck_376_;
goto v_resetjp_367_;
}
else
{
lean_inc(v_snd_366_);
lean_inc(v_fst_365_);
lean_dec(v___x_364_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_376_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v___x_371_; 
if (v_isShared_362_ == 0)
{
lean_ctor_set(v___x_361_, 1, v_snd_366_);
v___x_371_ = v___x_361_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v_toBacktrackableState_354_);
lean_ctor_set(v_reuseFailAlloc_375_, 1, v_snd_366_);
lean_ctor_set(v_reuseFailAlloc_375_, 2, v_freshTagId_356_);
lean_ctor_set(v_reuseFailAlloc_375_, 3, v_missingFormatters_357_);
lean_ctor_set(v_reuseFailAlloc_375_, 4, v_partialFormatters_358_);
lean_ctor_set(v_reuseFailAlloc_375_, 5, v_missingChoiceResolutions_359_);
v___x_371_ = v_reuseFailAlloc_375_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
lean_object* v___x_373_; 
if (v_isShared_369_ == 0)
{
lean_ctor_set(v___x_368_, 1, v___x_371_);
v___x_373_ = v___x_368_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v_fst_365_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v___x_371_);
v___x_373_ = v_reuseFailAlloc_374_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
return v___x_373_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0___boxed(lean_object* v_00_u03b1_378_, lean_object* v_v_379_, lean_object* v_x_380_, lean_object* v___y_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0(v_00_u03b1_378_, v_v_379_, v_x_380_, v___y_381_);
lean_dec_ref(v_x_380_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_FormattedWhitespace_merge(lean_object* v_t1_385_, lean_object* v_t2_386_){
_start:
{
lean_object* v_formattedLeadingRanges_387_; lean_object* v_formattedTrailingRanges_388_; lean_object* v_formattedLeadingRanges_389_; lean_object* v_formattedTrailingRanges_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_399_; 
v_formattedLeadingRanges_387_ = lean_ctor_get(v_t1_385_, 0);
lean_inc_ref(v_formattedLeadingRanges_387_);
v_formattedTrailingRanges_388_ = lean_ctor_get(v_t1_385_, 1);
lean_inc_ref(v_formattedTrailingRanges_388_);
lean_dec_ref(v_t1_385_);
v_formattedLeadingRanges_389_ = lean_ctor_get(v_t2_386_, 0);
v_formattedTrailingRanges_390_ = lean_ctor_get(v_t2_386_, 1);
v_isSharedCheck_399_ = !lean_is_exclusive(v_t2_386_);
if (v_isSharedCheck_399_ == 0)
{
v___x_392_ = v_t2_386_;
v_isShared_393_ = v_isSharedCheck_399_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_formattedTrailingRanges_390_);
lean_inc(v_formattedLeadingRanges_389_);
lean_dec(v_t2_386_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_399_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_397_; 
v___x_394_ = l_Array_append___redArg(v_formattedLeadingRanges_387_, v_formattedLeadingRanges_389_);
lean_dec_ref(v_formattedLeadingRanges_389_);
v___x_395_ = l_Array_append___redArg(v_formattedTrailingRanges_388_, v_formattedTrailingRanges_390_);
lean_dec_ref(v_formattedTrailingRanges_390_);
if (v_isShared_393_ == 0)
{
lean_ctor_set(v___x_392_, 1, v___x_395_);
lean_ctor_set(v___x_392_, 0, v___x_394_);
v___x_397_ = v___x_392_;
goto v_reusejp_396_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v___x_394_);
lean_ctor_set(v_reuseFailAlloc_398_, 1, v___x_395_);
v___x_397_ = v_reuseFailAlloc_398_;
goto v_reusejp_396_;
}
v_reusejp_396_:
{
return v___x_397_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object* v_stx_400_, lean_object* v_i_401_, lean_object* v_a_402_){
_start:
{
lean_object* v_arg_403_; uint8_t v___x_404_; 
v_arg_403_ = l_Lean_Syntax_getArg(v_stx_400_, v_i_401_);
v___x_404_ = l_Lean_Syntax_isMissing(v_arg_403_);
if (v___x_404_ == 0)
{
lean_object* v___x_405_; 
v___x_405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_405_, 0, v_arg_403_);
lean_ctor_set(v___x_405_, 1, v_a_402_);
return v___x_405_;
}
else
{
lean_object* v___x_406_; lean_object* v___x_407_; 
lean_dec(v_arg_403_);
v___x_406_ = l_Lean_Fmt_Error_partialFormatter;
v___x_407_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v_a_402_);
return v___x_407_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___redArg___boxed(lean_object* v_stx_408_, lean_object* v_i_409_, lean_object* v_a_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_408_, v_i_409_, v_a_410_);
lean_dec(v_i_409_);
lean_dec(v_stx_408_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21(lean_object* v_stx_412_, lean_object* v_i_413_, lean_object* v_a_414_, lean_object* v_a_415_){
_start:
{
lean_object* v___x_416_; 
v___x_416_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_412_, v_i_413_, v_a_415_);
return v___x_416_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___boxed(lean_object* v_stx_417_, lean_object* v_i_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lean_Fmt_getStxArg_x21(v_stx_417_, v_i_418_, v_a_419_, v_a_420_);
lean_dec_ref(v_a_419_);
lean_dec(v_i_418_);
lean_dec(v_stx_417_);
return v_res_421_;
}
}
static lean_object* _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0(void){
_start:
{
lean_object* v___x_422_; lean_object* v___f_423_; 
v___x_422_ = l_Lean_Fmt_instInhabitedError_default;
v___f_423_ = lean_alloc_closure((void*)(l_EStateM_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_423_, 0, v___x_422_);
return v___f_423_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(lean_object* v_msg_424_, lean_object* v___y_425_, lean_object* v___y_426_){
_start:
{
lean_object* v___f_427_; lean_object* v___f_428_; lean_object* v___x_435__overap_429_; lean_object* v___x_430_; 
v___f_427_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0);
v___f_428_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_428_, 0, v___f_427_);
v___x_435__overap_429_ = lean_panic_fn_borrowed(v___f_428_, v_msg_424_);
lean_dec_ref(v___f_428_);
lean_inc_ref(v___y_425_);
v___x_430_ = lean_apply_2(v___x_435__overap_429_, v___y_425_, v___y_426_);
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___boxed(lean_object* v_msg_431_, lean_object* v___y_432_, lean_object* v___y_433_){
_start:
{
lean_object* v_res_434_; 
v_res_434_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(v_msg_431_, v___y_432_, v___y_433_);
lean_dec_ref(v___y_432_);
return v_res_434_;
}
}
static lean_object* _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0(void){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_435_ = l_Lean_Fmt_instInhabitedSyntaxLineInfo_default;
v___x_436_ = lean_unsigned_to_nat(0u);
v___x_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_437_, 0, v___x_436_);
lean_ctor_set(v___x_437_, 1, v___x_435_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(lean_object* v_msg_438_){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_439_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0);
v___x_440_ = lean_panic_fn_borrowed(v___x_439_, v_msg_438_);
return v___x_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__0(lean_object* v_x_441_){
_start:
{
lean_object* v_startPos_442_; 
v_startPos_442_ = lean_ctor_get(v_x_441_, 4);
lean_inc(v_startPos_442_);
return v_startPos_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__0___boxed(lean_object* v_x_443_){
_start:
{
lean_object* v_res_444_; 
v_res_444_ = l_Lean_Fmt_getLineInfo_x21___lam__0(v_x_443_);
lean_dec_ref(v_x_443_);
return v_res_444_;
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfo_x21___closed__3(void){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_448_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__2));
v___x_449_ = lean_unsigned_to_nat(2u);
v___x_450_ = lean_unsigned_to_nat(87u);
v___x_451_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__1));
v___x_452_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_453_ = l_mkPanicMessageWithDecl(v___x_452_, v___x_451_, v___x_450_, v___x_449_, v___x_448_);
return v___x_453_;
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfo_x21___closed__9(void){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; 
v___x_459_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__8));
v___x_460_ = lean_unsigned_to_nat(14u);
v___x_461_ = lean_unsigned_to_nat(22u);
v___x_462_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__7));
v___x_463_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__6));
v___x_464_ = l_mkPanicMessageWithDecl(v___x_463_, v___x_462_, v___x_461_, v___x_460_, v___x_459_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21(lean_object* v_pos_465_, lean_object* v_a_466_, lean_object* v_a_467_){
_start:
{
lean_object* v___y_472_; lean_object* v_lineInfos_486_; lean_object* v___f_487_; lean_object* v___f_488_; lean_object* v___x_489_; 
v_lineInfos_486_ = lean_ctor_get(v_a_466_, 4);
v___f_487_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_488_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
lean_inc(v_pos_465_);
v___x_489_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_486_, v_pos_465_, v___f_487_, v___f_488_);
if (!lean_is_scalar(v___x_489_))
{
lean_object* v_val_492_; 
v_val_492_ = lean_ctor_get(v___x_489_, 0);
lean_inc(v_val_492_);
lean_dec_ref_known(v___x_489_, 1);
v___y_472_ = v_val_492_;
goto v___jp_471_;
}
else
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_491_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_490_);
v___y_472_ = v___x_491_;
goto v___jp_471_;
}
v___jp_468_:
{
lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_469_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__3, &l_Lean_Fmt_getLineInfo_x21___closed__3_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__3);
v___x_470_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(v___x_469_, v_a_466_, v_a_467_);
return v___x_470_;
}
v___jp_471_:
{
lean_object* v_snd_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_484_; 
v_snd_473_ = lean_ctor_get(v___y_472_, 1);
v_isSharedCheck_484_ = !lean_is_exclusive(v___y_472_);
if (v_isSharedCheck_484_ == 0)
{
lean_object* v_unused_485_; 
v_unused_485_ = lean_ctor_get(v___y_472_, 0);
lean_dec(v_unused_485_);
v___x_475_ = v___y_472_;
v_isShared_476_ = v_isSharedCheck_484_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_snd_473_);
lean_dec(v___y_472_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_484_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v_startPos_477_; lean_object* v_endPos_478_; uint8_t v___x_479_; 
v_startPos_477_ = lean_ctor_get(v_snd_473_, 4);
v_endPos_478_ = lean_ctor_get(v_snd_473_, 5);
v___x_479_ = lean_nat_dec_le(v_startPos_477_, v_pos_465_);
if (v___x_479_ == 0)
{
lean_del_object(v___x_475_);
lean_dec(v_snd_473_);
lean_dec(v_pos_465_);
goto v___jp_468_;
}
else
{
uint8_t v___x_480_; 
v___x_480_ = lean_nat_dec_le(v_pos_465_, v_endPos_478_);
lean_dec(v_pos_465_);
if (v___x_480_ == 0)
{
lean_del_object(v___x_475_);
lean_dec(v_snd_473_);
goto v___jp_468_;
}
else
{
lean_object* v___x_482_; 
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 1, v_a_467_);
lean_ctor_set(v___x_475_, 0, v_snd_473_);
v___x_482_ = v___x_475_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v_snd_473_);
lean_ctor_set(v_reuseFailAlloc_483_, 1, v_a_467_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
return v___x_482_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___boxed(lean_object* v_pos_493_, lean_object* v_a_494_, lean_object* v_a_495_){
_start:
{
lean_object* v_res_496_; 
v_res_496_ = l_Lean_Fmt_getLineInfo_x21(v_pos_493_, v_a_494_, v_a_495_);
lean_dec_ref(v_a_494_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfos_spec__1(lean_object* v_msg_497_, lean_object* v___y_498_, lean_object* v___y_499_){
_start:
{
lean_object* v___f_500_; lean_object* v___f_501_; lean_object* v___x_994__overap_502_; lean_object* v___x_503_; 
v___f_500_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0);
v___f_501_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_501_, 0, v___f_500_);
v___x_994__overap_502_ = lean_panic_fn_borrowed(v___f_501_, v_msg_497_);
lean_dec_ref(v___f_501_);
lean_inc_ref(v___y_498_);
v___x_503_ = lean_apply_2(v___x_994__overap_502_, v___y_498_, v___y_499_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfos_spec__1___boxed(lean_object* v_msg_504_, lean_object* v___y_505_, lean_object* v___y_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_panic___at___00Lean_Fmt_getLineInfos_spec__1(v_msg_504_, v___y_505_, v___y_506_);
lean_dec_ref(v___y_505_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(lean_object* v_a_508_, lean_object* v_b_509_){
_start:
{
lean_object* v_array_510_; lean_object* v_start_511_; lean_object* v_stop_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_525_; 
v_array_510_ = lean_ctor_get(v_a_508_, 0);
v_start_511_ = lean_ctor_get(v_a_508_, 1);
v_stop_512_ = lean_ctor_get(v_a_508_, 2);
v_isSharedCheck_525_ = !lean_is_exclusive(v_a_508_);
if (v_isSharedCheck_525_ == 0)
{
v___x_514_ = v_a_508_;
v_isShared_515_ = v_isSharedCheck_525_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_stop_512_);
lean_inc(v_start_511_);
lean_inc(v_array_510_);
lean_dec(v_a_508_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_525_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
uint8_t v___x_516_; 
v___x_516_ = lean_nat_dec_lt(v_start_511_, v_stop_512_);
if (v___x_516_ == 0)
{
lean_del_object(v___x_514_);
lean_dec(v_stop_512_);
lean_dec(v_start_511_);
lean_dec_ref(v_array_510_);
return v_b_509_;
}
else
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_520_; 
v___x_517_ = lean_unsigned_to_nat(1u);
v___x_518_ = lean_nat_add(v_start_511_, v___x_517_);
lean_inc_ref(v_array_510_);
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 1, v___x_518_);
v___x_520_ = v___x_514_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v_array_510_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v___x_518_);
lean_ctor_set(v_reuseFailAlloc_524_, 2, v_stop_512_);
v___x_520_ = v_reuseFailAlloc_524_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
lean_object* v___x_521_; lean_object* v___x_522_; 
v___x_521_ = lean_array_fget(v_array_510_, v_start_511_);
lean_dec(v_start_511_);
lean_dec_ref(v_array_510_);
v___x_522_ = lean_array_push(v_b_509_, v___x_521_);
v_a_508_ = v___x_520_;
v_b_509_ = v___x_522_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfos___closed__3(void){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; 
v___x_530_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__2));
v___x_531_ = lean_unsigned_to_nat(2u);
v___x_532_ = lean_unsigned_to_nat(95u);
v___x_533_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__1));
v___x_534_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_535_ = l_mkPanicMessageWithDecl(v___x_534_, v___x_533_, v___x_532_, v___x_531_, v___x_530_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfos(lean_object* v_pos_536_, lean_object* v_tailPos_537_, lean_object* v_a_538_, lean_object* v_a_539_){
_start:
{
lean_object* v_lineInfos_540_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___f_563_; lean_object* v___f_564_; lean_object* v___y_566_; lean_object* v___x_572_; 
v_lineInfos_540_ = lean_ctor_get(v_a_538_, 4);
v___f_563_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_564_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_572_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_540_, v_pos_536_, v___f_563_, v___f_564_);
if (!lean_is_scalar(v___x_572_))
{
lean_object* v_val_575_; 
v_val_575_ = lean_ctor_get(v___x_572_, 0);
lean_inc(v_val_575_);
lean_dec_ref_known(v___x_572_, 1);
v___y_566_ = v_val_575_;
goto v___jp_565_;
}
else
{
lean_object* v___x_573_; lean_object* v___x_574_; 
v___x_573_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_574_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_573_);
v___y_566_ = v___x_574_;
goto v___jp_565_;
}
v___jp_541_:
{
lean_object* v_fst_544_; lean_object* v___x_546_; uint8_t v_isShared_547_; uint8_t v_isSharedCheck_561_; 
v_fst_544_ = lean_ctor_get(v___y_543_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___y_543_);
if (v_isSharedCheck_561_ == 0)
{
lean_object* v_unused_562_; 
v_unused_562_ = lean_ctor_get(v___y_543_, 1);
lean_dec(v_unused_562_);
v___x_546_ = v___y_543_;
v_isShared_547_ = v_isSharedCheck_561_;
goto v_resetjp_545_;
}
else
{
lean_inc(v_fst_544_);
lean_dec(v___y_543_);
v___x_546_ = lean_box(0);
v_isShared_547_ = v_isSharedCheck_561_;
goto v_resetjp_545_;
}
v_resetjp_545_:
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; uint8_t v___x_555_; 
v___x_548_ = lean_unsigned_to_nat(1u);
v___x_549_ = lean_nat_add(v_fst_544_, v___x_548_);
lean_dec(v_fst_544_);
lean_inc_ref(v_lineInfos_540_);
v___x_550_ = l_Array_toSubarray___redArg(v_lineInfos_540_, v___y_542_, v___x_549_);
v___x_551_ = lean_unsigned_to_nat(0u);
v___x_552_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__0));
v___x_553_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v___x_550_, v___x_552_);
v___x_554_ = lean_array_get_size(v___x_553_);
v___x_555_ = lean_nat_dec_eq(v___x_554_, v___x_551_);
if (v___x_555_ == 0)
{
lean_object* v___x_557_; 
if (v_isShared_547_ == 0)
{
lean_ctor_set(v___x_546_, 1, v_a_539_);
lean_ctor_set(v___x_546_, 0, v___x_553_);
v___x_557_ = v___x_546_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v___x_553_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v_a_539_);
v___x_557_ = v_reuseFailAlloc_558_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
return v___x_557_;
}
}
else
{
lean_object* v___x_559_; lean_object* v___x_560_; 
lean_dec_ref(v___x_553_);
lean_del_object(v___x_546_);
v___x_559_ = lean_obj_once(&l_Lean_Fmt_getLineInfos___closed__3, &l_Lean_Fmt_getLineInfos___closed__3_once, _init_l_Lean_Fmt_getLineInfos___closed__3);
v___x_560_ = l_panic___at___00Lean_Fmt_getLineInfos_spec__1(v___x_559_, v_a_538_, v_a_539_);
return v___x_560_;
}
}
}
v___jp_565_:
{
lean_object* v_fst_567_; lean_object* v___x_568_; 
v_fst_567_ = lean_ctor_get(v___y_566_, 0);
lean_inc(v_fst_567_);
lean_dec_ref(v___y_566_);
v___x_568_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_540_, v_tailPos_537_, v___f_563_, v___f_564_);
if (!lean_is_scalar(v___x_568_))
{
lean_object* v_val_571_; 
v_val_571_ = lean_ctor_get(v___x_568_, 0);
lean_inc(v_val_571_);
lean_dec_ref_known(v___x_568_, 1);
v___y_542_ = v_fst_567_;
v___y_543_ = v_val_571_;
goto v___jp_541_;
}
else
{
lean_object* v___x_569_; lean_object* v___x_570_; 
v___x_569_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_570_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_569_);
v___y_542_ = v_fst_567_;
v___y_543_ = v___x_570_;
goto v___jp_541_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfos___boxed(lean_object* v_pos_576_, lean_object* v_tailPos_577_, lean_object* v_a_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = l_Lean_Fmt_getLineInfos(v_pos_576_, v_tailPos_577_, v_a_578_, v_a_579_);
lean_dec_ref(v_a_578_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0(lean_object* v_inst_581_, lean_object* v_R_582_, lean_object* v_a_583_, lean_object* v_b_584_){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v_a_583_, v_b_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getNextLineInfo_x3f(lean_object* v_pos_586_, lean_object* v_a_587_, lean_object* v_a_588_){
_start:
{
lean_object* v_lineInfos_589_; lean_object* v___y_591_; lean_object* v___f_611_; lean_object* v___f_612_; lean_object* v___x_613_; 
v_lineInfos_589_ = lean_ctor_get(v_a_587_, 4);
v___f_611_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_612_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_613_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_589_, v_pos_586_, v___f_611_, v___f_612_);
if (!lean_is_scalar(v___x_613_))
{
lean_object* v_val_616_; 
v_val_616_ = lean_ctor_get(v___x_613_, 0);
lean_inc(v_val_616_);
lean_dec_ref_known(v___x_613_, 1);
v___y_591_ = v_val_616_;
goto v___jp_590_;
}
else
{
lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_614_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_615_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_614_);
v___y_591_ = v___x_615_;
goto v___jp_590_;
}
v___jp_590_:
{
lean_object* v_fst_592_; lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_609_; 
v_fst_592_ = lean_ctor_get(v___y_591_, 0);
v_isSharedCheck_609_ = !lean_is_exclusive(v___y_591_);
if (v_isSharedCheck_609_ == 0)
{
lean_object* v_unused_610_; 
v_unused_610_ = lean_ctor_get(v___y_591_, 1);
lean_dec(v_unused_610_);
v___x_594_ = v___y_591_;
v_isShared_595_ = v_isSharedCheck_609_;
goto v_resetjp_593_;
}
else
{
lean_inc(v_fst_592_);
lean_dec(v___y_591_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_609_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; uint8_t v___x_599_; 
v___x_596_ = lean_unsigned_to_nat(1u);
v___x_597_ = lean_nat_add(v_fst_592_, v___x_596_);
lean_dec(v_fst_592_);
v___x_598_ = lean_array_get_size(v_lineInfos_589_);
v___x_599_ = lean_nat_dec_lt(v___x_597_, v___x_598_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; lean_object* v___x_602_; 
lean_dec(v___x_597_);
v___x_600_ = lean_box(0);
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 1, v_a_588_);
lean_ctor_set(v___x_594_, 0, v___x_600_);
v___x_602_ = v___x_594_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_a_588_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
return v___x_602_;
}
}
else
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_607_; 
v___x_604_ = lean_array_fget_borrowed(v_lineInfos_589_, v___x_597_);
lean_dec(v___x_597_);
lean_inc(v___x_604_);
v___x_605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_605_, 0, v___x_604_);
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 1, v_a_588_);
lean_ctor_set(v___x_594_, 0, v___x_605_);
v___x_607_ = v___x_594_;
goto v_reusejp_606_;
}
else
{
lean_object* v_reuseFailAlloc_608_; 
v_reuseFailAlloc_608_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_608_, 0, v___x_605_);
lean_ctor_set(v_reuseFailAlloc_608_, 1, v_a_588_);
v___x_607_ = v_reuseFailAlloc_608_;
goto v_reusejp_606_;
}
v_reusejp_606_:
{
return v___x_607_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getNextLineInfo_x3f___boxed(lean_object* v_pos_617_, lean_object* v_a_618_, lean_object* v_a_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_Lean_Fmt_getNextLineInfo_x3f(v_pos_617_, v_a_618_, v_a_619_);
lean_dec_ref(v_a_618_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(size_t v_sz_621_, size_t v_i_622_, lean_object* v_bs_623_, lean_object* v___y_624_){
_start:
{
uint8_t v___x_625_; 
v___x_625_ = lean_usize_dec_lt(v_i_622_, v_sz_621_);
if (v___x_625_ == 0)
{
lean_object* v___x_626_; 
v___x_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_626_, 0, v_bs_623_);
lean_ctor_set(v___x_626_, 1, v___y_624_);
return v___x_626_;
}
else
{
lean_object* v_v_627_; lean_object* v_fst_628_; lean_object* v_snd_629_; lean_object* v___x_630_; lean_object* v_bs_x27_631_; lean_object* v_a_633_; lean_object* v_a_634_; 
v_v_627_ = lean_array_uget_borrowed(v_bs_623_, v_i_622_);
v_fst_628_ = lean_ctor_get(v_v_627_, 0);
lean_inc(v_fst_628_);
v_snd_629_ = lean_ctor_get(v_v_627_, 1);
lean_inc(v_snd_629_);
v___x_630_ = lean_unsigned_to_nat(0u);
v_bs_x27_631_ = lean_array_uset(v_bs_623_, v_i_622_, v___x_630_);
if (!lean_is_scalar(v_snd_629_))
{
lean_object* v_val_639_; lean_object* v_doc_640_; lean_object* v_metaData_641_; lean_object* v___x_642_; 
v_val_639_ = lean_ctor_get(v_snd_629_, 0);
lean_inc(v_val_639_);
lean_dec_ref_known(v_snd_629_, 1);
v_doc_640_ = lean_ctor_get(v_fst_628_, 0);
lean_inc(v_doc_640_);
v_metaData_641_ = lean_ctor_get(v_fst_628_, 1);
lean_inc(v_metaData_641_);
lean_dec(v_fst_628_);
v___x_642_ = l_Lean_Fmt_TaggedDoc_taggedWhitespace___redArg(v_doc_640_, v_val_639_, v___y_624_);
if (lean_ptr_tag(v___x_642_) == 0)
{
lean_object* v_a_643_; lean_object* v_a_644_; lean_object* v_doc_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_652_; 
v_a_643_ = lean_ctor_get(v___x_642_, 0);
lean_inc(v_a_643_);
v_a_644_ = lean_ctor_get(v___x_642_, 1);
lean_inc(v_a_644_);
lean_dec_ref_known(v___x_642_, 2);
v_doc_645_ = lean_ctor_get(v_a_643_, 0);
v_isSharedCheck_652_ = !lean_is_exclusive(v_a_643_);
if (v_isSharedCheck_652_ == 0)
{
lean_object* v_unused_653_; 
v_unused_653_ = lean_ctor_get(v_a_643_, 1);
lean_dec(v_unused_653_);
v___x_647_ = v_a_643_;
v_isShared_648_ = v_isSharedCheck_652_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_doc_645_);
lean_dec(v_a_643_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_652_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_650_; 
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 1, v_metaData_641_);
v___x_650_ = v___x_647_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v_doc_645_);
lean_ctor_set(v_reuseFailAlloc_651_, 1, v_metaData_641_);
v___x_650_ = v_reuseFailAlloc_651_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
v_a_633_ = v___x_650_;
v_a_634_ = v_a_644_;
goto v___jp_632_;
}
}
}
else
{
lean_object* v_a_654_; lean_object* v_a_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_662_; 
lean_dec(v_metaData_641_);
lean_dec_ref(v_bs_x27_631_);
v_a_654_ = lean_ctor_get(v___x_642_, 0);
v_a_655_ = lean_ctor_get(v___x_642_, 1);
v_isSharedCheck_662_ = !lean_is_exclusive(v___x_642_);
if (v_isSharedCheck_662_ == 0)
{
v___x_657_ = v___x_642_;
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_a_655_);
lean_inc(v_a_654_);
lean_dec(v___x_642_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_660_; 
if (v_isShared_658_ == 0)
{
v___x_660_ = v___x_657_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v_a_654_);
lean_ctor_set(v_reuseFailAlloc_661_, 1, v_a_655_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
}
else
{
v_a_633_ = v_fst_628_;
v_a_634_ = v___y_624_;
goto v___jp_632_;
}
v___jp_632_:
{
size_t v___x_635_; size_t v___x_636_; lean_object* v___x_637_; 
v___x_635_ = ((size_t)1ULL);
v___x_636_ = lean_usize_add(v_i_622_, v___x_635_);
v___x_637_ = lean_array_uset(v_bs_x27_631_, v_i_622_, v_a_633_);
v_i_622_ = v___x_636_;
v_bs_623_ = v___x_637_;
v___y_624_ = v_a_634_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg___boxed(lean_object* v_sz_663_, lean_object* v_i_664_, lean_object* v_bs_665_, lean_object* v___y_666_){
_start:
{
size_t v_sz_boxed_667_; size_t v_i_boxed_668_; lean_object* v_res_669_; 
v_sz_boxed_667_ = lean_unbox_usize(v_sz_663_);
lean_dec(v_sz_663_);
v_i_boxed_668_ = lean_unbox_usize(v_i_664_);
lean_dec(v_i_664_);
v_res_669_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_boxed_667_, v_i_boxed_668_, v_bs_665_, v___y_666_);
return v_res_669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWhitespace(lean_object* v_stx_670_, lean_object* v_fmtLeading_671_, lean_object* v_a_672_, lean_object* v_a_673_){
_start:
{
lean_object* v___x_674_; 
v___x_674_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f(v_stx_670_);
if (lean_obj_tag(v___x_674_) == 1)
{
lean_object* v_val_675_; lean_object* v___x_676_; 
v_val_675_ = lean_ctor_get(v___x_674_, 0);
lean_inc(v_val_675_);
lean_dec_ref_known(v___x_674_, 1);
v___x_676_ = l_Lean_Syntax_getLeading_x3f(v_val_675_);
if (lean_obj_tag(v___x_676_) == 1)
{
lean_object* v_val_677_; lean_object* v___x_678_; 
v_val_677_ = lean_ctor_get(v___x_676_, 0);
lean_inc(v_val_677_);
lean_dec_ref_known(v___x_676_, 1);
lean_inc_ref(v_a_672_);
v___x_678_ = lean_apply_4(v_fmtLeading_671_, v_val_675_, v_val_677_, v_a_672_, v_a_673_);
if (lean_ptr_tag(v___x_678_) == 0)
{
lean_object* v_a_679_; lean_object* v_a_680_; size_t v_sz_681_; size_t v___x_682_; lean_object* v___x_683_; 
v_a_679_ = lean_ctor_get(v___x_678_, 0);
lean_inc(v_a_679_);
v_a_680_ = lean_ctor_get(v___x_678_, 1);
lean_inc(v_a_680_);
lean_dec_ref_known(v___x_678_, 2);
v_sz_681_ = lean_array_size(v_a_679_);
v___x_682_ = ((size_t)0ULL);
v___x_683_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_681_, v___x_682_, v_a_679_, v_a_680_);
if (lean_ptr_tag(v___x_683_) == 0)
{
lean_object* v_a_684_; lean_object* v_a_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_693_; 
v_a_684_ = lean_ctor_get(v___x_683_, 0);
v_a_685_ = lean_ctor_get(v___x_683_, 1);
v_isSharedCheck_693_ = !lean_is_exclusive(v___x_683_);
if (v_isSharedCheck_693_ == 0)
{
v___x_687_ = v___x_683_;
v_isShared_688_ = v_isSharedCheck_693_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_a_685_);
lean_inc(v_a_684_);
lean_dec(v___x_683_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_693_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_689_; lean_object* v___x_691_; 
v___x_689_ = l_Lean_Fmt_TaggedDoc_join(v_a_684_);
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 0, v___x_689_);
v___x_691_ = v___x_687_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_689_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_a_685_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
else
{
lean_object* v_a_694_; lean_object* v_a_695_; lean_object* v___x_697_; uint8_t v_isShared_698_; uint8_t v_isSharedCheck_702_; 
v_a_694_ = lean_ctor_get(v___x_683_, 0);
v_a_695_ = lean_ctor_get(v___x_683_, 1);
v_isSharedCheck_702_ = !lean_is_exclusive(v___x_683_);
if (v_isSharedCheck_702_ == 0)
{
v___x_697_ = v___x_683_;
v_isShared_698_ = v_isSharedCheck_702_;
goto v_resetjp_696_;
}
else
{
lean_inc(v_a_695_);
lean_inc(v_a_694_);
lean_dec(v___x_683_);
v___x_697_ = lean_box(0);
v_isShared_698_ = v_isSharedCheck_702_;
goto v_resetjp_696_;
}
v_resetjp_696_:
{
lean_object* v___x_700_; 
if (v_isShared_698_ == 0)
{
v___x_700_ = v___x_697_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_a_694_);
lean_ctor_set(v_reuseFailAlloc_701_, 1, v_a_695_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
return v___x_700_;
}
}
}
}
else
{
lean_object* v_a_703_; lean_object* v_a_704_; lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_711_; 
v_a_703_ = lean_ctor_get(v___x_678_, 0);
v_a_704_ = lean_ctor_get(v___x_678_, 1);
v_isSharedCheck_711_ = !lean_is_exclusive(v___x_678_);
if (v_isSharedCheck_711_ == 0)
{
v___x_706_ = v___x_678_;
v_isShared_707_ = v_isSharedCheck_711_;
goto v_resetjp_705_;
}
else
{
lean_inc(v_a_704_);
lean_inc(v_a_703_);
lean_dec(v___x_678_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_711_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v___x_709_; 
if (v_isShared_707_ == 0)
{
v___x_709_ = v___x_706_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v_a_703_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v_a_704_);
v___x_709_ = v_reuseFailAlloc_710_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
return v___x_709_;
}
}
}
}
else
{
lean_object* v___x_712_; lean_object* v___x_713_; 
lean_dec(v___x_676_);
lean_dec(v_val_675_);
lean_dec_ref(v_fmtLeading_671_);
v___x_712_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
lean_ctor_set(v___x_713_, 1, v_a_673_);
return v___x_713_;
}
}
else
{
lean_object* v___x_714_; lean_object* v___x_715_; 
lean_dec(v___x_674_);
lean_dec_ref(v_fmtLeading_671_);
v___x_714_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_714_);
lean_ctor_set(v___x_715_, 1, v_a_673_);
return v___x_715_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWhitespace___boxed(lean_object* v_stx_716_, lean_object* v_fmtLeading_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v_res_720_; 
v_res_720_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_716_, v_fmtLeading_717_, v_a_718_, v_a_719_);
lean_dec_ref(v_a_718_);
return v_res_720_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0(size_t v_sz_721_, size_t v_i_722_, lean_object* v_bs_723_, lean_object* v___y_724_, lean_object* v___y_725_){
_start:
{
lean_object* v___x_726_; 
v___x_726_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_721_, v_i_722_, v_bs_723_, v___y_725_);
return v___x_726_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___boxed(lean_object* v_sz_727_, lean_object* v_i_728_, lean_object* v_bs_729_, lean_object* v___y_730_, lean_object* v___y_731_){
_start:
{
size_t v_sz_boxed_732_; size_t v_i_boxed_733_; lean_object* v_res_734_; 
v_sz_boxed_732_ = lean_unbox_usize(v_sz_727_);
lean_dec(v_sz_727_);
v_i_boxed_733_ = lean_unbox_usize(v_i_728_);
lean_dec(v_i_728_);
v_res_734_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0(v_sz_boxed_732_, v_i_boxed_733_, v_bs_729_, v___y_730_, v___y_731_);
lean_dec_ref(v___y_730_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWhitespace(lean_object* v_stx_735_, lean_object* v_fmtTrailing_736_, lean_object* v_a_737_, lean_object* v_a_738_){
_start:
{
lean_object* v___x_739_; 
v___x_739_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f(v_stx_735_);
if (lean_obj_tag(v___x_739_) == 1)
{
lean_object* v_val_740_; lean_object* v___x_741_; 
v_val_740_ = lean_ctor_get(v___x_739_, 0);
lean_inc(v_val_740_);
lean_dec_ref_known(v___x_739_, 1);
v___x_741_ = l_Lean_Syntax_getTrailing_x3f(v_val_740_);
if (lean_obj_tag(v___x_741_) == 1)
{
lean_object* v_val_742_; lean_object* v___x_743_; 
v_val_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc(v_val_742_);
lean_dec_ref_known(v___x_741_, 1);
lean_inc_ref(v_a_737_);
v___x_743_ = lean_apply_4(v_fmtTrailing_736_, v_val_740_, v_val_742_, v_a_737_, v_a_738_);
if (lean_ptr_tag(v___x_743_) == 0)
{
lean_object* v_a_744_; lean_object* v_a_745_; size_t v_sz_746_; size_t v___x_747_; lean_object* v___x_748_; 
v_a_744_ = lean_ctor_get(v___x_743_, 0);
lean_inc(v_a_744_);
v_a_745_ = lean_ctor_get(v___x_743_, 1);
lean_inc(v_a_745_);
lean_dec_ref_known(v___x_743_, 2);
v_sz_746_ = lean_array_size(v_a_744_);
v___x_747_ = ((size_t)0ULL);
v___x_748_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_746_, v___x_747_, v_a_744_, v_a_745_);
if (lean_ptr_tag(v___x_748_) == 0)
{
lean_object* v_a_749_; lean_object* v_a_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_758_; 
v_a_749_ = lean_ctor_get(v___x_748_, 0);
v_a_750_ = lean_ctor_get(v___x_748_, 1);
v_isSharedCheck_758_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_758_ == 0)
{
v___x_752_ = v___x_748_;
v_isShared_753_ = v_isSharedCheck_758_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_a_750_);
lean_inc(v_a_749_);
lean_dec(v___x_748_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_758_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___x_754_; lean_object* v___x_756_; 
v___x_754_ = l_Lean_Fmt_TaggedDoc_join(v_a_749_);
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 0, v___x_754_);
v___x_756_ = v___x_752_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v___x_754_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_a_750_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
else
{
lean_object* v_a_759_; lean_object* v_a_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_767_; 
v_a_759_ = lean_ctor_get(v___x_748_, 0);
v_a_760_ = lean_ctor_get(v___x_748_, 1);
v_isSharedCheck_767_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_767_ == 0)
{
v___x_762_ = v___x_748_;
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_a_760_);
lean_inc(v_a_759_);
lean_dec(v___x_748_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_767_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_765_; 
if (v_isShared_763_ == 0)
{
v___x_765_ = v___x_762_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v_a_759_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_a_760_);
v___x_765_ = v_reuseFailAlloc_766_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
return v___x_765_;
}
}
}
}
else
{
lean_object* v_a_768_; lean_object* v_a_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_776_; 
v_a_768_ = lean_ctor_get(v___x_743_, 0);
v_a_769_ = lean_ctor_get(v___x_743_, 1);
v_isSharedCheck_776_ = !lean_is_exclusive(v___x_743_);
if (v_isSharedCheck_776_ == 0)
{
v___x_771_ = v___x_743_;
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_a_769_);
lean_inc(v_a_768_);
lean_dec(v___x_743_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_776_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_774_; 
if (v_isShared_772_ == 0)
{
v___x_774_ = v___x_771_;
goto v_reusejp_773_;
}
else
{
lean_object* v_reuseFailAlloc_775_; 
v_reuseFailAlloc_775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_775_, 0, v_a_768_);
lean_ctor_set(v_reuseFailAlloc_775_, 1, v_a_769_);
v___x_774_ = v_reuseFailAlloc_775_;
goto v_reusejp_773_;
}
v_reusejp_773_:
{
return v___x_774_;
}
}
}
}
else
{
lean_object* v___x_777_; lean_object* v___x_778_; 
lean_dec(v___x_741_);
lean_dec(v_val_740_);
lean_dec_ref(v_fmtTrailing_736_);
v___x_777_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
lean_ctor_set(v___x_778_, 1, v_a_738_);
return v___x_778_;
}
}
else
{
lean_object* v___x_779_; lean_object* v___x_780_; 
lean_dec(v___x_739_);
lean_dec_ref(v_fmtTrailing_736_);
v___x_779_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_780_, 0, v___x_779_);
lean_ctor_set(v___x_780_, 1, v_a_738_);
return v___x_780_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWhitespace___boxed(lean_object* v_stx_781_, lean_object* v_fmtTrailing_782_, lean_object* v_a_783_, lean_object* v_a_784_){
_start:
{
lean_object* v_res_785_; 
v_res_785_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_781_, v_fmtTrailing_782_, v_a_783_, v_a_784_);
lean_dec_ref(v_a_783_);
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1(lean_object* v_env_786_, lean_object* v_opts_787_, lean_object* v_kind_788_){
_start:
{
uint8_t v___x_789_; lean_object* v___y_790_; uint8_t v___y_791_; 
v___x_789_ = 1;
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_786_, v_opts_787_, v_kind_788_, v___x_789_);
v___y_790_ = _res.v0;
v___y_791_ = _res.v1;
}
if (v___y_791_ == 0)
{
lean_object* v___x_792_; 
lean_dec(v___y_790_);
v___x_792_ = lean_box(0);
return v___x_792_;
}
else
{
lean_object* v___x_793_; 
v___x_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_793_, 0, v___y_790_);
return v___x_793_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1___boxed(lean_object* v_env_794_, lean_object* v_opts_795_, lean_object* v_kind_796_){
_start:
{
lean_object* v_res_797_; 
v_res_797_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1(v_env_794_, v_opts_795_, v_kind_796_);
lean_dec(v_kind_796_);
lean_dec_ref(v_opts_795_);
lean_dec_ref(v_env_794_);
return v_res_797_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0(void){
_start:
{
lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_798_ = lean_box(0);
v___x_799_ = lean_unsigned_to_nat(16u);
v___x_800_ = lean_mk_array(v___x_799_, v___x_798_);
return v___x_800_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1(void){
_start:
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
v___x_801_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0);
v___x_802_ = lean_unsigned_to_nat(0u);
v___x_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_803_, 0, v___x_802_);
lean_ctor_set(v___x_803_, 1, v___x_801_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(lean_object* v_env_815_, lean_object* v_opts_816_, lean_object* v_kind_817_){
_start:
{
uint8_t v___x_818_; lean_object* v___y_820_; uint8_t v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_824_; lean_object* v___y_835_; uint8_t v___y_836_; lean_object* v___y_837_; lean_object* v___y_838_; uint8_t v___y_839_; lean_object* v___x_887_; 
v___x_818_ = 0;
v___x_887_ = l_Lean_Environment_find_x3f(v_env_815_, v_kind_817_, v___x_818_);
if (!lean_is_scalar(v___x_887_))
{
lean_object* v_val_889_; lean_object* v___x_890_; lean_object* v___x_891_; uint8_t v___x_892_; 
v_val_889_ = lean_ctor_get(v___x_887_, 0);
lean_inc(v_val_889_);
lean_dec_ref_known(v___x_887_, 1);
v___x_890_ = l_Lean_ConstantInfo_type(v_val_889_);
lean_dec(v_val_889_);
v___x_891_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_892_ = l_Lean_Expr_isConstOf(v___x_890_, v___x_891_);
if (v___x_892_ == 0)
{
lean_object* v___x_893_; uint8_t v___x_894_; 
v___x_893_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8));
v___x_894_ = l_Lean_Expr_isConstOf(v___x_890_, v___x_893_);
lean_dec_ref(v___x_890_);
if (v___x_894_ == 0)
{
lean_object* v___x_895_; 
v___x_895_ = lean_box(0);
return v___x_895_;
}
else
{
goto v___jp_852_;
}
}
else
{
lean_dec_ref(v___x_890_);
goto v___jp_852_;
}
}
else
{
lean_object* v___x_888_; 
v___x_888_ = lean_box(0);
return v___x_888_;
}
v___jp_819_:
{
lean_object* v___x_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
v___x_825_ = lean_unsigned_to_nat(1u);
v___x_826_ = lean_nat_add(v___y_820_, v___x_825_);
lean_dec(v___y_820_);
v___x_827_ = lean_nat_dec_eq(v___x_826_, v___y_824_);
lean_dec(v___x_826_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; 
lean_dec(v___y_824_);
lean_dec(v___y_823_);
lean_dec(v___y_822_);
v___x_828_ = lean_box(0);
return v___x_828_;
}
else
{
uint8_t v___x_829_; 
v___x_829_ = lean_nat_dec_eq(v___y_824_, v___y_823_);
lean_dec(v___y_823_);
lean_dec(v___y_824_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; 
lean_dec(v___y_822_);
v___x_830_ = lean_box(0);
return v___x_830_;
}
else
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_831_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_832_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_832_, 0, v___y_822_);
lean_ctor_set(v___x_832_, 1, v___x_831_);
lean_ctor_set_uint8(v___x_832_, sizeof(void*)*2, v___y_821_);
lean_ctor_set_uint8(v___x_832_, sizeof(void*)*2 + 1, v___x_818_);
v___x_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
return v___x_833_;
}
}
}
v___jp_834_:
{
lean_object* v___x_840_; lean_object* v___x_841_; 
lean_inc(v___y_837_);
lean_inc(v___y_838_);
lean_inc(v___y_835_);
v___x_840_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_840_, 0, v___y_835_);
lean_ctor_set(v___x_840_, 1, v___y_838_);
lean_ctor_set(v___x_840_, 2, v___y_837_);
v___x_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
if (v___y_839_ == 0)
{
uint8_t v___x_842_; 
v___x_842_ = lean_nat_dec_eq(v___y_835_, v___y_837_);
if (v___x_842_ == 0)
{
v___y_820_ = v___y_835_;
v___y_821_ = v___y_836_;
v___y_822_ = v___x_841_;
v___y_823_ = v___y_837_;
v___y_824_ = v___y_838_;
goto v___jp_819_;
}
else
{
lean_object* v___x_843_; lean_object* v___x_844_; uint8_t v___x_845_; 
v___x_843_ = lean_unsigned_to_nat(1u);
v___x_844_ = lean_nat_add(v___y_837_, v___x_843_);
v___x_845_ = lean_nat_dec_eq(v___y_838_, v___x_844_);
lean_dec(v___x_844_);
if (v___x_845_ == 0)
{
v___y_820_ = v___y_835_;
v___y_821_ = v___y_836_;
v___y_822_ = v___x_841_;
v___y_823_ = v___y_837_;
v___y_824_ = v___y_838_;
goto v___jp_819_;
}
else
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
lean_dec(v___y_838_);
lean_dec(v___y_837_);
lean_dec(v___y_835_);
v___x_846_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_847_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_847_, 0, v___x_841_);
lean_ctor_set(v___x_847_, 1, v___x_846_);
lean_ctor_set_uint8(v___x_847_, sizeof(void*)*2, v___x_818_);
lean_ctor_set_uint8(v___x_847_, sizeof(void*)*2 + 1, v___x_818_);
v___x_848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_848_, 0, v___x_847_);
return v___x_848_;
}
}
}
else
{
lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
lean_dec(v___y_838_);
lean_dec(v___y_837_);
lean_dec(v___y_835_);
v___x_849_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_850_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_850_, 0, v___x_841_);
lean_ctor_set(v___x_850_, 1, v___x_849_);
lean_ctor_set_uint8(v___x_850_, sizeof(void*)*2, v___x_818_);
lean_ctor_set_uint8(v___x_850_, sizeof(void*)*2 + 1, v___x_818_);
v___x_851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
return v___x_851_;
}
}
v___jp_852_:
{
uint8_t v___x_853_; lean_object* v___y_854_; uint8_t v___y_855_; 
v___x_853_ = 1;
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_815_, v_opts_816_, v_kind_817_, v___x_853_);
v___y_854_ = _res.v0;
v___y_855_ = _res.v1;
}
if (v___y_855_ == 0)
{
lean_object* v___x_856_; 
lean_dec(v___y_854_);
v___x_856_ = lean_box(0);
return v___x_856_;
}
else
{
if (lean_obj_tag(v___y_854_) == 4)
{
lean_object* v_p_857_; 
v_p_857_ = lean_ctor_get(v___y_854_, 3);
lean_inc_ref(v_p_857_);
if (lean_ptr_tag(v_p_857_) == 2)
{
lean_object* v_name_858_; 
v_name_858_ = lean_ctor_get(v_p_857_, 0);
lean_inc(v_name_858_);
if (lean_obj_tag(v_name_858_) == 1)
{
lean_object* v_pre_859_; 
v_pre_859_ = lean_ctor_get(v_name_858_, 0);
if (lean_obj_tag(v_pre_859_) == 0)
{
lean_object* v_prec_860_; lean_object* v_lhsPrec_861_; lean_object* v_p_u2081_862_; lean_object* v_p_u2082_863_; lean_object* v_str_864_; lean_object* v___x_865_; uint8_t v___x_866_; 
v_prec_860_ = lean_ctor_get(v___y_854_, 1);
lean_inc(v_prec_860_);
v_lhsPrec_861_ = lean_ctor_get(v___y_854_, 2);
lean_inc(v_lhsPrec_861_);
lean_dec_ref_known(v___y_854_, 4);
v_p_u2081_862_ = lean_ctor_get(v_p_857_, 1);
lean_inc_ref(v_p_u2081_862_);
v_p_u2082_863_ = lean_ctor_get(v_p_857_, 2);
lean_inc_ref(v_p_u2082_863_);
lean_dec_ref_known(v_p_857_, 3);
v_str_864_ = lean_ctor_get(v_name_858_, 1);
lean_inc_ref(v_str_864_);
lean_dec_ref_known(v_name_858_, 2);
v___x_865_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2));
v___x_866_ = lean_string_dec_eq(v_str_864_, v___x_865_);
lean_dec_ref(v_str_864_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; 
lean_dec_ref(v_p_u2082_863_);
lean_dec_ref(v_p_u2081_862_);
lean_dec(v_lhsPrec_861_);
lean_dec(v_prec_860_);
v___x_867_ = lean_box(0);
return v___x_867_;
}
else
{
if (lean_ptr_tag(v_p_u2081_862_) == 5)
{
lean_dec_ref_known(v_p_u2081_862_, 1);
if (lean_ptr_tag(v_p_u2082_863_) == 7)
{
lean_object* v_catName_868_; 
v_catName_868_ = lean_ctor_get(v_p_u2082_863_, 0);
lean_inc(v_catName_868_);
if (lean_obj_tag(v_catName_868_) == 1)
{
lean_object* v_pre_869_; 
v_pre_869_ = lean_ctor_get(v_catName_868_, 0);
if (lean_obj_tag(v_pre_869_) == 0)
{
lean_object* v_rbp_870_; lean_object* v_str_871_; lean_object* v___x_872_; uint8_t v___x_873_; 
v_rbp_870_ = lean_ctor_get(v_p_u2082_863_, 1);
lean_inc(v_rbp_870_);
lean_dec_ref_known(v_p_u2082_863_, 2);
v_str_871_ = lean_ctor_get(v_catName_868_, 1);
lean_inc_ref(v_str_871_);
lean_dec_ref_known(v_catName_868_, 2);
v___x_872_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3));
v___x_873_ = lean_string_dec_eq(v_str_871_, v___x_872_);
lean_dec_ref(v_str_871_);
if (v___x_873_ == 0)
{
lean_object* v___x_874_; 
lean_dec(v_rbp_870_);
lean_dec(v_lhsPrec_861_);
lean_dec(v_prec_860_);
v___x_874_ = lean_box(0);
return v___x_874_;
}
else
{
uint8_t v___x_875_; 
v___x_875_ = lean_nat_dec_eq(v_prec_860_, v_lhsPrec_861_);
if (v___x_875_ == 0)
{
v___y_835_ = v_prec_860_;
v___y_836_ = v___x_873_;
v___y_837_ = v_rbp_870_;
v___y_838_ = v_lhsPrec_861_;
v___y_839_ = v___x_818_;
goto v___jp_834_;
}
else
{
lean_object* v___x_876_; lean_object* v___x_877_; uint8_t v___x_878_; 
v___x_876_ = lean_unsigned_to_nat(1u);
v___x_877_ = lean_nat_add(v_lhsPrec_861_, v___x_876_);
v___x_878_ = lean_nat_dec_eq(v___x_877_, v_rbp_870_);
lean_dec(v___x_877_);
v___y_835_ = v_prec_860_;
v___y_836_ = v___x_873_;
v___y_837_ = v_rbp_870_;
v___y_838_ = v_lhsPrec_861_;
v___y_839_ = v___x_878_;
goto v___jp_834_;
}
}
}
else
{
lean_object* v___x_879_; 
lean_dec_ref_known(v_catName_868_, 2);
lean_dec_ref_known(v_p_u2082_863_, 2);
lean_dec(v_lhsPrec_861_);
lean_dec(v_prec_860_);
v___x_879_ = lean_box(0);
return v___x_879_;
}
}
else
{
lean_object* v___x_880_; 
lean_dec_ref_known(v_p_u2082_863_, 2);
lean_dec(v_catName_868_);
lean_dec(v_lhsPrec_861_);
lean_dec(v_prec_860_);
v___x_880_ = lean_box(0);
return v___x_880_;
}
}
else
{
lean_object* v___x_881_; 
lean_dec_ref(v_p_u2082_863_);
lean_dec(v_lhsPrec_861_);
lean_dec(v_prec_860_);
v___x_881_ = lean_box(0);
return v___x_881_;
}
}
else
{
lean_object* v___x_882_; 
lean_dec_ref(v_p_u2082_863_);
lean_dec_ref(v_p_u2081_862_);
lean_dec(v_lhsPrec_861_);
lean_dec(v_prec_860_);
v___x_882_ = lean_box(0);
return v___x_882_;
}
}
}
else
{
lean_object* v___x_883_; 
lean_dec_ref_known(v_name_858_, 2);
lean_dec_ref_known(v_p_857_, 3);
lean_dec_ref_known(v___y_854_, 4);
v___x_883_ = lean_box(0);
return v___x_883_;
}
}
else
{
lean_object* v___x_884_; 
lean_dec(v_name_858_);
lean_dec_ref_known(v_p_857_, 3);
lean_dec_ref_known(v___y_854_, 4);
v___x_884_ = lean_box(0);
return v___x_884_;
}
}
else
{
lean_object* v___x_885_; 
lean_dec_ref(v_p_857_);
lean_dec_ref_known(v___y_854_, 4);
v___x_885_ = lean_box(0);
return v___x_885_;
}
}
else
{
lean_object* v___x_886_; 
lean_dec(v___y_854_);
v___x_886_ = lean_box(0);
return v___x_886_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___boxed(lean_object* v_env_896_, lean_object* v_opts_897_, lean_object* v_kind_898_){
_start:
{
lean_object* v_res_899_; 
v_res_899_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_896_, v_opts_897_, v_kind_898_);
lean_dec(v_kind_898_);
lean_dec_ref(v_opts_897_);
lean_dec_ref(v_env_896_);
return v_res_899_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(lean_object* v_env_900_, lean_object* v_opts_901_, lean_object* v_kind_902_){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_903_ = l_Lean_Fmt_infixFmtAttribute;
v___x_904_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_903_, v_env_900_, v_kind_902_);
v___x_905_ = l_List_head_x3f___redArg(v___x_904_);
lean_dec(v___x_904_);
if (!lean_is_scalar(v___x_905_))
{
return v___x_905_;
}
else
{
lean_object* v___x_906_; 
v___x_906_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_900_, v_opts_901_, v_kind_902_);
return v___x_906_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f___boxed(lean_object* v_env_907_, lean_object* v_opts_908_, lean_object* v_kind_909_){
_start:
{
lean_object* v_res_910_; 
v_res_910_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_907_, v_opts_908_, v_kind_909_);
lean_dec(v_kind_909_);
lean_dec_ref(v_opts_908_);
lean_dec_ref(v_env_907_);
return v_res_910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1(lean_object* v_env_911_, lean_object* v_opts_912_, lean_object* v_kind_913_){
_start:
{
uint8_t v___x_914_; lean_object* v___y_915_; uint8_t v___y_916_; 
v___x_914_ = 1;
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_911_, v_opts_912_, v_kind_913_, v___x_914_);
v___y_915_ = _res.v0;
v___y_916_ = _res.v1;
}
if (v___y_916_ == 0)
{
lean_object* v___x_917_; 
lean_dec(v___y_915_);
v___x_917_ = lean_box(0);
return v___x_917_;
}
else
{
lean_object* v___x_918_; 
v___x_918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_918_, 0, v___y_915_);
return v___x_918_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1___boxed(lean_object* v_env_919_, lean_object* v_opts_920_, lean_object* v_kind_921_){
_start:
{
lean_object* v_res_922_; 
v_res_922_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1(v_env_919_, v_opts_920_, v_kind_921_);
lean_dec(v_kind_921_);
lean_dec_ref(v_opts_920_);
lean_dec_ref(v_env_919_);
return v_res_922_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(lean_object* v_env_923_, lean_object* v_opts_924_, lean_object* v_kind_925_){
_start:
{
uint8_t v___x_926_; lean_object* v___x_927_; 
v___x_926_ = 0;
v___x_927_ = l_Lean_Environment_find_x3f(v_env_923_, v_kind_925_, v___x_926_);
if (!lean_is_scalar(v___x_927_))
{
lean_object* v_val_928_; lean_object* v___x_929_; lean_object* v___x_930_; uint8_t v___x_931_; 
v_val_928_ = lean_ctor_get(v___x_927_, 0);
lean_inc(v_val_928_);
lean_dec_ref_known(v___x_927_, 1);
v___x_929_ = l_Lean_ConstantInfo_type(v_val_928_);
lean_dec(v_val_928_);
v___x_930_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_931_ = l_Lean_Expr_isConstOf(v___x_929_, v___x_930_);
lean_dec_ref(v___x_929_);
if (v___x_931_ == 0)
{
return v___x_931_;
}
else
{
lean_object* v___y_932_; uint8_t v___y_933_; 
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_923_, v_opts_924_, v_kind_925_, v___x_931_);
v___y_932_ = _res.v0;
v___y_933_ = _res.v1;
}
if (v___y_933_ == 0)
{
lean_dec(v___y_932_);
return v___x_926_;
}
else
{
if (lean_obj_tag(v___y_932_) == 3)
{
lean_object* v_p_934_; 
v_p_934_ = lean_ctor_get(v___y_932_, 2);
lean_inc_ref(v_p_934_);
if (lean_ptr_tag(v_p_934_) == 2)
{
lean_object* v_name_935_; 
v_name_935_ = lean_ctor_get(v_p_934_, 0);
lean_inc(v_name_935_);
if (lean_obj_tag(v_name_935_) == 1)
{
lean_object* v_pre_936_; 
v_pre_936_ = lean_ctor_get(v_name_935_, 0);
if (lean_obj_tag(v_pre_936_) == 0)
{
lean_object* v_prec_937_; lean_object* v_p_u2081_938_; lean_object* v_p_u2082_939_; lean_object* v_str_940_; lean_object* v___x_941_; uint8_t v___x_942_; 
v_prec_937_ = lean_ctor_get(v___y_932_, 1);
lean_inc(v_prec_937_);
lean_dec_ref_known(v___y_932_, 3);
v_p_u2081_938_ = lean_ctor_get(v_p_934_, 1);
lean_inc_ref(v_p_u2081_938_);
v_p_u2082_939_ = lean_ctor_get(v_p_934_, 2);
lean_inc_ref(v_p_u2082_939_);
lean_dec_ref_known(v_p_934_, 3);
v_str_940_ = lean_ctor_get(v_name_935_, 1);
lean_inc_ref(v_str_940_);
lean_dec_ref_known(v_name_935_, 2);
v___x_941_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2));
v___x_942_ = lean_string_dec_eq(v_str_940_, v___x_941_);
lean_dec_ref(v_str_940_);
if (v___x_942_ == 0)
{
lean_dec_ref(v_p_u2082_939_);
lean_dec_ref(v_p_u2081_938_);
lean_dec(v_prec_937_);
return v___x_942_;
}
else
{
if (lean_ptr_tag(v_p_u2081_938_) == 5)
{
lean_dec_ref_known(v_p_u2081_938_, 1);
if (lean_ptr_tag(v_p_u2082_939_) == 7)
{
lean_object* v_catName_943_; 
v_catName_943_ = lean_ctor_get(v_p_u2082_939_, 0);
lean_inc(v_catName_943_);
if (lean_obj_tag(v_catName_943_) == 1)
{
lean_object* v_pre_944_; 
v_pre_944_ = lean_ctor_get(v_catName_943_, 0);
if (lean_obj_tag(v_pre_944_) == 0)
{
lean_object* v_rbp_945_; lean_object* v_str_946_; lean_object* v___x_947_; uint8_t v___x_948_; 
v_rbp_945_ = lean_ctor_get(v_p_u2082_939_, 1);
lean_inc(v_rbp_945_);
lean_dec_ref_known(v_p_u2082_939_, 2);
v_str_946_ = lean_ctor_get(v_catName_943_, 1);
lean_inc_ref(v_str_946_);
lean_dec_ref_known(v_catName_943_, 2);
v___x_947_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3));
v___x_948_ = lean_string_dec_eq(v_str_946_, v___x_947_);
lean_dec_ref(v_str_946_);
if (v___x_948_ == 0)
{
lean_dec(v_rbp_945_);
lean_dec(v_prec_937_);
return v___x_948_;
}
else
{
uint8_t v___x_949_; 
v___x_949_ = lean_nat_dec_eq(v_prec_937_, v_rbp_945_);
lean_dec(v_rbp_945_);
lean_dec(v_prec_937_);
return v___x_949_;
}
}
else
{
lean_dec_ref_known(v_catName_943_, 2);
lean_dec_ref_known(v_p_u2082_939_, 2);
lean_dec(v_prec_937_);
return v___x_926_;
}
}
else
{
lean_dec_ref_known(v_p_u2082_939_, 2);
lean_dec(v_catName_943_);
lean_dec(v_prec_937_);
return v___x_926_;
}
}
else
{
lean_dec_ref(v_p_u2082_939_);
lean_dec(v_prec_937_);
return v___x_926_;
}
}
else
{
lean_dec_ref(v_p_u2082_939_);
lean_dec_ref(v_p_u2081_938_);
lean_dec(v_prec_937_);
return v___x_926_;
}
}
}
else
{
lean_dec_ref_known(v_name_935_, 2);
lean_dec_ref_known(v_p_934_, 3);
lean_dec_ref_known(v___y_932_, 3);
return v___x_926_;
}
}
else
{
lean_dec(v_name_935_);
lean_dec_ref_known(v_p_934_, 3);
lean_dec_ref_known(v___y_932_, 3);
return v___x_926_;
}
}
else
{
lean_dec_ref_known(v___y_932_, 3);
lean_dec_ref(v_p_934_);
return v___x_926_;
}
}
else
{
lean_dec(v___y_932_);
return v___x_926_;
}
}
}
}
else
{
return v___x_926_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter___boxed(lean_object* v_env_950_, lean_object* v_opts_951_, lean_object* v_kind_952_){
_start:
{
uint8_t v_res_953_; lean_object* v_r_954_; 
v_res_953_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(v_env_950_, v_opts_951_, v_kind_952_);
lean_dec(v_kind_952_);
lean_dec_ref(v_opts_951_);
lean_dec_ref(v_env_950_);
v_r_954_ = lean_box(v_res_953_);
return v_r_954_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1(lean_object* v_env_955_, lean_object* v_opts_956_, lean_object* v_kind_957_){
_start:
{
uint8_t v___x_958_; lean_object* v___y_959_; uint8_t v___y_960_; 
v___x_958_ = 1;
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_955_, v_opts_956_, v_kind_957_, v___x_958_);
v___y_959_ = _res.v0;
v___y_960_ = _res.v1;
}
if (v___y_960_ == 0)
{
lean_object* v___x_961_; 
lean_dec(v___y_959_);
v___x_961_ = lean_box(0);
return v___x_961_;
}
else
{
lean_object* v___x_962_; 
v___x_962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_962_, 0, v___y_959_);
return v___x_962_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1___boxed(lean_object* v_env_963_, lean_object* v_opts_964_, lean_object* v_kind_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1(v_env_963_, v_opts_964_, v_kind_965_);
lean_dec(v_kind_965_);
lean_dec_ref(v_opts_964_);
lean_dec_ref(v_env_963_);
return v_res_966_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(lean_object* v_env_967_, lean_object* v_opts_968_, lean_object* v_kind_969_){
_start:
{
uint8_t v___x_970_; lean_object* v___x_971_; 
v___x_970_ = 0;
v___x_971_ = l_Lean_Environment_find_x3f(v_env_967_, v_kind_969_, v___x_970_);
if (!lean_is_scalar(v___x_971_))
{
lean_object* v_val_972_; lean_object* v___x_973_; lean_object* v___x_974_; uint8_t v___x_975_; 
v_val_972_ = lean_ctor_get(v___x_971_, 0);
lean_inc(v_val_972_);
lean_dec_ref_known(v___x_971_, 1);
v___x_973_ = l_Lean_ConstantInfo_type(v_val_972_);
lean_dec(v_val_972_);
v___x_974_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8));
v___x_975_ = l_Lean_Expr_isConstOf(v___x_973_, v___x_974_);
lean_dec_ref(v___x_973_);
if (v___x_975_ == 0)
{
return v___x_975_;
}
else
{
lean_object* v___y_976_; uint8_t v___y_977_; 
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_967_, v_opts_968_, v_kind_969_, v___x_975_);
v___y_976_ = _res.v0;
v___y_977_ = _res.v1;
}
if (v___y_977_ == 0)
{
lean_dec(v___y_976_);
return v___x_970_;
}
else
{
if (lean_obj_tag(v___y_976_) == 4)
{
lean_object* v_p_978_; 
v_p_978_ = lean_ctor_get(v___y_976_, 3);
if (lean_ptr_tag(v_p_978_) == 5)
{
lean_object* v_prec_979_; lean_object* v_lhsPrec_980_; uint8_t v___x_981_; 
v_prec_979_ = lean_ctor_get(v___y_976_, 1);
lean_inc(v_prec_979_);
v_lhsPrec_980_ = lean_ctor_get(v___y_976_, 2);
lean_inc(v_lhsPrec_980_);
lean_dec_ref_known(v___y_976_, 4);
v___x_981_ = lean_nat_dec_eq(v_prec_979_, v_lhsPrec_980_);
lean_dec(v_lhsPrec_980_);
lean_dec(v_prec_979_);
return v___x_981_;
}
else
{
lean_dec_ref_known(v___y_976_, 4);
return v___x_970_;
}
}
else
{
lean_dec(v___y_976_);
return v___x_970_;
}
}
}
}
else
{
return v___x_970_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter___boxed(lean_object* v_env_982_, lean_object* v_opts_983_, lean_object* v_kind_984_){
_start:
{
uint8_t v_res_985_; lean_object* v_r_986_; 
v_res_985_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(v_env_982_, v_opts_983_, v_kind_984_);
lean_dec(v_kind_984_);
lean_dec_ref(v_opts_983_);
lean_dec_ref(v_env_982_);
v_r_986_ = lean_box(v_res_985_);
return v_r_986_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(lean_object* v_a_1113_, lean_object* v_as_1114_, size_t v_i_1115_, size_t v_stop_1116_){
_start:
{
uint8_t v___x_1117_; 
v___x_1117_ = lean_usize_dec_eq(v_i_1115_, v_stop_1116_);
if (v___x_1117_ == 0)
{
lean_object* v___x_1118_; uint8_t v___x_1119_; 
v___x_1118_ = lean_array_uget_borrowed(v_as_1114_, v_i_1115_);
v___x_1119_ = lean_name_eq(v_a_1113_, v___x_1118_);
if (v___x_1119_ == 0)
{
size_t v___x_1120_; size_t v___x_1121_; 
v___x_1120_ = ((size_t)1ULL);
v___x_1121_ = lean_usize_add(v_i_1115_, v___x_1120_);
v_i_1115_ = v___x_1121_;
goto _start;
}
else
{
return v___x_1119_;
}
}
else
{
uint8_t v___x_1123_; 
v___x_1123_ = 0;
return v___x_1123_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0___boxed(lean_object* v_a_1124_, lean_object* v_as_1125_, lean_object* v_i_1126_, lean_object* v_stop_1127_){
_start:
{
size_t v_i_boxed_1128_; size_t v_stop_boxed_1129_; uint8_t v_res_1130_; lean_object* v_r_1131_; 
v_i_boxed_1128_ = lean_unbox_usize(v_i_1126_);
lean_dec(v_i_1126_);
v_stop_boxed_1129_ = lean_unbox_usize(v_stop_1127_);
lean_dec(v_stop_1127_);
v_res_1130_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(v_a_1124_, v_as_1125_, v_i_boxed_1128_, v_stop_boxed_1129_);
lean_dec_ref(v_as_1125_);
lean_dec(v_a_1124_);
v_r_1131_ = lean_box(v_res_1130_);
return v_r_1131_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(lean_object* v_as_1132_, lean_object* v_a_1133_){
_start:
{
lean_object* v___x_1134_; lean_object* v___x_1135_; uint8_t v___x_1136_; 
v___x_1134_ = lean_unsigned_to_nat(0u);
v___x_1135_ = lean_array_get_size(v_as_1132_);
v___x_1136_ = lean_nat_dec_lt(v___x_1134_, v___x_1135_);
if (v___x_1136_ == 0)
{
return v___x_1136_;
}
else
{
size_t v___x_1137_; size_t v___x_1138_; uint8_t v___x_1139_; 
v___x_1137_ = ((size_t)0ULL);
v___x_1138_ = lean_usize_of_nat(v___x_1135_);
v___x_1139_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(v_a_1133_, v_as_1132_, v___x_1137_, v___x_1138_);
return v___x_1139_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0___boxed(lean_object* v_as_1140_, lean_object* v_a_1141_){
_start:
{
uint8_t v_res_1142_; lean_object* v_r_1143_; 
v_res_1142_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v_as_1140_, v_a_1141_);
lean_dec(v_a_1141_);
lean_dec_ref(v_as_1140_);
v_r_1143_ = lean_box(v_res_1142_);
return v_r_1143_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(lean_object* v_x_1149_){
_start:
{
switch(lean_ptr_tag(v_x_1149_))
{
case 5:
{
uint8_t v___x_1150_; 
v___x_1150_ = 1;
return v___x_1150_;
}
case 6:
{
uint8_t v___x_1151_; 
v___x_1151_ = 1;
return v___x_1151_;
}
case 12:
{
uint8_t v___x_1152_; 
v___x_1152_ = 1;
return v___x_1152_;
}
case 0:
{
lean_object* v_name_1153_; lean_object* v___x_1154_; uint8_t v___x_1155_; 
v_name_1153_ = lean_ctor_get(v_x_1149_, 0);
v___x_1154_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases));
v___x_1155_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v___x_1154_, v_name_1153_);
return v___x_1155_;
}
case 1:
{
lean_object* v_name_1156_; lean_object* v_p_1157_; lean_object* v___x_1158_; uint8_t v___x_1159_; 
v_name_1156_ = lean_ctor_get(v_x_1149_, 0);
v_p_1157_ = lean_ctor_get(v_x_1149_, 1);
v___x_1158_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases));
v___x_1159_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v___x_1158_, v_name_1156_);
if (v___x_1159_ == 0)
{
return v___x_1159_;
}
else
{
v_x_1149_ = v_p_1157_;
goto _start;
}
}
case 2:
{
lean_object* v_name_1161_; lean_object* v_p_u2081_1162_; lean_object* v_p_u2082_1163_; lean_object* v___x_1167_; uint8_t v___x_1168_; 
v_name_1161_ = lean_ctor_get(v_x_1149_, 0);
v_p_u2081_1162_ = lean_ctor_get(v_x_1149_, 1);
v_p_u2082_1163_ = lean_ctor_get(v_x_1149_, 2);
v___x_1167_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__0));
v___x_1168_ = lean_name_eq(v_name_1161_, v___x_1167_);
if (v___x_1168_ == 0)
{
lean_object* v___x_1169_; uint8_t v___x_1170_; 
v___x_1169_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__2));
v___x_1170_ = lean_name_eq(v_name_1161_, v___x_1169_);
if (v___x_1170_ == 0)
{
return v___x_1170_;
}
else
{
goto v___jp_1164_;
}
}
else
{
goto v___jp_1164_;
}
v___jp_1164_:
{
uint8_t v___x_1165_; 
v___x_1165_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_p_u2081_1162_);
if (v___x_1165_ == 0)
{
return v___x_1165_;
}
else
{
v_x_1149_ = v_p_u2082_1163_;
goto _start;
}
}
}
case 3:
{
lean_object* v_p_1171_; 
v_p_1171_ = lean_ctor_get(v_x_1149_, 2);
v_x_1149_ = v_p_1171_;
goto _start;
}
case 9:
{
lean_object* v_p_1173_; 
v_p_1173_ = lean_ctor_get(v_x_1149_, 2);
v_x_1149_ = v_p_1173_;
goto _start;
}
default: 
{
uint8_t v___x_1175_; 
v___x_1175_ = 0;
return v___x_1175_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___boxed(lean_object* v_x_1176_){
_start:
{
uint8_t v_res_1177_; lean_object* v_r_1178_; 
v_res_1177_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_x_1176_);
lean_dec_ref(v_x_1176_);
v_r_1178_ = lean_box(v_res_1177_);
return v_r_1178_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1(lean_object* v_env_1179_, lean_object* v_opts_1180_, lean_object* v_kind_1181_){
_start:
{
uint8_t v___x_1182_; lean_object* v___y_1183_; uint8_t v___y_1184_; 
v___x_1182_ = 1;
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_1179_, v_opts_1180_, v_kind_1181_, v___x_1182_);
v___y_1183_ = _res.v0;
v___y_1184_ = _res.v1;
}
if (v___y_1184_ == 0)
{
lean_object* v___x_1185_; 
lean_dec(v___y_1183_);
v___x_1185_ = lean_box(0);
return v___x_1185_;
}
else
{
lean_object* v___x_1186_; 
v___x_1186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1186_, 0, v___y_1183_);
return v___x_1186_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1___boxed(lean_object* v_env_1187_, lean_object* v_opts_1188_, lean_object* v_kind_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1(v_env_1187_, v_opts_1188_, v_kind_1189_);
lean_dec(v_kind_1189_);
lean_dec_ref(v_opts_1188_);
lean_dec_ref(v_env_1187_);
return v_res_1190_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(lean_object* v_env_1191_, lean_object* v_opts_1192_, lean_object* v_kind_1193_){
_start:
{
uint8_t v___x_1194_; lean_object* v___x_1195_; 
v___x_1194_ = 0;
v___x_1195_ = l_Lean_Environment_find_x3f(v_env_1191_, v_kind_1193_, v___x_1194_);
if (!lean_is_scalar(v___x_1195_))
{
lean_object* v_val_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; uint8_t v___x_1199_; 
v_val_1196_ = lean_ctor_get(v___x_1195_, 0);
lean_inc(v_val_1196_);
lean_dec_ref_known(v___x_1195_, 1);
v___x_1197_ = l_Lean_ConstantInfo_type(v_val_1196_);
lean_dec(v_val_1196_);
v___x_1198_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_1199_ = l_Lean_Expr_isConstOf(v___x_1197_, v___x_1198_);
lean_dec_ref(v___x_1197_);
if (v___x_1199_ == 0)
{
return v___x_1199_;
}
else
{
lean_object* v___y_1200_; uint8_t v___y_1201_; 
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_env_1191_, v_opts_1192_, v_kind_1193_, v___x_1199_);
v___y_1200_ = _res.v0;
v___y_1201_ = _res.v1;
}
if (v___y_1201_ == 0)
{
lean_dec(v___y_1200_);
return v___x_1194_;
}
else
{
if (lean_obj_tag(v___y_1200_) == 4)
{
lean_dec_ref_known(v___y_1200_, 4);
return v___x_1194_;
}
else
{
uint8_t v___x_1202_; 
v___x_1202_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v___y_1200_);
lean_dec(v___y_1200_);
return v___x_1202_;
}
}
}
}
else
{
return v___x_1194_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter___boxed(lean_object* v_env_1203_, lean_object* v_opts_1204_, lean_object* v_kind_1205_){
_start:
{
uint8_t v_res_1206_; lean_object* v_r_1207_; 
v_res_1206_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(v_env_1203_, v_opts_1204_, v_kind_1205_);
lean_dec(v_kind_1205_);
lean_dec_ref(v_opts_1204_);
lean_dec_ref(v_env_1203_);
v_r_1207_ = lean_box(v_res_1206_);
return v_r_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getConditionalFormatter_x3f(lean_object* v_env_1208_, lean_object* v_kind_1209_){
_start:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1210_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_1211_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_1210_, v_env_1208_, v_kind_1209_);
v___x_1212_ = l_List_head_x3f___redArg(v___x_1211_);
lean_dec(v___x_1211_);
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getConditionalFormatter_x3f___boxed(lean_object* v_env_1213_, lean_object* v_kind_1214_){
_start:
{
lean_object* v_res_1215_; 
v_res_1215_ = l_Lean_Fmt_getConditionalFormatter_x3f(v_env_1213_, v_kind_1214_);
lean_dec(v_kind_1214_);
lean_dec_ref(v_env_1213_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getQuantifierFormatter_x3f(lean_object* v_env_1216_, lean_object* v_kind_1217_){
_start:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; 
v___x_1218_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_1219_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_1218_, v_env_1216_, v_kind_1217_);
v___x_1220_ = l_List_head_x3f___redArg(v___x_1219_);
lean_dec(v___x_1219_);
return v___x_1220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getQuantifierFormatter_x3f___boxed(lean_object* v_env_1221_, lean_object* v_kind_1222_){
_start:
{
lean_object* v_res_1223_; 
v_res_1223_ = l_Lean_Fmt_getQuantifierFormatter_x3f(v_env_1221_, v_kind_1222_);
lean_dec(v_kind_1222_);
lean_dec_ref(v_env_1221_);
return v_res_1223_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1(lean_object* v_msg_1238_){
_start:
{
lean_object* v___f_1239_; lean_object* v___f_1240_; lean_object* v___f_1241_; lean_object* v___f_1242_; lean_object* v___f_1243_; lean_object* v___f_1244_; lean_object* v___f_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; 
v___f_1239_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__0));
v___f_1240_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__1));
v___f_1241_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__2));
v___f_1242_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__3));
v___f_1243_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__4));
v___f_1244_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__5));
v___f_1245_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__6));
v___x_1246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1246_, 0, v___f_1239_);
lean_ctor_set(v___x_1246_, 1, v___f_1240_);
v___x_1247_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1246_);
lean_ctor_set(v___x_1247_, 1, v___f_1241_);
lean_ctor_set(v___x_1247_, 2, v___f_1242_);
lean_ctor_set(v___x_1247_, 3, v___f_1243_);
lean_ctor_set(v___x_1247_, 4, v___f_1244_);
v___x_1248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1248_, 0, v___x_1247_);
lean_ctor_set(v___x_1248_, 1, v___f_1245_);
v___x_1249_ = ((lean_object*)(l_Lean_Fmt_instInhabitedQuantifierChain_default));
v___x_1250_ = l_instInhabitedOfMonad___redArg(v___x_1248_, v___x_1249_);
v___x_1251_ = lean_panic_fn_borrowed(v___x_1250_, v_msg_1238_);
lean_dec(v___x_1250_);
return v___x_1251_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(lean_object* v_env_1252_, lean_object* v_a_1253_){
_start:
{
lean_object* v_snd_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1317_; 
v_snd_1254_ = lean_ctor_get(v_a_1253_, 1);
v_isSharedCheck_1317_ = !lean_is_exclusive(v_a_1253_);
if (v_isSharedCheck_1317_ == 0)
{
lean_object* v_unused_1318_; 
v_unused_1318_ = lean_ctor_get(v_a_1253_, 0);
lean_dec(v_unused_1318_);
v___x_1256_ = v_a_1253_;
v_isShared_1257_ = v_isSharedCheck_1317_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_snd_1254_);
lean_dec(v_a_1253_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1317_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v_snd_1258_; lean_object* v_fst_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1316_; 
v_snd_1258_ = lean_ctor_get(v_snd_1254_, 1);
v_fst_1259_ = lean_ctor_get(v_snd_1254_, 0);
v_isSharedCheck_1316_ = !lean_is_exclusive(v_snd_1254_);
if (v_isSharedCheck_1316_ == 0)
{
v___x_1261_ = v_snd_1254_;
v_isShared_1262_ = v_isSharedCheck_1316_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_snd_1258_);
lean_inc(v_fst_1259_);
lean_dec(v_snd_1254_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1316_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
if (lean_obj_tag(v_fst_1259_) == 1)
{
lean_object* v_fst_1263_; lean_object* v_snd_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1298_; 
v_fst_1263_ = lean_ctor_get(v_snd_1258_, 0);
v_snd_1264_ = lean_ctor_get(v_snd_1258_, 1);
v_isSharedCheck_1298_ = !lean_is_exclusive(v_snd_1258_);
if (v_isSharedCheck_1298_ == 0)
{
v___x_1266_ = v_snd_1258_;
v_isShared_1267_ = v_isSharedCheck_1298_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_snd_1264_);
lean_inc(v_fst_1263_);
lean_dec(v_snd_1258_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1298_;
goto v_resetjp_1265_;
}
v_resetjp_1265_:
{
lean_object* v_val_1268_; lean_object* v___x_1269_; 
v_val_1268_ = lean_ctor_get(v_fst_1259_, 0);
lean_inc(v_val_1268_);
lean_inc(v_fst_1263_);
v___x_1269_ = lean_apply_1(v_val_1268_, v_fst_1263_);
if (lean_obj_tag(v___x_1269_) == 1)
{
lean_object* v_val_1270_; lean_object* v_toQuantifierHeadComponents_1271_; lean_object* v_body_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1278_; 
lean_dec_ref_known(v_fst_1259_, 1);
lean_dec(v_fst_1263_);
v_val_1270_ = lean_ctor_get(v___x_1269_, 0);
lean_inc(v_val_1270_);
lean_dec_ref_known(v___x_1269_, 1);
v_toQuantifierHeadComponents_1271_ = lean_ctor_get(v_val_1270_, 0);
lean_inc_ref(v_toQuantifierHeadComponents_1271_);
v_body_1272_ = lean_ctor_get(v_val_1270_, 1);
lean_inc_n(v_body_1272_, 2);
lean_dec(v_val_1270_);
v___x_1273_ = lean_box(0);
v___x_1274_ = lean_array_push(v_snd_1264_, v_toQuantifierHeadComponents_1271_);
v___x_1275_ = l_Lean_Syntax_getKind(v_body_1272_);
v___x_1276_ = l_Lean_Fmt_getQuantifierFormatter_x3f(v_env_1252_, v___x_1275_);
lean_dec(v___x_1275_);
if (v_isShared_1267_ == 0)
{
lean_ctor_set(v___x_1266_, 1, v___x_1274_);
lean_ctor_set(v___x_1266_, 0, v_body_1272_);
v___x_1278_ = v___x_1266_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v_body_1272_);
lean_ctor_set(v_reuseFailAlloc_1286_, 1, v___x_1274_);
v___x_1278_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
lean_object* v___x_1280_; 
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 1, v___x_1278_);
lean_ctor_set(v___x_1261_, 0, v___x_1276_);
v___x_1280_ = v___x_1261_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v___x_1276_);
lean_ctor_set(v_reuseFailAlloc_1285_, 1, v___x_1278_);
v___x_1280_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
lean_object* v___x_1282_; 
if (v_isShared_1257_ == 0)
{
lean_ctor_set(v___x_1256_, 1, v___x_1280_);
lean_ctor_set(v___x_1256_, 0, v___x_1273_);
v___x_1282_ = v___x_1256_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1273_);
lean_ctor_set(v_reuseFailAlloc_1284_, 1, v___x_1280_);
v___x_1282_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
v_a_1253_ = v___x_1282_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1290_; 
lean_dec(v___x_1269_);
lean_inc(v_fst_1263_);
lean_inc(v_snd_1264_);
v___x_1287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1287_, 0, v_snd_1264_);
lean_ctor_set(v___x_1287_, 1, v_fst_1263_);
v___x_1288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1288_, 0, v___x_1287_);
if (v_isShared_1267_ == 0)
{
v___x_1290_ = v___x_1266_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1297_; 
v_reuseFailAlloc_1297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1297_, 0, v_fst_1263_);
lean_ctor_set(v_reuseFailAlloc_1297_, 1, v_snd_1264_);
v___x_1290_ = v_reuseFailAlloc_1297_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
lean_object* v___x_1292_; 
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 1, v___x_1290_);
v___x_1292_ = v___x_1261_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1296_; 
v_reuseFailAlloc_1296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1296_, 0, v_fst_1259_);
lean_ctor_set(v_reuseFailAlloc_1296_, 1, v___x_1290_);
v___x_1292_ = v_reuseFailAlloc_1296_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
lean_object* v___x_1294_; 
if (v_isShared_1257_ == 0)
{
lean_ctor_set(v___x_1256_, 1, v___x_1292_);
lean_ctor_set(v___x_1256_, 0, v___x_1288_);
v___x_1294_ = v___x_1256_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1288_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v___x_1292_);
v___x_1294_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
return v___x_1294_;
}
}
}
}
}
}
else
{
lean_object* v_fst_1299_; lean_object* v_snd_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1315_; 
v_fst_1299_ = lean_ctor_get(v_snd_1258_, 0);
v_snd_1300_ = lean_ctor_get(v_snd_1258_, 1);
v_isSharedCheck_1315_ = !lean_is_exclusive(v_snd_1258_);
if (v_isSharedCheck_1315_ == 0)
{
v___x_1302_ = v_snd_1258_;
v_isShared_1303_ = v_isSharedCheck_1315_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_snd_1300_);
lean_inc(v_fst_1299_);
lean_dec(v_snd_1258_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1315_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1307_; 
lean_inc(v_fst_1299_);
lean_inc(v_snd_1300_);
v___x_1304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1304_, 0, v_snd_1300_);
lean_ctor_set(v___x_1304_, 1, v_fst_1299_);
v___x_1305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1304_);
if (v_isShared_1303_ == 0)
{
v___x_1307_ = v___x_1302_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v_fst_1299_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v_snd_1300_);
v___x_1307_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
lean_object* v___x_1309_; 
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 1, v___x_1307_);
v___x_1309_ = v___x_1261_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v_fst_1259_);
lean_ctor_set(v_reuseFailAlloc_1313_, 1, v___x_1307_);
v___x_1309_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
lean_object* v___x_1311_; 
if (v_isShared_1257_ == 0)
{
lean_ctor_set(v___x_1256_, 1, v___x_1309_);
lean_ctor_set(v___x_1256_, 0, v___x_1305_);
v___x_1311_ = v___x_1256_;
goto v_reusejp_1310_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v___x_1305_);
lean_ctor_set(v_reuseFailAlloc_1312_, 1, v___x_1309_);
v___x_1311_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1310_;
}
v_reusejp_1310_:
{
return v___x_1311_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg___boxed(lean_object* v_env_1319_, lean_object* v_a_1320_){
_start:
{
lean_object* v_res_1321_; 
v_res_1321_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1319_, v_a_1320_);
lean_dec_ref(v_env_1319_);
return v_res_1321_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3(void){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1326_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__2));
v___x_1327_ = lean_unsigned_to_nat(2u);
v___x_1328_ = lean_unsigned_to_nat(248u);
v___x_1329_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__1));
v___x_1330_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_1331_ = l_mkPanicMessageWithDecl(v___x_1330_, v___x_1329_, v___x_1328_, v___x_1327_, v___x_1326_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(lean_object* v_env_1332_, lean_object* v_deconstructQuantifier_x3f_1333_, lean_object* v_stx_1334_){
_start:
{
lean_object* v_deconstructQuantifier_x3f_1335_; lean_object* v_quantifiers_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v_fst_1342_; 
v_deconstructQuantifier_x3f_1335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_deconstructQuantifier_x3f_1335_, 0, v_deconstructQuantifier_x3f_1333_);
v_quantifiers_1336_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__0));
v___x_1337_ = lean_box(0);
v___x_1338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1338_, 0, v_stx_1334_);
lean_ctor_set(v___x_1338_, 1, v_quantifiers_1336_);
v___x_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1339_, 0, v_deconstructQuantifier_x3f_1335_);
lean_ctor_set(v___x_1339_, 1, v___x_1338_);
v___x_1340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1340_, 0, v___x_1337_);
lean_ctor_set(v___x_1340_, 1, v___x_1339_);
v___x_1341_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1332_, v___x_1340_);
v_fst_1342_ = lean_ctor_get(v___x_1341_, 0);
lean_inc(v_fst_1342_);
lean_dec_ref(v___x_1341_);
if (!lean_is_scalar(v_fst_1342_))
{
lean_object* v_val_1345_; 
v_val_1345_ = lean_ctor_get(v_fst_1342_, 0);
lean_inc(v_val_1345_);
lean_dec_ref_known(v_fst_1342_, 1);
return v_val_1345_;
}
else
{
lean_object* v___x_1343_; lean_object* v___x_1344_; 
v___x_1343_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3);
v___x_1344_ = l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1(v___x_1343_);
return v___x_1344_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___boxed(lean_object* v_env_1346_, lean_object* v_deconstructQuantifier_x3f_1347_, lean_object* v_stx_1348_){
_start:
{
lean_object* v_res_1349_; 
v_res_1349_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(v_env_1346_, v_deconstructQuantifier_x3f_1347_, v_stx_1348_);
lean_dec_ref(v_env_1346_);
return v_res_1349_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0(lean_object* v_env_1350_, lean_object* v_inst_1351_, lean_object* v_a_1352_){
_start:
{
lean_object* v___x_1353_; 
v___x_1353_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1350_, v_a_1352_);
return v___x_1353_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___boxed(lean_object* v_env_1354_, lean_object* v_inst_1355_, lean_object* v_a_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0(v_env_1354_, v_inst_1355_, v_a_1356_);
lean_dec_ref(v_env_1354_);
return v_res_1357_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(lean_object* v_x_1358_, lean_object* v_x_1359_){
_start:
{
if (!lean_is_scalar(v_x_1358_))
{
if (!lean_is_scalar(v_x_1359_))
{
lean_object* v_val_1363_; lean_object* v_val_1364_; uint8_t v___x_1365_; 
v_val_1363_ = lean_ctor_get(v_x_1358_, 0);
v_val_1364_ = lean_ctor_get(v_x_1359_, 0);
v___x_1365_ = l_Lean_Fmt_instBEqInfixOperationPrecs_beq(v_val_1363_, v_val_1364_);
return v___x_1365_;
}
else
{
uint8_t v___x_1362_; 
v___x_1362_ = 0;
return v___x_1362_;
}
}
else
{
if (!lean_is_scalar(v_x_1359_))
{
uint8_t v___x_1361_; 
v___x_1361_ = 0;
return v___x_1361_;
}
else
{
uint8_t v___x_1360_; 
v___x_1360_ = 1;
return v___x_1360_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1___boxed(lean_object* v_x_1366_, lean_object* v_x_1367_){
_start:
{
uint8_t v_res_1368_; lean_object* v_r_1369_; 
v_res_1368_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(v_x_1366_, v_x_1367_);
lean_dec(v_x_1367_);
lean_dec(v_x_1366_);
v_r_1369_ = lean_box(v_res_1368_);
return v_r_1369_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(lean_object* v_a_1370_, lean_object* v_x_1371_){
_start:
{
if (!lean_is_scalar(v_x_1371_))
{
lean_object* v_key_1373_; lean_object* v_tail_1374_; uint8_t v___x_1375_; 
v_key_1373_ = lean_ctor_get(v_x_1371_, 0);
v_tail_1374_ = lean_ctor_get(v_x_1371_, 2);
v___x_1375_ = lean_name_eq(v_key_1373_, v_a_1370_);
if (v___x_1375_ == 0)
{
v_x_1371_ = v_tail_1374_;
goto _start;
}
else
{
return v___x_1375_;
}
}
else
{
uint8_t v___x_1372_; 
v___x_1372_ = 0;
return v___x_1372_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg___boxed(lean_object* v_a_1377_, lean_object* v_x_1378_){
_start:
{
uint8_t v_res_1379_; lean_object* v_r_1380_; 
v_res_1379_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1377_, v_x_1378_);
lean_dec(v_x_1378_);
lean_dec(v_a_1377_);
v_r_1380_ = lean_box(v_res_1379_);
return v_r_1380_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(lean_object* v_m_1381_, lean_object* v_a_1382_){
_start:
{
lean_object* v_buckets_1383_; lean_object* v___x_1384_; uint64_t v___y_1386_; 
v_buckets_1383_ = lean_ctor_get(v_m_1381_, 1);
v___x_1384_ = lean_array_get_size(v_buckets_1383_);
if (lean_obj_tag(v_a_1382_) == 0)
{
uint64_t v___x_1400_; 
v___x_1400_ = 1723ULL;
v___y_1386_ = v___x_1400_;
goto v___jp_1385_;
}
else
{
uint64_t v_hash_1401_; 
v_hash_1401_ = lean_ctor_get_uint64(v_a_1382_, sizeof(void*)*2);
v___y_1386_ = v_hash_1401_;
goto v___jp_1385_;
}
v___jp_1385_:
{
uint64_t v___x_1387_; uint64_t v___x_1388_; uint64_t v_fold_1389_; uint64_t v___x_1390_; uint64_t v___x_1391_; uint64_t v___x_1392_; size_t v___x_1393_; size_t v___x_1394_; size_t v___x_1395_; size_t v___x_1396_; size_t v___x_1397_; lean_object* v___x_1398_; uint8_t v___x_1399_; 
v___x_1387_ = 32ULL;
v___x_1388_ = lean_uint64_shift_right(v___y_1386_, v___x_1387_);
v_fold_1389_ = lean_uint64_xor(v___y_1386_, v___x_1388_);
v___x_1390_ = 16ULL;
v___x_1391_ = lean_uint64_shift_right(v_fold_1389_, v___x_1390_);
v___x_1392_ = lean_uint64_xor(v_fold_1389_, v___x_1391_);
v___x_1393_ = lean_uint64_to_usize(v___x_1392_);
v___x_1394_ = lean_usize_of_nat(v___x_1384_);
v___x_1395_ = ((size_t)1ULL);
v___x_1396_ = lean_usize_sub(v___x_1394_, v___x_1395_);
v___x_1397_ = lean_usize_land(v___x_1393_, v___x_1396_);
v___x_1398_ = lean_array_uget_borrowed(v_buckets_1383_, v___x_1397_);
v___x_1399_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1382_, v___x_1398_);
return v___x_1399_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg___boxed(lean_object* v_m_1402_, lean_object* v_a_1403_){
_start:
{
uint8_t v_res_1404_; lean_object* v_r_1405_; 
v_res_1404_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_m_1402_, v_a_1403_);
lean_dec(v_a_1403_);
lean_dec_ref(v_m_1402_);
v_r_1405_ = lean_box(v_res_1404_);
return v_r_1405_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(lean_object* v_env_1406_, lean_object* v_opts_1407_, lean_object* v_op_1408_, lean_object* v_stx_1409_){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; uint8_t v___x_1428_; 
v___x_1426_ = l_Lean_Syntax_getNumArgs(v_stx_1409_);
v___x_1427_ = lean_unsigned_to_nat(3u);
v___x_1428_ = lean_nat_dec_eq(v___x_1426_, v___x_1427_);
lean_dec(v___x_1426_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1429_ = lean_unsigned_to_nat(1u);
v___x_1430_ = lean_mk_empty_array_with_capacity(v___x_1429_);
v___x_1431_ = lean_array_push(v___x_1430_, v_stx_1409_);
return v___x_1431_;
}
else
{
lean_object* v_precs_x3f_1432_; lean_object* v_extendedChainKinds_1433_; lean_object* v___x_1434_; 
v_precs_x3f_1432_ = lean_ctor_get(v_op_1408_, 0);
v_extendedChainKinds_1433_ = lean_ctor_get(v_op_1408_, 1);
lean_inc(v_stx_1409_);
v___x_1434_ = l_Lean_Syntax_getKind(v_stx_1409_);
if (!lean_is_scalar(v_precs_x3f_1432_))
{
lean_object* v_op_x27_x3f_1440_; 
v_op_x27_x3f_1440_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_1406_, v_opts_1407_, v___x_1434_);
if (!lean_is_scalar(v_op_x27_x3f_1440_))
{
lean_object* v_val_1441_; lean_object* v_precs_x3f_1442_; uint8_t v___x_1443_; 
v_val_1441_ = lean_ctor_get(v_op_x27_x3f_1440_, 0);
lean_inc(v_val_1441_);
lean_dec_ref_known(v_op_x27_x3f_1440_, 1);
v_precs_x3f_1442_ = lean_ctor_get(v_val_1441_, 0);
lean_inc(v_precs_x3f_1442_);
lean_dec(v_val_1441_);
v___x_1443_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(v_precs_x3f_1442_, v_precs_x3f_1432_);
lean_dec(v_precs_x3f_1442_);
if (v___x_1443_ == 0)
{
goto v___jp_1435_;
}
else
{
lean_dec(v___x_1434_);
goto v___jp_1410_;
}
}
else
{
goto v___jp_1435_;
}
}
else
{
goto v___jp_1435_;
}
v___jp_1435_:
{
uint8_t v___x_1436_; 
v___x_1436_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_extendedChainKinds_1433_, v___x_1434_);
lean_dec(v___x_1434_);
if (v___x_1436_ == 0)
{
lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___x_1437_ = lean_unsigned_to_nat(1u);
v___x_1438_ = lean_mk_empty_array_with_capacity(v___x_1437_);
v___x_1439_ = lean_array_push(v___x_1438_, v_stx_1409_);
return v___x_1439_;
}
else
{
goto v___jp_1410_;
}
}
}
v___jp_1410_:
{
lean_object* v___x_1411_; lean_object* v_op_1412_; uint8_t v___x_1413_; 
v___x_1411_ = lean_unsigned_to_nat(1u);
v_op_1412_ = l_Lean_Syntax_getArg(v_stx_1409_, v___x_1411_);
v___x_1413_ = l_Lean_Syntax_isAtom(v_op_1412_);
if (v___x_1413_ == 0)
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
lean_dec(v_op_1412_);
v___x_1414_ = lean_mk_empty_array_with_capacity(v___x_1411_);
v___x_1415_ = lean_array_push(v___x_1414_, v_stx_1409_);
return v___x_1415_;
}
else
{
lean_object* v___x_1416_; lean_object* v_left_1417_; lean_object* v___x_1418_; lean_object* v_right_1419_; lean_object* v_leftChain_1420_; lean_object* v_rightChain_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
v___x_1416_ = lean_unsigned_to_nat(0u);
v_left_1417_ = l_Lean_Syntax_getArg(v_stx_1409_, v___x_1416_);
v___x_1418_ = lean_unsigned_to_nat(2u);
v_right_1419_ = l_Lean_Syntax_getArg(v_stx_1409_, v___x_1418_);
lean_dec(v_stx_1409_);
v_leftChain_1420_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1406_, v_opts_1407_, v_op_1408_, v_left_1417_);
v_rightChain_1421_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1406_, v_opts_1407_, v_op_1408_, v_right_1419_);
v___x_1422_ = lean_mk_empty_array_with_capacity(v___x_1411_);
v___x_1423_ = lean_array_push(v___x_1422_, v_op_1412_);
v___x_1424_ = l_Array_append___redArg(v_leftChain_1420_, v___x_1423_);
lean_dec_ref(v___x_1423_);
v___x_1425_ = l_Array_append___redArg(v___x_1424_, v_rightChain_1421_);
lean_dec_ref(v_rightChain_1421_);
return v___x_1425_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain___boxed(lean_object* v_env_1444_, lean_object* v_opts_1445_, lean_object* v_op_1446_, lean_object* v_stx_1447_){
_start:
{
lean_object* v_res_1448_; 
v_res_1448_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1444_, v_opts_1445_, v_op_1446_, v_stx_1447_);
lean_dec_ref(v_op_1446_);
lean_dec_ref(v_opts_1445_);
lean_dec_ref(v_env_1444_);
return v_res_1448_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0(lean_object* v_00_u03b2_1449_, lean_object* v_m_1450_, lean_object* v_a_1451_){
_start:
{
uint8_t v___x_1452_; 
v___x_1452_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_m_1450_, v_a_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___boxed(lean_object* v_00_u03b2_1453_, lean_object* v_m_1454_, lean_object* v_a_1455_){
_start:
{
uint8_t v_res_1456_; lean_object* v_r_1457_; 
v_res_1456_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0(v_00_u03b2_1453_, v_m_1454_, v_a_1455_);
lean_dec(v_a_1455_);
lean_dec_ref(v_m_1454_);
v_r_1457_ = lean_box(v_res_1456_);
return v_r_1457_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0(lean_object* v_00_u03b2_1458_, lean_object* v_a_1459_, lean_object* v_x_1460_){
_start:
{
uint8_t v___x_1461_; 
v___x_1461_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1459_, v_x_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1462_, lean_object* v_a_1463_, lean_object* v_x_1464_){
_start:
{
uint8_t v_res_1465_; lean_object* v_r_1466_; 
v_res_1465_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0(v_00_u03b2_1462_, v_a_1463_, v_x_1464_);
lean_dec(v_x_1464_);
lean_dec(v_a_1463_);
v_r_1466_ = lean_box(v_res_1465_);
return v_r_1466_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(lean_object* v___x_1467_, lean_object* v___x_1468_, lean_object* v___x_1469_, lean_object* v_a_1470_, lean_object* v_b_1471_){
_start:
{
lean_object* v_it_1473_; lean_object* v_startInclusive_1474_; lean_object* v_endExclusive_1475_; 
if (!lean_is_scalar(v_a_1470_))
{
lean_object* v_currPos_1481_; lean_object* v_searcher_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1586_; 
v_currPos_1481_ = lean_ctor_get(v_a_1470_, 0);
v_searcher_1482_ = lean_ctor_get(v_a_1470_, 1);
v_isSharedCheck_1586_ = !lean_is_exclusive(v_a_1470_);
if (v_isSharedCheck_1586_ == 0)
{
v___x_1484_ = v_a_1470_;
v_isShared_1485_ = v_isSharedCheck_1586_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_searcher_1482_);
lean_inc(v_currPos_1481_);
lean_dec(v_a_1470_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1586_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v_it_1487_; lean_object* v_it_1493_; lean_object* v_startPos_1494_; lean_object* v_endPos_1495_; 
switch(lean_obj_tag(v_searcher_1482_))
{
case 0:
{
lean_object* v_pos_1508_; lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1520_; 
lean_del_object(v___x_1484_);
v_pos_1508_ = lean_ctor_get(v_searcher_1482_, 0);
v_isSharedCheck_1520_ = !lean_is_exclusive(v_searcher_1482_);
if (v_isSharedCheck_1520_ == 0)
{
v___x_1510_ = v_searcher_1482_;
v_isShared_1511_ = v_isSharedCheck_1520_;
goto v_resetjp_1509_;
}
else
{
lean_inc(v_pos_1508_);
lean_dec(v_searcher_1482_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1520_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
lean_object* v_startInclusive_1512_; lean_object* v_endExclusive_1513_; lean_object* v___x_1514_; uint8_t v_decide_1515_; 
v_startInclusive_1512_ = lean_ctor_get(v___x_1468_, 1);
v_endExclusive_1513_ = lean_ctor_get(v___x_1468_, 2);
v___x_1514_ = lean_nat_sub(v_endExclusive_1513_, v_startInclusive_1512_);
v_decide_1515_ = lean_nat_dec_eq(v_pos_1508_, v___x_1514_);
lean_dec(v___x_1514_);
if (v_decide_1515_ == 0)
{
lean_object* v___x_1517_; 
lean_inc(v_pos_1508_);
if (v_isShared_1511_ == 0)
{
lean_ctor_set_tag(v___x_1510_, 1);
v___x_1517_ = v___x_1510_;
goto v_reusejp_1516_;
}
else
{
lean_object* v_reuseFailAlloc_1518_; 
v_reuseFailAlloc_1518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1518_, 0, v_pos_1508_);
v___x_1517_ = v_reuseFailAlloc_1518_;
goto v_reusejp_1516_;
}
v_reusejp_1516_:
{
lean_inc(v_pos_1508_);
v_it_1493_ = v___x_1517_;
v_startPos_1494_ = v_pos_1508_;
v_endPos_1495_ = v_pos_1508_;
goto v___jp_1492_;
}
}
else
{
lean_object* v___x_1519_; 
lean_del_object(v___x_1510_);
v___x_1519_ = lean_box(3);
lean_inc(v_pos_1508_);
v_it_1493_ = v___x_1519_;
v_startPos_1494_ = v_pos_1508_;
v_endPos_1495_ = v_pos_1508_;
goto v___jp_1492_;
}
}
}
case 1:
{
lean_object* v_pos_1521_; lean_object* v___x_1523_; uint8_t v_isShared_1524_; uint8_t v_isSharedCheck_1529_; 
v_pos_1521_ = lean_ctor_get(v_searcher_1482_, 0);
v_isSharedCheck_1529_ = !lean_is_exclusive(v_searcher_1482_);
if (v_isSharedCheck_1529_ == 0)
{
v___x_1523_ = v_searcher_1482_;
v_isShared_1524_ = v_isSharedCheck_1529_;
goto v_resetjp_1522_;
}
else
{
lean_inc(v_pos_1521_);
lean_dec(v_searcher_1482_);
v___x_1523_ = lean_box(0);
v_isShared_1524_ = v_isSharedCheck_1529_;
goto v_resetjp_1522_;
}
v_resetjp_1522_:
{
lean_object* v___x_1525_; lean_object* v___x_1527_; 
v___x_1525_ = lean_string_utf8_next_fast(v___x_1467_, v_pos_1521_);
lean_dec(v_pos_1521_);
if (v_isShared_1524_ == 0)
{
lean_ctor_set_tag(v___x_1523_, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1525_);
v___x_1527_ = v___x_1523_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1528_; 
v_reuseFailAlloc_1528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1528_, 0, v___x_1525_);
v___x_1527_ = v_reuseFailAlloc_1528_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
v_it_1487_ = v___x_1527_;
goto v___jp_1486_;
}
}
}
case 2:
{
lean_object* v_needle_1530_; lean_object* v_table_1531_; lean_object* v_stackPos_1532_; lean_object* v_needlePos_1533_; lean_object* v___x_1535_; uint8_t v_isShared_1536_; uint8_t v_isSharedCheck_1585_; 
v_needle_1530_ = lean_ctor_get(v_searcher_1482_, 0);
v_table_1531_ = lean_ctor_get(v_searcher_1482_, 1);
v_stackPos_1532_ = lean_ctor_get(v_searcher_1482_, 2);
v_needlePos_1533_ = lean_ctor_get(v_searcher_1482_, 3);
v_isSharedCheck_1585_ = !lean_is_exclusive(v_searcher_1482_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1535_ = v_searcher_1482_;
v_isShared_1536_ = v_isSharedCheck_1585_;
goto v_resetjp_1534_;
}
else
{
lean_inc(v_needlePos_1533_);
lean_inc(v_stackPos_1532_);
lean_inc(v_table_1531_);
lean_inc(v_needle_1530_);
lean_dec(v_searcher_1482_);
v___x_1535_ = lean_box(0);
v_isShared_1536_ = v_isSharedCheck_1585_;
goto v_resetjp_1534_;
}
v_resetjp_1534_:
{
lean_object* v_str_1537_; lean_object* v_startInclusive_1538_; lean_object* v_endExclusive_1539_; lean_object* v_basePos_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; uint8_t v___x_1543_; 
v_str_1537_ = lean_ctor_get(v_needle_1530_, 0);
v_startInclusive_1538_ = lean_ctor_get(v_needle_1530_, 1);
v_endExclusive_1539_ = lean_ctor_get(v_needle_1530_, 2);
v_basePos_1540_ = lean_nat_sub(v_stackPos_1532_, v_needlePos_1533_);
v___x_1541_ = lean_nat_sub(v_endExclusive_1539_, v_startInclusive_1538_);
v___x_1542_ = lean_nat_add(v_basePos_1540_, v___x_1541_);
v___x_1543_ = lean_nat_dec_le(v___x_1542_, v___x_1469_);
lean_dec(v___x_1542_);
if (v___x_1543_ == 0)
{
uint8_t v___x_1544_; 
lean_dec(v___x_1541_);
lean_del_object(v___x_1535_);
lean_dec(v_needlePos_1533_);
lean_dec(v_stackPos_1532_);
lean_dec_ref(v_table_1531_);
lean_dec_ref(v_needle_1530_);
v___x_1544_ = lean_nat_dec_lt(v_basePos_1540_, v___x_1469_);
lean_dec(v_basePos_1540_);
if (v___x_1544_ == 0)
{
lean_del_object(v___x_1484_);
goto v___jp_1506_;
}
else
{
lean_object* v___x_1545_; 
v___x_1545_ = lean_box(3);
v_it_1487_ = v___x_1545_;
goto v___jp_1486_;
}
}
else
{
uint8_t v_stackByte_1546_; lean_object* v___x_1547_; uint8_t v_patByte_1548_; uint8_t v___x_1549_; 
lean_dec(v_basePos_1540_);
lean_inc(v_stackPos_1532_);
v_stackByte_1546_ = lean_string_get_byte_fast(v___x_1467_, v_stackPos_1532_);
v___x_1547_ = lean_nat_add(v_startInclusive_1538_, v_needlePos_1533_);
v_patByte_1548_ = lean_string_get_byte_fast(v_str_1537_, v___x_1547_);
v___x_1549_ = lean_uint8_dec_eq(v_stackByte_1546_, v_patByte_1548_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1550_; uint8_t v_decide_1551_; 
lean_dec(v___x_1541_);
v___x_1550_ = lean_unsigned_to_nat(0u);
v_decide_1551_ = lean_nat_dec_eq(v_needlePos_1533_, v___x_1550_);
if (v_decide_1551_ == 0)
{
lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v_newNeedlePos_1554_; uint8_t v___x_1555_; 
v___x_1552_ = lean_unsigned_to_nat(1u);
v___x_1553_ = lean_nat_sub(v_needlePos_1533_, v___x_1552_);
lean_dec(v_needlePos_1533_);
v_newNeedlePos_1554_ = lean_array_fget_borrowed(v_table_1531_, v___x_1553_);
lean_dec(v___x_1553_);
v___x_1555_ = lean_nat_dec_eq(v_newNeedlePos_1554_, v___x_1550_);
if (v___x_1555_ == 0)
{
lean_object* v___x_1557_; 
lean_inc(v_newNeedlePos_1554_);
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 3, v_newNeedlePos_1554_);
v___x_1557_ = v___x_1535_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_needle_1530_);
lean_ctor_set(v_reuseFailAlloc_1558_, 1, v_table_1531_);
lean_ctor_set(v_reuseFailAlloc_1558_, 2, v_stackPos_1532_);
lean_ctor_set(v_reuseFailAlloc_1558_, 3, v_newNeedlePos_1554_);
v___x_1557_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
v_it_1487_ = v___x_1557_;
goto v___jp_1486_;
}
}
else
{
lean_object* v_nextStackPos_1559_; lean_object* v___x_1561_; 
v_nextStackPos_1559_ = l_String_Slice_posGE___redArg(v___x_1468_, v_stackPos_1532_);
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 3, v___x_1550_);
lean_ctor_set(v___x_1535_, 2, v_nextStackPos_1559_);
v___x_1561_ = v___x_1535_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_needle_1530_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v_table_1531_);
lean_ctor_set(v_reuseFailAlloc_1562_, 2, v_nextStackPos_1559_);
lean_ctor_set(v_reuseFailAlloc_1562_, 3, v___x_1550_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
v_it_1487_ = v___x_1561_;
goto v___jp_1486_;
}
}
}
else
{
lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v_nextStackPos_1565_; lean_object* v___x_1567_; 
lean_dec(v_needlePos_1533_);
v___x_1563_ = lean_unsigned_to_nat(1u);
v___x_1564_ = lean_nat_add(v_stackPos_1532_, v___x_1563_);
lean_dec(v_stackPos_1532_);
v_nextStackPos_1565_ = l_String_Slice_posGE___redArg(v___x_1468_, v___x_1564_);
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 3, v___x_1550_);
lean_ctor_set(v___x_1535_, 2, v_nextStackPos_1565_);
v___x_1567_ = v___x_1535_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1568_; 
v_reuseFailAlloc_1568_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1568_, 0, v_needle_1530_);
lean_ctor_set(v_reuseFailAlloc_1568_, 1, v_table_1531_);
lean_ctor_set(v_reuseFailAlloc_1568_, 2, v_nextStackPos_1565_);
lean_ctor_set(v_reuseFailAlloc_1568_, 3, v___x_1550_);
v___x_1567_ = v_reuseFailAlloc_1568_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
v_it_1487_ = v___x_1567_;
goto v___jp_1486_;
}
}
}
else
{
lean_object* v___x_1569_; lean_object* v_nextStackPos_1570_; lean_object* v_nextNeedlePos_1571_; uint8_t v_decide_1572_; 
lean_del_object(v___x_1484_);
v___x_1569_ = lean_unsigned_to_nat(1u);
v_nextStackPos_1570_ = lean_nat_add(v_stackPos_1532_, v___x_1569_);
lean_dec(v_stackPos_1532_);
v_nextNeedlePos_1571_ = lean_nat_add(v_needlePos_1533_, v___x_1569_);
lean_dec(v_needlePos_1533_);
v_decide_1572_ = lean_nat_dec_eq(v_nextNeedlePos_1571_, v___x_1541_);
lean_dec(v___x_1541_);
if (v_decide_1572_ == 0)
{
lean_object* v___x_1574_; 
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 3, v_nextNeedlePos_1571_);
lean_ctor_set(v___x_1535_, 2, v_nextStackPos_1570_);
v___x_1574_ = v___x_1535_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v_needle_1530_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v_table_1531_);
lean_ctor_set(v_reuseFailAlloc_1577_, 2, v_nextStackPos_1570_);
lean_ctor_set(v_reuseFailAlloc_1577_, 3, v_nextNeedlePos_1571_);
v___x_1574_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
lean_object* v___x_1575_; 
v___x_1575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1575_, 0, v_currPos_1481_);
lean_ctor_set(v___x_1575_, 1, v___x_1574_);
v_a_1470_ = v___x_1575_;
goto _start;
}
}
else
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1583_; 
v___x_1578_ = lean_nat_sub(v_nextStackPos_1570_, v_nextNeedlePos_1571_);
lean_dec(v_nextNeedlePos_1571_);
v___x_1579_ = l_String_Slice_pos_x21(v___x_1468_, v___x_1578_);
lean_dec(v___x_1578_);
v___x_1580_ = l_String_Slice_pos_x21(v___x_1468_, v_nextStackPos_1570_);
v___x_1581_ = lean_unsigned_to_nat(0u);
if (v_isShared_1536_ == 0)
{
lean_ctor_set(v___x_1535_, 3, v___x_1581_);
lean_ctor_set(v___x_1535_, 2, v_nextStackPos_1570_);
v___x_1583_ = v___x_1535_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_needle_1530_);
lean_ctor_set(v_reuseFailAlloc_1584_, 1, v_table_1531_);
lean_ctor_set(v_reuseFailAlloc_1584_, 2, v_nextStackPos_1570_);
lean_ctor_set(v_reuseFailAlloc_1584_, 3, v___x_1581_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
v_it_1493_ = v___x_1583_;
v_startPos_1494_ = v___x_1579_;
v_endPos_1495_ = v___x_1580_;
goto v___jp_1492_;
}
}
}
}
}
}
case 3:
{
lean_del_object(v___x_1484_);
goto v___jp_1506_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1486_:
{
lean_object* v___x_1489_; 
if (v_isShared_1485_ == 0)
{
lean_ctor_set(v___x_1484_, 1, v_it_1487_);
v___x_1489_ = v___x_1484_;
goto v_reusejp_1488_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v_currPos_1481_);
lean_ctor_set(v_reuseFailAlloc_1491_, 1, v_it_1487_);
v___x_1489_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1488_;
}
v_reusejp_1488_:
{
v_a_1470_ = v___x_1489_;
goto _start;
}
}
v___jp_1492_:
{
lean_object* v_slice_1496_; lean_object* v_startInclusive_1497_; lean_object* v_endExclusive_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1505_; 
v_slice_1496_ = l_String_Slice_subslice_x21(v___x_1468_, v_currPos_1481_, v_startPos_1494_);
v_startInclusive_1497_ = lean_ctor_get(v_slice_1496_, 0);
v_endExclusive_1498_ = lean_ctor_get(v_slice_1496_, 1);
v_isSharedCheck_1505_ = !lean_is_exclusive(v_slice_1496_);
if (v_isSharedCheck_1505_ == 0)
{
v___x_1500_ = v_slice_1496_;
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_endExclusive_1498_);
lean_inc(v_startInclusive_1497_);
lean_dec(v_slice_1496_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v_nextIt_1503_; 
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 1, v_it_1493_);
lean_ctor_set(v___x_1500_, 0, v_endPos_1495_);
v_nextIt_1503_ = v___x_1500_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v_endPos_1495_);
lean_ctor_set(v_reuseFailAlloc_1504_, 1, v_it_1493_);
v_nextIt_1503_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
v_it_1473_ = v_nextIt_1503_;
v_startInclusive_1474_ = v_startInclusive_1497_;
v_endExclusive_1475_ = v_endExclusive_1498_;
goto v___jp_1472_;
}
}
}
v___jp_1506_:
{
lean_object* v___x_1507_; 
v___x_1507_ = lean_box(1);
lean_inc(v___x_1469_);
v_it_1473_ = v___x_1507_;
v_startInclusive_1474_ = v_currPos_1481_;
v_endExclusive_1475_ = v___x_1469_;
goto v___jp_1472_;
}
}
}
else
{
lean_dec(v___x_1469_);
lean_dec_ref(v___x_1467_);
return v_b_1471_;
}
v___jp_1472_:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; 
lean_inc_ref(v___x_1467_);
v___x_1476_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1476_, 0, v___x_1467_);
lean_ctor_set(v___x_1476_, 1, v_startInclusive_1474_);
lean_ctor_set(v___x_1476_, 2, v_endExclusive_1475_);
v___x_1477_ = l_String_Slice_toString(v___x_1476_);
lean_dec_ref_known(v___x_1476_, 3);
v___x_1478_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_1477_);
v___x_1479_ = lean_array_push(v_b_1471_, v___x_1478_);
v_a_1470_ = v_it_1473_;
v_b_1471_ = v___x_1479_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg___boxed(lean_object* v___x_1587_, lean_object* v___x_1588_, lean_object* v___x_1589_, lean_object* v_a_1590_, lean_object* v_b_1591_){
_start:
{
lean_object* v_res_1592_; 
v_res_1592_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1587_, v___x_1588_, v___x_1589_, v_a_1590_, v_b_1591_);
lean_dec_ref(v___x_1588_);
return v_res_1592_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtRawAsInSource___closed__3(void){
_start:
{
lean_object* v___x_1597_; 
v___x_1597_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawAsInSource(uint8_t v_isFallback_1599_, lean_object* v_stx_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_){
_start:
{
uint8_t v___x_1603_; lean_object* v___x_1604_; 
v___x_1603_ = 0;
v___x_1604_ = l_Lean_Syntax_getPos_x3f(v_stx_1600_, v___x_1603_);
if (lean_obj_tag(v___x_1604_) == 1)
{
lean_object* v_val_1605_; lean_object* v___x_1606_; 
v_val_1605_ = lean_ctor_get(v___x_1604_, 0);
lean_inc(v_val_1605_);
lean_dec_ref_known(v___x_1604_, 1);
v___x_1606_ = l_Lean_Syntax_getTailPos_x3f(v_stx_1600_, v___x_1603_);
if (lean_obj_tag(v___x_1606_) == 1)
{
lean_object* v_text_1607_; lean_object* v_val_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1658_; 
v_text_1607_ = lean_ctor_get(v_a_1601_, 1);
v_val_1608_ = lean_ctor_get(v___x_1606_, 0);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1606_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1610_ = v___x_1606_;
v_isShared_1611_ = v_isSharedCheck_1658_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_val_1608_);
lean_dec(v___x_1606_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1658_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v_source_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; 
v_source_1612_ = lean_ctor_get(v_text_1607_, 0);
v___x_1613_ = lean_unsigned_to_nat(0u);
v___x_1614_ = lean_string_utf8_byte_size(v_source_1612_);
lean_inc_ref(v_source_1612_);
v___x_1615_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1615_, 0, v_source_1612_);
lean_ctor_set(v___x_1615_, 1, v___x_1613_);
lean_ctor_set(v___x_1615_, 2, v___x_1614_);
v___x_1616_ = l_String_Slice_pos_x3f(v___x_1615_, v_val_1605_);
if (!lean_is_scalar(v___x_1616_))
{
lean_object* v_val_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1657_; 
lean_del_object(v___x_1610_);
v_val_1624_ = lean_ctor_get(v___x_1616_, 0);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1616_);
if (v_isSharedCheck_1657_ == 0)
{
v___x_1626_ = v___x_1616_;
v_isShared_1627_ = v_isSharedCheck_1657_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_val_1624_);
lean_dec(v___x_1616_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1657_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v___x_1628_; 
v___x_1628_ = l_String_Slice_pos_x3f(v___x_1615_, v_val_1608_);
lean_dec_ref_known(v___x_1615_, 3);
if (!lean_is_scalar(v___x_1628_))
{
lean_object* v_val_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; 
lean_del_object(v___x_1626_);
v_val_1636_ = lean_ctor_get(v___x_1628_, 0);
lean_inc(v_val_1636_);
lean_dec_ref_known(v___x_1628_, 1);
v___x_1637_ = lean_string_utf8_extract_fast(v_source_1612_, v_val_1624_, v_val_1636_);
lean_dec(v_val_1636_);
lean_dec(v_val_1624_);
v___x_1638_ = lean_string_utf8_byte_size(v___x_1637_);
lean_inc_ref(v___x_1637_);
v___x_1639_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1637_);
lean_ctor_set(v___x_1639_, 1, v___x_1613_);
lean_ctor_set(v___x_1639_, 2, v___x_1638_);
v___x_1640_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_1641_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v___x_1642_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1637_, v___x_1639_, v___x_1638_, v___x_1640_, v___x_1641_);
lean_dec_ref_known(v___x_1639_, 3);
v___x_1643_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1644_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1643_, v___x_1642_);
v___x_1645_ = l_Lean_Fmt_Doc_unindented___override___redArg(v___x_1603_, v___x_1644_);
v___x_1646_ = l_Lean_Fmt_TaggedDoc_taggedNode___redArg(v___x_1645_, v_stx_1600_, v_a_1602_);
lean_dec(v_stx_1600_);
if (lean_ptr_tag(v___x_1646_) == 0)
{
if (v_isFallback_1599_ == 0)
{
return v___x_1646_;
}
else
{
lean_object* v_a_1647_; lean_object* v_a_1648_; lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1656_; 
v_a_1647_ = lean_ctor_get(v___x_1646_, 0);
v_a_1648_ = lean_ctor_get(v___x_1646_, 1);
v_isSharedCheck_1656_ = !lean_is_exclusive(v___x_1646_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1650_ = v___x_1646_;
v_isShared_1651_ = v_isSharedCheck_1656_;
goto v_resetjp_1649_;
}
else
{
lean_inc(v_a_1648_);
lean_inc(v_a_1647_);
lean_dec(v___x_1646_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1656_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v___x_1652_; lean_object* v___x_1654_; 
v___x_1652_ = l_Lean_Fmt_TaggedDoc_mkRawFallback(v_a_1647_);
if (v_isShared_1651_ == 0)
{
lean_ctor_set(v___x_1650_, 0, v___x_1652_);
v___x_1654_ = v___x_1650_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1655_; 
v_reuseFailAlloc_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1655_, 0, v___x_1652_);
lean_ctor_set(v_reuseFailAlloc_1655_, 1, v_a_1648_);
v___x_1654_ = v_reuseFailAlloc_1655_;
goto v_reusejp_1653_;
}
v_reusejp_1653_:
{
return v___x_1654_;
}
}
}
}
else
{
return v___x_1646_;
}
}
else
{
lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1633_; 
lean_dec(v_val_1624_);
v___x_1629_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__0));
v___x_1630_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__1));
v___x_1631_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1631_, 0, v_stx_1600_);
lean_ctor_set(v___x_1631_, 1, v___x_1629_);
lean_ctor_set(v___x_1631_, 2, v___x_1630_);
if (v_isShared_1627_ == 0)
{
lean_ctor_set_tag(v___x_1626_, 2);
lean_ctor_set(v___x_1626_, 0, v___x_1631_);
v___x_1633_ = v___x_1626_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v___x_1631_);
v___x_1633_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
lean_object* v___x_1634_; 
v___x_1634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1634_, 0, v___x_1633_);
lean_ctor_set(v___x_1634_, 1, v_a_1602_);
return v___x_1634_;
}
}
}
}
else
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1621_; 
lean_dec_ref_known(v___x_1615_, 3);
lean_dec(v_val_1608_);
v___x_1617_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__0));
v___x_1618_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__1));
v___x_1619_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1619_, 0, v_stx_1600_);
lean_ctor_set(v___x_1619_, 1, v___x_1617_);
lean_ctor_set(v___x_1619_, 2, v___x_1618_);
if (v_isShared_1611_ == 0)
{
lean_ctor_set_tag(v___x_1610_, 2);
lean_ctor_set(v___x_1610_, 0, v___x_1619_);
v___x_1621_ = v___x_1610_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v___x_1619_);
v___x_1621_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
lean_object* v___x_1622_; 
v___x_1622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1622_, 0, v___x_1621_);
lean_ctor_set(v___x_1622_, 1, v_a_1602_);
return v___x_1622_;
}
}
}
}
else
{
lean_object* v___x_1659_; lean_object* v___x_1660_; 
lean_dec(v___x_1606_);
lean_dec(v_val_1605_);
v___x_1659_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_1660_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_1659_, v_stx_1600_, v_a_1602_);
lean_dec(v_stx_1600_);
return v___x_1660_;
}
}
else
{
lean_object* v___x_1661_; lean_object* v___x_1662_; 
lean_dec(v___x_1604_);
v___x_1661_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_1662_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_1661_, v_stx_1600_, v_a_1602_);
lean_dec(v_stx_1600_);
return v___x_1662_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawAsInSource___boxed(lean_object* v_isFallback_1663_, lean_object* v_stx_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_){
_start:
{
uint8_t v_isFallback_boxed_1667_; lean_object* v_res_1668_; 
v_isFallback_boxed_1667_ = lean_unbox(v_isFallback_1663_);
v_res_1668_ = l_Lean_Fmt_fmtRawAsInSource(v_isFallback_boxed_1667_, v_stx_1664_, v_a_1665_, v_a_1666_);
lean_dec_ref(v_a_1665_);
return v_res_1668_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0(lean_object* v___x_1669_, lean_object* v___x_1670_, lean_object* v___x_1671_, lean_object* v_inst_1672_, lean_object* v_R_1673_, lean_object* v_a_1674_, lean_object* v_b_1675_){
_start:
{
lean_object* v___x_1676_; 
v___x_1676_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1669_, v___x_1670_, v___x_1671_, v_a_1674_, v_b_1675_);
return v___x_1676_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___boxed(lean_object* v___x_1677_, lean_object* v___x_1678_, lean_object* v___x_1679_, lean_object* v_inst_1680_, lean_object* v_R_1681_, lean_object* v_a_1682_, lean_object* v_b_1683_){
_start:
{
lean_object* v_res_1684_; 
v_res_1684_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0(v___x_1677_, v___x_1678_, v___x_1679_, v_inst_1680_, v_R_1681_, v_a_1682_, v_b_1683_);
lean_dec_ref(v___x_1678_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(lean_object* v_token_1685_){
_start:
{
lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v_lines_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; uint8_t v___x_1694_; 
v___x_1686_ = lean_unsigned_to_nat(0u);
v___x_1687_ = lean_string_utf8_byte_size(v_token_1685_);
lean_inc_ref(v_token_1685_);
v___x_1688_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1688_, 0, v_token_1685_);
lean_ctor_set(v___x_1688_, 1, v___x_1686_);
lean_ctor_set(v___x_1688_, 2, v___x_1687_);
v___x_1689_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_1690_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v_lines_1691_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v_token_1685_, v___x_1688_, v___x_1687_, v___x_1689_, v___x_1690_);
lean_dec_ref_known(v___x_1688_, 3);
v___x_1692_ = lean_array_get_size(v_lines_1691_);
v___x_1693_ = lean_unsigned_to_nat(1u);
v___x_1694_ = lean_nat_dec_eq(v___x_1692_, v___x_1693_);
if (v___x_1694_ == 0)
{
lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
v___x_1695_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1696_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1695_, v_lines_1691_);
v___x_1697_ = l_Lean_Fmt_Doc_unindented___override___redArg(v___x_1694_, v___x_1696_);
return v___x_1697_;
}
else
{
lean_object* v___x_1698_; lean_object* v___x_1699_; 
v___x_1698_ = lean_box(0);
v___x_1699_ = lean_array_get(v___x_1698_, v_lines_1691_, v___x_1686_);
lean_dec_ref(v_lines_1691_);
return v___x_1699_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(size_t v_sz_1700_, size_t v_i_1701_, lean_object* v_bs_1702_){
_start:
{
uint8_t v___x_1703_; 
v___x_1703_ = lean_usize_dec_lt(v_i_1701_, v_sz_1700_);
if (v___x_1703_ == 0)
{
return v_bs_1702_;
}
else
{
lean_object* v_v_1704_; lean_object* v___x_1705_; lean_object* v_bs_x27_1706_; lean_object* v___x_1707_; size_t v___x_1708_; size_t v___x_1709_; lean_object* v___x_1710_; 
v_v_1704_ = lean_array_uget(v_bs_1702_, v_i_1701_);
v___x_1705_ = lean_unsigned_to_nat(0u);
v_bs_x27_1706_ = lean_array_uset(v_bs_1702_, v_i_1701_, v___x_1705_);
v___x_1707_ = l_Lean_Fmt_Doc_text___override___redArg(v_v_1704_);
v___x_1708_ = ((size_t)1ULL);
v___x_1709_ = lean_usize_add(v_i_1701_, v___x_1708_);
v___x_1710_ = lean_array_uset(v_bs_x27_1706_, v_i_1701_, v___x_1707_);
v_i_1701_ = v___x_1709_;
v_bs_1702_ = v___x_1710_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2___boxed(lean_object* v_sz_1712_, lean_object* v_i_1713_, lean_object* v_bs_1714_){
_start:
{
size_t v_sz_boxed_1715_; size_t v_i_boxed_1716_; lean_object* v_res_1717_; 
v_sz_boxed_1715_ = lean_unbox_usize(v_sz_1712_);
lean_dec(v_sz_1712_);
v_i_boxed_1716_ = lean_unbox_usize(v_i_1713_);
lean_dec(v_i_1713_);
v_res_1717_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_boxed_1715_, v_i_boxed_1716_, v_bs_1714_);
return v_res_1717_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(lean_object* v_ctx_1718_, size_t v_sz_1719_, size_t v_i_1720_, lean_object* v_bs_1721_){
_start:
{
uint8_t v___x_1722_; 
v___x_1722_ = lean_usize_dec_lt(v_i_1720_, v_sz_1719_);
if (v___x_1722_ == 0)
{
lean_dec_ref(v_ctx_1718_);
return v_bs_1721_;
}
else
{
lean_object* v_v_1723_; lean_object* v_str_1724_; lean_object* v_startPos_1725_; lean_object* v_stopPos_1726_; lean_object* v_anchorColumnPos_1727_; lean_object* v___x_1728_; lean_object* v_bs_x27_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; size_t v___x_1732_; size_t v___x_1733_; lean_object* v___x_1734_; 
v_v_1723_ = lean_array_uget_borrowed(v_bs_1721_, v_i_1720_);
v_str_1724_ = lean_ctor_get(v_v_1723_, 0);
lean_inc_ref(v_str_1724_);
v_startPos_1725_ = lean_ctor_get(v_v_1723_, 1);
lean_inc(v_startPos_1725_);
v_stopPos_1726_ = lean_ctor_get(v_v_1723_, 2);
lean_inc(v_stopPos_1726_);
v_anchorColumnPos_1727_ = lean_ctor_get(v_ctx_1718_, 0);
v___x_1728_ = lean_unsigned_to_nat(0u);
v_bs_x27_1729_ = lean_array_uset(v_bs_1721_, v_i_1720_, v___x_1728_);
v___x_1730_ = lean_string_utf8_extract(v_str_1724_, v_startPos_1725_, v_stopPos_1726_);
lean_dec(v_stopPos_1726_);
lean_dec(v_startPos_1725_);
lean_dec_ref(v_str_1724_);
lean_inc(v_anchorColumnPos_1727_);
v___x_1731_ = l___private_Lean_Fmt_FmtM_Basic_0__String_deindent(v___x_1730_, v_anchorColumnPos_1727_);
v___x_1732_ = ((size_t)1ULL);
v___x_1733_ = lean_usize_add(v_i_1720_, v___x_1732_);
v___x_1734_ = lean_array_uset(v_bs_x27_1729_, v_i_1720_, v___x_1731_);
v_i_1720_ = v___x_1733_;
v_bs_1721_ = v___x_1734_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1___boxed(lean_object* v_ctx_1736_, lean_object* v_sz_1737_, lean_object* v_i_1738_, lean_object* v_bs_1739_){
_start:
{
size_t v_sz_boxed_1740_; size_t v_i_boxed_1741_; lean_object* v_res_1742_; 
v_sz_boxed_1740_ = lean_unbox_usize(v_sz_1737_);
lean_dec(v_sz_1737_);
v_i_boxed_1741_ = lean_unbox_usize(v_i_1738_);
lean_dec(v_i_1738_);
v_res_1742_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1736_, v_sz_boxed_1740_, v_i_boxed_1741_, v_bs_1739_);
return v_res_1742_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(lean_object* v_a_1743_, lean_object* v_b_1744_){
_start:
{
lean_object* v_array_1745_; lean_object* v_start_1746_; lean_object* v_stop_1747_; lean_object* v___x_1749_; uint8_t v_isShared_1750_; uint8_t v_isSharedCheck_1760_; 
v_array_1745_ = lean_ctor_get(v_a_1743_, 0);
v_start_1746_ = lean_ctor_get(v_a_1743_, 1);
v_stop_1747_ = lean_ctor_get(v_a_1743_, 2);
v_isSharedCheck_1760_ = !lean_is_exclusive(v_a_1743_);
if (v_isSharedCheck_1760_ == 0)
{
v___x_1749_ = v_a_1743_;
v_isShared_1750_ = v_isSharedCheck_1760_;
goto v_resetjp_1748_;
}
else
{
lean_inc(v_stop_1747_);
lean_inc(v_start_1746_);
lean_inc(v_array_1745_);
lean_dec(v_a_1743_);
v___x_1749_ = lean_box(0);
v_isShared_1750_ = v_isSharedCheck_1760_;
goto v_resetjp_1748_;
}
v_resetjp_1748_:
{
uint8_t v___x_1751_; 
v___x_1751_ = lean_nat_dec_lt(v_start_1746_, v_stop_1747_);
if (v___x_1751_ == 0)
{
lean_del_object(v___x_1749_);
lean_dec(v_stop_1747_);
lean_dec(v_start_1746_);
lean_dec_ref(v_array_1745_);
return v_b_1744_;
}
else
{
lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1755_; 
v___x_1752_ = lean_unsigned_to_nat(1u);
v___x_1753_ = lean_nat_add(v_start_1746_, v___x_1752_);
lean_inc_ref(v_array_1745_);
if (v_isShared_1750_ == 0)
{
lean_ctor_set(v___x_1749_, 1, v___x_1753_);
v___x_1755_ = v___x_1749_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1759_; 
v_reuseFailAlloc_1759_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1759_, 0, v_array_1745_);
lean_ctor_set(v_reuseFailAlloc_1759_, 1, v___x_1753_);
lean_ctor_set(v_reuseFailAlloc_1759_, 2, v_stop_1747_);
v___x_1755_ = v_reuseFailAlloc_1759_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
lean_object* v___x_1756_; lean_object* v___x_1757_; 
v___x_1756_ = lean_array_fget(v_array_1745_, v_start_1746_);
lean_dec(v_start_1746_);
lean_dec_ref(v_array_1745_);
v___x_1757_ = lean_array_push(v_b_1744_, v___x_1756_);
v_a_1743_ = v___x_1755_;
v_b_1744_ = v___x_1757_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg(lean_object* v_ctx_1765_, lean_object* v_trailing_1766_, lean_object* v_a_1767_){
_start:
{
lean_object* v_lastTokenTailPos_1768_; lean_object* v_startPos_1769_; uint8_t v___x_1770_; 
v_lastTokenTailPos_1768_ = lean_ctor_get(v_ctx_1765_, 2);
v_startPos_1769_ = lean_ctor_get(v_trailing_1766_, 1);
v___x_1770_ = lean_nat_dec_le(v_lastTokenTailPos_1768_, v_startPos_1769_);
if (v___x_1770_ == 0)
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v_lines_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v_str_1777_; lean_object* v_startPos_1778_; lean_object* v_stopPos_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; size_t v_sz_1788_; size_t v___x_1789_; lean_object* v___x_1790_; lean_object* v_newLines_1791_; size_t v_sz_1792_; lean_object* v_formatted_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1771_ = l_instInhabitedRaw__1;
v___x_1772_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
lean_inc_ref(v_trailing_1766_);
v___x_1773_ = l_Substring_Raw_splitOn(v_trailing_1766_, v___x_1772_);
v_lines_1774_ = lean_array_mk(v___x_1773_);
v___x_1775_ = lean_unsigned_to_nat(0u);
v___x_1776_ = lean_array_get_borrowed(v___x_1771_, v_lines_1774_, v___x_1775_);
v_str_1777_ = lean_ctor_get(v___x_1776_, 0);
v_startPos_1778_ = lean_ctor_get(v___x_1776_, 1);
v_stopPos_1779_ = lean_ctor_get(v___x_1776_, 2);
v___x_1780_ = lean_string_utf8_extract(v_str_1777_, v_startPos_1778_, v_stopPos_1779_);
v___x_1781_ = lean_unsigned_to_nat(1u);
v___x_1782_ = lean_mk_empty_array_with_capacity(v___x_1781_);
lean_inc_ref(v___x_1782_);
v___x_1783_ = lean_array_push(v___x_1782_, v___x_1780_);
v___x_1784_ = lean_array_get_size(v_lines_1774_);
v___x_1785_ = l_Array_toSubarray___redArg(v_lines_1774_, v___x_1781_, v___x_1784_);
v___x_1786_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__0));
v___x_1787_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(v___x_1785_, v___x_1786_);
v_sz_1788_ = lean_array_size(v___x_1787_);
v___x_1789_ = ((size_t)0ULL);
v___x_1790_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1765_, v_sz_1788_, v___x_1789_, v___x_1787_);
v_newLines_1791_ = l_Array_append___redArg(v___x_1783_, v___x_1790_);
lean_dec_ref(v___x_1790_);
v_sz_1792_ = lean_array_size(v_newLines_1791_);
v_formatted_1793_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_1792_, v___x_1789_, v_newLines_1791_);
v___x_1794_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1795_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1794_, v_formatted_1793_);
v___x_1796_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1795_);
v___x_1797_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(v_trailing_1766_);
lean_dec_ref(v_trailing_1766_);
v___x_1798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1798_, 0, v___x_1797_);
v___x_1799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1799_, 0, v___x_1796_);
lean_ctor_set(v___x_1799_, 1, v___x_1798_);
v___x_1800_ = lean_array_push(v___x_1782_, v___x_1799_);
v___x_1801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1800_);
lean_ctor_set(v___x_1801_, 1, v_a_1767_);
return v___x_1801_;
}
else
{
lean_object* v___x_1802_; lean_object* v___x_1803_; 
lean_dec_ref(v_trailing_1766_);
lean_dec_ref(v_ctx_1765_);
v___x_1802_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1));
v___x_1803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1802_);
lean_ctor_set(v___x_1803_, 1, v_a_1767_);
return v___x_1803_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing(lean_object* v_ctx_1804_, lean_object* v___trailingTk_1805_, lean_object* v_trailing_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_){
_start:
{
lean_object* v___x_1809_; 
v___x_1809_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg(v_ctx_1804_, v_trailing_1806_, v_a_1808_);
return v___x_1809_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___boxed(lean_object* v_ctx_1810_, lean_object* v___trailingTk_1811_, lean_object* v_trailing_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_){
_start:
{
lean_object* v_res_1815_; 
v_res_1815_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing(v_ctx_1810_, v___trailingTk_1811_, v_trailing_1812_, v_a_1813_, v_a_1814_);
lean_dec_ref(v_a_1813_);
lean_dec(v___trailingTk_1811_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0(lean_object* v_inst_1816_, lean_object* v_R_1817_, lean_object* v_a_1818_, lean_object* v_b_1819_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(v_a_1818_, v_b_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___redArg(lean_object* v_ctx_1821_, lean_object* v_leading_1822_, lean_object* v_a_1823_){
_start:
{
lean_object* v_stopPos_1824_; lean_object* v_firstTokenPos_1825_; uint8_t v___x_1826_; 
v_stopPos_1824_ = lean_ctor_get(v_leading_1822_, 2);
v_firstTokenPos_1825_ = lean_ctor_get(v_ctx_1821_, 1);
v___x_1826_ = lean_nat_dec_le(v_stopPos_1824_, v_firstTokenPos_1825_);
if (v___x_1826_ == 0)
{
lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v_lines_1829_; size_t v_sz_1830_; size_t v___x_1831_; lean_object* v_newLines_1832_; size_t v_sz_1833_; lean_object* v_formatted_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1827_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
lean_inc_ref(v_leading_1822_);
v___x_1828_ = l_Substring_Raw_splitOn(v_leading_1822_, v___x_1827_);
v_lines_1829_ = lean_array_mk(v___x_1828_);
v_sz_1830_ = lean_array_size(v_lines_1829_);
v___x_1831_ = ((size_t)0ULL);
v_newLines_1832_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1821_, v_sz_1830_, v___x_1831_, v_lines_1829_);
v_sz_1833_ = lean_array_size(v_newLines_1832_);
v_formatted_1834_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_1833_, v___x_1831_, v_newLines_1832_);
v___x_1835_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1836_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1835_, v_formatted_1834_);
v___x_1837_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1836_);
v___x_1838_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(v_leading_1822_);
lean_dec_ref(v_leading_1822_);
v___x_1839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1839_, 0, v___x_1838_);
v___x_1840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1837_);
lean_ctor_set(v___x_1840_, 1, v___x_1839_);
v___x_1841_ = lean_unsigned_to_nat(1u);
v___x_1842_ = lean_mk_empty_array_with_capacity(v___x_1841_);
v___x_1843_ = lean_array_push(v___x_1842_, v___x_1840_);
v___x_1844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1843_);
lean_ctor_set(v___x_1844_, 1, v_a_1823_);
return v___x_1844_;
}
else
{
lean_object* v___x_1845_; lean_object* v___x_1846_; 
lean_dec_ref(v_leading_1822_);
lean_dec_ref(v_ctx_1821_);
v___x_1845_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1));
v___x_1846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1846_, 0, v___x_1845_);
lean_ctor_set(v___x_1846_, 1, v_a_1823_);
return v___x_1846_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading(lean_object* v_ctx_1847_, lean_object* v___leadingTk_1848_, lean_object* v_leading_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_){
_start:
{
lean_object* v___x_1852_; 
v___x_1852_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___redArg(v_ctx_1847_, v_leading_1849_, v_a_1851_);
return v___x_1852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___boxed(lean_object* v_ctx_1853_, lean_object* v___leadingTk_1854_, lean_object* v_leading_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_){
_start:
{
lean_object* v_res_1858_; 
v_res_1858_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading(v_ctx_1853_, v___leadingTk_1854_, v_leading_1855_, v_a_1856_, v_a_1857_);
lean_dec_ref(v_a_1856_);
lean_dec(v___leadingTk_1854_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(lean_object* v_stx_1859_, lean_object* v_token_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v___x_1864_; lean_object* v___x_1865_; 
lean_inc_ref(v_a_1861_);
v___x_1864_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___boxed), 5, 1);
lean_closure_set(v___x_1864_, 0, v_a_1861_);
lean_inc(v_stx_1859_);
v___x_1865_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_1859_, v___x_1864_, v_a_1862_, v_a_1863_);
if (lean_ptr_tag(v___x_1865_) == 0)
{
lean_object* v_a_1866_; lean_object* v_a_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; 
v_a_1866_ = lean_ctor_get(v___x_1865_, 0);
lean_inc(v_a_1866_);
v_a_1867_ = lean_ctor_get(v___x_1865_, 1);
lean_inc(v_a_1867_);
lean_dec_ref_known(v___x_1865_, 2);
lean_inc_ref(v_a_1861_);
v___x_1868_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___boxed), 5, 1);
lean_closure_set(v___x_1868_, 0, v_a_1861_);
lean_inc(v_stx_1859_);
v___x_1869_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_1859_, v___x_1868_, v_a_1862_, v_a_1867_);
if (lean_ptr_tag(v___x_1869_) == 0)
{
lean_object* v_a_1870_; lean_object* v_a_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v_a_1870_ = lean_ctor_get(v___x_1869_, 0);
lean_inc(v_a_1870_);
v_a_1871_ = lean_ctor_get(v___x_1869_, 1);
lean_inc(v_a_1871_);
lean_dec_ref_known(v___x_1869_, 2);
v___x_1872_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(v_token_1860_);
v___x_1873_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_1872_, v_stx_1859_, v_a_1871_);
lean_dec(v_stx_1859_);
if (lean_ptr_tag(v___x_1873_) == 0)
{
lean_object* v_a_1874_; lean_object* v_a_1875_; lean_object* v___x_1877_; uint8_t v_isShared_1878_; uint8_t v_isSharedCheck_1916_; 
v_a_1874_ = lean_ctor_get(v___x_1873_, 0);
v_a_1875_ = lean_ctor_get(v___x_1873_, 1);
v_isSharedCheck_1916_ = !lean_is_exclusive(v___x_1873_);
if (v_isSharedCheck_1916_ == 0)
{
v___x_1877_ = v___x_1873_;
v_isShared_1878_ = v_isSharedCheck_1916_;
goto v_resetjp_1876_;
}
else
{
lean_inc(v_a_1875_);
lean_inc(v_a_1874_);
lean_dec(v___x_1873_);
v___x_1877_ = lean_box(0);
v_isShared_1878_ = v_isSharedCheck_1916_;
goto v_resetjp_1876_;
}
v_resetjp_1876_:
{
lean_object* v___y_1880_; uint8_t v___x_1906_; 
v___x_1906_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1866_);
if (v___x_1906_ == 0)
{
uint8_t v___x_1907_; 
v___x_1907_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1874_);
if (v___x_1907_ == 0)
{
lean_object* v_doc_1908_; lean_object* v_doc_1909_; uint8_t v___x_1910_; 
v_doc_1908_ = lean_ctor_get(v_a_1866_, 0);
lean_inc(v_doc_1908_);
lean_dec(v_a_1866_);
v_doc_1909_ = lean_ctor_get(v_a_1874_, 0);
lean_inc(v_doc_1909_);
lean_dec(v_a_1874_);
v___x_1910_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1908_);
if (v___x_1910_ == 0)
{
uint8_t v___x_1911_; 
v___x_1911_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1909_);
if (v___x_1911_ == 0)
{
lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1912_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1908_, v_doc_1909_);
v___x_1913_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1912_);
v___y_1880_ = v___x_1913_;
goto v___jp_1879_;
}
else
{
lean_object* v___x_1914_; 
lean_dec(v_doc_1909_);
v___x_1914_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1908_);
v___y_1880_ = v___x_1914_;
goto v___jp_1879_;
}
}
else
{
lean_object* v___x_1915_; 
lean_dec(v_doc_1908_);
v___x_1915_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1909_);
v___y_1880_ = v___x_1915_;
goto v___jp_1879_;
}
}
else
{
lean_dec(v_a_1874_);
v___y_1880_ = v_a_1866_;
goto v___jp_1879_;
}
}
else
{
lean_dec(v_a_1866_);
v___y_1880_ = v_a_1874_;
goto v___jp_1879_;
}
v___jp_1879_:
{
uint8_t v___x_1881_; 
v___x_1881_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_1880_);
if (v___x_1881_ == 0)
{
uint8_t v___x_1882_; 
v___x_1882_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1870_);
if (v___x_1882_ == 0)
{
lean_object* v_doc_1883_; lean_object* v_doc_1884_; uint8_t v___x_1885_; 
v_doc_1883_ = lean_ctor_get(v___y_1880_, 0);
lean_inc(v_doc_1883_);
lean_dec_ref(v___y_1880_);
v_doc_1884_ = lean_ctor_get(v_a_1870_, 0);
lean_inc(v_doc_1884_);
lean_dec(v_a_1870_);
v___x_1885_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1883_);
if (v___x_1885_ == 0)
{
uint8_t v___x_1886_; 
v___x_1886_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1884_);
if (v___x_1886_ == 0)
{
lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1890_; 
v___x_1887_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1883_, v_doc_1884_);
v___x_1888_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1887_);
if (v_isShared_1878_ == 0)
{
lean_ctor_set(v___x_1877_, 0, v___x_1888_);
v___x_1890_ = v___x_1877_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v___x_1888_);
lean_ctor_set(v_reuseFailAlloc_1891_, 1, v_a_1875_);
v___x_1890_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
return v___x_1890_;
}
}
else
{
lean_object* v___x_1892_; lean_object* v___x_1894_; 
lean_dec(v_doc_1884_);
v___x_1892_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1883_);
if (v_isShared_1878_ == 0)
{
lean_ctor_set(v___x_1877_, 0, v___x_1892_);
v___x_1894_ = v___x_1877_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v___x_1892_);
lean_ctor_set(v_reuseFailAlloc_1895_, 1, v_a_1875_);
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
lean_object* v___x_1896_; lean_object* v___x_1898_; 
lean_dec(v_doc_1883_);
v___x_1896_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1884_);
if (v_isShared_1878_ == 0)
{
lean_ctor_set(v___x_1877_, 0, v___x_1896_);
v___x_1898_ = v___x_1877_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v___x_1896_);
lean_ctor_set(v_reuseFailAlloc_1899_, 1, v_a_1875_);
v___x_1898_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
return v___x_1898_;
}
}
}
else
{
lean_object* v___x_1901_; 
lean_dec(v_a_1870_);
if (v_isShared_1878_ == 0)
{
lean_ctor_set(v___x_1877_, 0, v___y_1880_);
v___x_1901_ = v___x_1877_;
goto v_reusejp_1900_;
}
else
{
lean_object* v_reuseFailAlloc_1902_; 
v_reuseFailAlloc_1902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1902_, 0, v___y_1880_);
lean_ctor_set(v_reuseFailAlloc_1902_, 1, v_a_1875_);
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
lean_object* v___x_1904_; 
lean_dec_ref(v___y_1880_);
if (v_isShared_1878_ == 0)
{
lean_ctor_set(v___x_1877_, 0, v_a_1870_);
v___x_1904_ = v___x_1877_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1905_; 
v_reuseFailAlloc_1905_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1905_, 0, v_a_1870_);
lean_ctor_set(v_reuseFailAlloc_1905_, 1, v_a_1875_);
v___x_1904_ = v_reuseFailAlloc_1905_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
return v___x_1904_;
}
}
}
}
}
else
{
lean_dec(v_a_1870_);
lean_dec(v_a_1866_);
return v___x_1873_;
}
}
else
{
lean_dec(v_a_1866_);
lean_dec_ref(v_token_1860_);
lean_dec(v_stx_1859_);
return v___x_1869_;
}
}
else
{
lean_dec_ref(v_token_1860_);
lean_dec(v_stx_1859_);
return v___x_1865_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken___boxed(lean_object* v_stx_1917_, lean_object* v_token_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_){
_start:
{
lean_object* v_res_1922_; 
v_res_1922_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1917_, v_token_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
lean_dec_ref(v_a_1920_);
lean_dec_ref(v_a_1919_);
return v_res_1922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(lean_object* v_stx_1926_, uint8_t v_isRoot_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_){
_start:
{
switch(lean_obj_tag(v_stx_1926_))
{
case 0:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___x_1931_ = l_Lean_Fmt_TaggedDoc_failure;
v___x_1932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
lean_ctor_set(v___x_1932_, 1, v_a_1930_);
return v___x_1932_;
}
case 1:
{
lean_object* v_kind_1933_; lean_object* v_args_1934_; lean_object* v___y_1936_; lean_object* v___y_1937_; lean_object* v___y_1938_; lean_object* v___x_1982_; uint8_t v___x_1983_; 
v_kind_1933_ = lean_ctor_get(v_stx_1926_, 1);
v_args_1934_ = lean_ctor_get(v_stx_1926_, 2);
v___x_1982_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_1983_ = lean_name_eq(v_kind_1933_, v___x_1982_);
if (v___x_1983_ == 0)
{
v___y_1936_ = v_a_1928_;
v___y_1937_ = v_a_1929_;
v___y_1938_ = v_a_1930_;
goto v___jp_1935_;
}
else
{
lean_object* v___x_1984_; lean_object* v___x_1985_; uint8_t v___x_1986_; 
v___x_1984_ = lean_unsigned_to_nat(0u);
v___x_1985_ = lean_array_get_size(v_args_1934_);
v___x_1986_ = lean_nat_dec_lt(v___x_1984_, v___x_1985_);
if (v___x_1986_ == 0)
{
v___y_1936_ = v_a_1928_;
v___y_1937_ = v_a_1929_;
v___y_1938_ = v_a_1930_;
goto v___jp_1935_;
}
else
{
lean_object* v___x_1987_; 
lean_inc_ref(v_args_1934_);
lean_dec_ref_known(v_stx_1926_, 3);
v___x_1987_ = lean_array_fget(v_args_1934_, v___x_1984_);
lean_dec_ref(v_args_1934_);
v_stx_1926_ = v___x_1987_;
goto _start;
}
}
v___jp_1935_:
{
size_t v_sz_1939_; size_t v___x_1940_; lean_object* v___x_1941_; 
v_sz_1939_ = lean_array_size(v_args_1934_);
v___x_1940_ = ((size_t)0ULL);
lean_inc_ref(v_args_1934_);
v___x_1941_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(v_sz_1939_, v___x_1940_, v_args_1934_, v___y_1936_, v___y_1937_, v___y_1938_);
if (lean_ptr_tag(v___x_1941_) == 0)
{
lean_object* v_a_1942_; lean_object* v_a_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1972_; 
v_a_1942_ = lean_ctor_get(v___x_1941_, 0);
v_a_1943_ = lean_ctor_get(v___x_1941_, 1);
v_isSharedCheck_1972_ = !lean_is_exclusive(v___x_1941_);
if (v_isSharedCheck_1972_ == 0)
{
v___x_1945_ = v___x_1941_;
v_isShared_1946_ = v_isSharedCheck_1972_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_a_1943_);
lean_inc(v_a_1942_);
lean_dec(v___x_1941_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1972_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
lean_object* v___x_1947_; 
v___x_1947_ = l_Lean_Fmt_TaggedDoc_join(v_a_1942_);
if (v_isRoot_1927_ == 0)
{
lean_object* v_doc_1948_; lean_object* v_metaData_1949_; lean_object* v___x_1950_; 
lean_del_object(v___x_1945_);
v_doc_1948_ = lean_ctor_get(v___x_1947_, 0);
lean_inc(v_doc_1948_);
v_metaData_1949_ = lean_ctor_get(v___x_1947_, 1);
lean_inc(v_metaData_1949_);
lean_dec_ref(v___x_1947_);
v___x_1950_ = l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(v_doc_1948_, v_stx_1926_, v_a_1943_);
lean_dec_ref_known(v_stx_1926_, 3);
if (lean_ptr_tag(v___x_1950_) == 0)
{
lean_object* v_a_1951_; lean_object* v_a_1952_; lean_object* v___x_1954_; uint8_t v_isShared_1955_; uint8_t v_isSharedCheck_1968_; 
v_a_1951_ = lean_ctor_get(v___x_1950_, 0);
v_a_1952_ = lean_ctor_get(v___x_1950_, 1);
v_isSharedCheck_1968_ = !lean_is_exclusive(v___x_1950_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1954_ = v___x_1950_;
v_isShared_1955_ = v_isSharedCheck_1968_;
goto v_resetjp_1953_;
}
else
{
lean_inc(v_a_1952_);
lean_inc(v_a_1951_);
lean_dec(v___x_1950_);
v___x_1954_ = lean_box(0);
v_isShared_1955_ = v_isSharedCheck_1968_;
goto v_resetjp_1953_;
}
v_resetjp_1953_:
{
lean_object* v_doc_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1966_; 
v_doc_1956_ = lean_ctor_get(v_a_1951_, 0);
v_isSharedCheck_1966_ = !lean_is_exclusive(v_a_1951_);
if (v_isSharedCheck_1966_ == 0)
{
lean_object* v_unused_1967_; 
v_unused_1967_ = lean_ctor_get(v_a_1951_, 1);
lean_dec(v_unused_1967_);
v___x_1958_ = v_a_1951_;
v_isShared_1959_ = v_isSharedCheck_1966_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_doc_1956_);
lean_dec(v_a_1951_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1966_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v___x_1961_; 
if (v_isShared_1959_ == 0)
{
lean_ctor_set(v___x_1958_, 1, v_metaData_1949_);
v___x_1961_ = v___x_1958_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1965_; 
v_reuseFailAlloc_1965_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1965_, 0, v_doc_1956_);
lean_ctor_set(v_reuseFailAlloc_1965_, 1, v_metaData_1949_);
v___x_1961_ = v_reuseFailAlloc_1965_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
lean_object* v___x_1963_; 
if (v_isShared_1955_ == 0)
{
lean_ctor_set(v___x_1954_, 0, v___x_1961_);
v___x_1963_ = v___x_1954_;
goto v_reusejp_1962_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v___x_1961_);
lean_ctor_set(v_reuseFailAlloc_1964_, 1, v_a_1952_);
v___x_1963_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1962_;
}
v_reusejp_1962_:
{
return v___x_1963_;
}
}
}
}
}
else
{
lean_dec(v_metaData_1949_);
return v___x_1950_;
}
}
else
{
lean_object* v___x_1970_; 
lean_dec_ref_known(v_stx_1926_, 3);
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 0, v___x_1947_);
v___x_1970_ = v___x_1945_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v___x_1947_);
lean_ctor_set(v_reuseFailAlloc_1971_, 1, v_a_1943_);
v___x_1970_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
return v___x_1970_;
}
}
}
}
else
{
lean_object* v_a_1973_; lean_object* v_a_1974_; lean_object* v___x_1976_; uint8_t v_isShared_1977_; uint8_t v_isSharedCheck_1981_; 
lean_dec_ref_known(v_stx_1926_, 3);
v_a_1973_ = lean_ctor_get(v___x_1941_, 0);
v_a_1974_ = lean_ctor_get(v___x_1941_, 1);
v_isSharedCheck_1981_ = !lean_is_exclusive(v___x_1941_);
if (v_isSharedCheck_1981_ == 0)
{
v___x_1976_ = v___x_1941_;
v_isShared_1977_ = v_isSharedCheck_1981_;
goto v_resetjp_1975_;
}
else
{
lean_inc(v_a_1974_);
lean_inc(v_a_1973_);
lean_dec(v___x_1941_);
v___x_1976_ = lean_box(0);
v_isShared_1977_ = v_isSharedCheck_1981_;
goto v_resetjp_1975_;
}
v_resetjp_1975_:
{
lean_object* v___x_1979_; 
if (v_isShared_1977_ == 0)
{
v___x_1979_ = v___x_1976_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v_a_1973_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v_a_1974_);
v___x_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
return v___x_1979_;
}
}
}
}
}
case 2:
{
lean_object* v_val_1989_; lean_object* v___x_1990_; 
v_val_1989_ = lean_ctor_get(v_stx_1926_, 1);
lean_inc_ref(v_val_1989_);
v___x_1990_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1926_, v_val_1989_, v_a_1928_, v_a_1929_, v_a_1930_);
return v___x_1990_;
}
case 3:
{
lean_object* v_rawVal_1991_; lean_object* v_str_1992_; lean_object* v_startPos_1993_; lean_object* v_stopPos_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; 
v_rawVal_1991_ = lean_ctor_get(v_stx_1926_, 1);
v_str_1992_ = lean_ctor_get(v_rawVal_1991_, 0);
v_startPos_1993_ = lean_ctor_get(v_rawVal_1991_, 1);
v_stopPos_1994_ = lean_ctor_get(v_rawVal_1991_, 2);
v___x_1995_ = lean_string_utf8_extract(v_str_1992_, v_startPos_1993_, v_stopPos_1994_);
v___x_1996_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1926_, v___x_1995_, v_a_1928_, v_a_1929_, v_a_1930_);
return v___x_1996_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(size_t v_sz_1997_, size_t v_i_1998_, lean_object* v_bs_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_){
_start:
{
uint8_t v___x_2003_; 
v___x_2003_ = lean_usize_dec_lt(v_i_1998_, v_sz_1997_);
if (v___x_2003_ == 0)
{
lean_object* v___x_2004_; 
v___x_2004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2004_, 0, v_bs_1999_);
lean_ctor_set(v___x_2004_, 1, v___y_2002_);
return v___x_2004_;
}
else
{
lean_object* v_v_2005_; uint8_t v___x_2006_; lean_object* v___x_2007_; 
v_v_2005_ = lean_array_uget_borrowed(v_bs_1999_, v_i_1998_);
v___x_2006_ = 0;
lean_inc(v_v_2005_);
v___x_2007_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_v_2005_, v___x_2006_, v___y_2000_, v___y_2001_, v___y_2002_);
if (lean_ptr_tag(v___x_2007_) == 0)
{
lean_object* v_a_2008_; lean_object* v_a_2009_; lean_object* v___x_2010_; lean_object* v_bs_x27_2011_; size_t v___x_2012_; size_t v___x_2013_; lean_object* v___x_2014_; 
v_a_2008_ = lean_ctor_get(v___x_2007_, 0);
lean_inc(v_a_2008_);
v_a_2009_ = lean_ctor_get(v___x_2007_, 1);
lean_inc(v_a_2009_);
lean_dec_ref_known(v___x_2007_, 2);
v___x_2010_ = lean_unsigned_to_nat(0u);
v_bs_x27_2011_ = lean_array_uset(v_bs_1999_, v_i_1998_, v___x_2010_);
v___x_2012_ = ((size_t)1ULL);
v___x_2013_ = lean_usize_add(v_i_1998_, v___x_2012_);
v___x_2014_ = lean_array_uset(v_bs_x27_2011_, v_i_1998_, v_a_2008_);
v_i_1998_ = v___x_2013_;
v_bs_1999_ = v___x_2014_;
v___y_2002_ = v_a_2009_;
goto _start;
}
else
{
lean_object* v_a_2016_; lean_object* v_a_2017_; lean_object* v___x_2019_; uint8_t v_isShared_2020_; uint8_t v_isSharedCheck_2024_; 
lean_dec_ref(v_bs_1999_);
v_a_2016_ = lean_ctor_get(v___x_2007_, 0);
v_a_2017_ = lean_ctor_get(v___x_2007_, 1);
v_isSharedCheck_2024_ = !lean_is_exclusive(v___x_2007_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2019_ = v___x_2007_;
v_isShared_2020_ = v_isSharedCheck_2024_;
goto v_resetjp_2018_;
}
else
{
lean_inc(v_a_2017_);
lean_inc(v_a_2016_);
lean_dec(v___x_2007_);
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
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0___boxed(lean_object* v_sz_2025_, lean_object* v_i_2026_, lean_object* v_bs_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_){
_start:
{
size_t v_sz_boxed_2031_; size_t v_i_boxed_2032_; lean_object* v_res_2033_; 
v_sz_boxed_2031_ = lean_unbox_usize(v_sz_2025_);
lean_dec(v_sz_2025_);
v_i_boxed_2032_ = lean_unbox_usize(v_i_2026_);
lean_dec(v_i_2026_);
v_res_2033_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(v_sz_boxed_2031_, v_i_boxed_2032_, v_bs_2027_, v___y_2028_, v___y_2029_, v___y_2030_);
lean_dec_ref(v___y_2029_);
lean_dec_ref(v___y_2028_);
return v_res_2033_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___boxed(lean_object* v_stx_2034_, lean_object* v_isRoot_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_){
_start:
{
uint8_t v_isRoot_boxed_2039_; lean_object* v_res_2040_; 
v_isRoot_boxed_2039_ = lean_unbox(v_isRoot_2035_);
v_res_2040_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_stx_2034_, v_isRoot_boxed_2039_, v_a_2036_, v_a_2037_, v_a_2038_);
lean_dec_ref(v_a_2037_);
lean_dec_ref(v_a_2036_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(lean_object* v_stx_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_){
_start:
{
uint8_t v___x_2044_; lean_object* v___x_2045_; 
v___x_2044_ = 0;
v___x_2045_ = l_Lean_Syntax_getPos_x3f(v_stx_2041_, v___x_2044_);
if (lean_obj_tag(v___x_2045_) == 1)
{
lean_object* v_val_2046_; lean_object* v___x_2047_; 
v_val_2046_ = lean_ctor_get(v___x_2045_, 0);
lean_inc(v_val_2046_);
lean_dec_ref_known(v___x_2045_, 1);
v___x_2047_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2041_, v___x_2044_);
if (lean_obj_tag(v___x_2047_) == 1)
{
lean_object* v_val_2048_; lean_object* v___x_2049_; 
v_val_2048_ = lean_ctor_get(v___x_2047_, 0);
lean_inc(v_val_2048_);
lean_dec_ref_known(v___x_2047_, 1);
v___x_2049_ = l_Lean_Fmt_getLineInfos(v_val_2046_, v_val_2048_, v_a_2042_, v_a_2043_);
if (lean_ptr_tag(v___x_2049_) == 0)
{
lean_object* v_a_2050_; lean_object* v_a_2051_; lean_object* v___x_2053_; uint8_t v_isShared_2054_; uint8_t v_isSharedCheck_2062_; 
v_a_2050_ = lean_ctor_get(v___x_2049_, 0);
v_a_2051_ = lean_ctor_get(v___x_2049_, 1);
v_isSharedCheck_2062_ = !lean_is_exclusive(v___x_2049_);
if (v_isSharedCheck_2062_ == 0)
{
v___x_2053_ = v___x_2049_;
v_isShared_2054_ = v_isSharedCheck_2062_;
goto v_resetjp_2052_;
}
else
{
lean_inc(v_a_2051_);
lean_inc(v_a_2050_);
lean_dec(v___x_2049_);
v___x_2053_ = lean_box(0);
v_isShared_2054_ = v_isSharedCheck_2062_;
goto v_resetjp_2052_;
}
v_resetjp_2052_:
{
lean_object* v___x_2055_; lean_object* v___x_2056_; uint8_t v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2060_; 
v___x_2055_ = lean_unsigned_to_nat(1u);
v___x_2056_ = lean_array_get_size(v_a_2050_);
lean_dec(v_a_2050_);
v___x_2057_ = lean_nat_dec_lt(v___x_2055_, v___x_2056_);
v___x_2058_ = lean_box(v___x_2057_);
if (v_isShared_2054_ == 0)
{
lean_ctor_set(v___x_2053_, 0, v___x_2058_);
v___x_2060_ = v___x_2053_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v___x_2058_);
lean_ctor_set(v_reuseFailAlloc_2061_, 1, v_a_2051_);
v___x_2060_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
return v___x_2060_;
}
}
}
else
{
lean_object* v_a_2063_; lean_object* v_a_2064_; lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2071_; 
v_a_2063_ = lean_ctor_get(v___x_2049_, 0);
v_a_2064_ = lean_ctor_get(v___x_2049_, 1);
v_isSharedCheck_2071_ = !lean_is_exclusive(v___x_2049_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2066_ = v___x_2049_;
v_isShared_2067_ = v_isSharedCheck_2071_;
goto v_resetjp_2065_;
}
else
{
lean_inc(v_a_2064_);
lean_inc(v_a_2063_);
lean_dec(v___x_2049_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2071_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v___x_2069_; 
if (v_isShared_2067_ == 0)
{
v___x_2069_ = v___x_2066_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v_a_2063_);
lean_ctor_set(v_reuseFailAlloc_2070_, 1, v_a_2064_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
}
else
{
lean_object* v___x_2072_; lean_object* v___x_2073_; 
lean_dec(v___x_2047_);
lean_dec(v_val_2046_);
v___x_2072_ = lean_box(v___x_2044_);
v___x_2073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2073_, 0, v___x_2072_);
lean_ctor_set(v___x_2073_, 1, v_a_2043_);
return v___x_2073_;
}
}
else
{
lean_object* v___x_2074_; lean_object* v___x_2075_; 
lean_dec(v___x_2045_);
v___x_2074_ = lean_box(v___x_2044_);
v___x_2075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2074_);
lean_ctor_set(v___x_2075_, 1, v_a_2043_);
return v___x_2075_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline___boxed(lean_object* v_stx_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_){
_start:
{
lean_object* v_res_2079_; 
v_res_2079_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(v_stx_2076_, v_a_2077_, v_a_2078_);
lean_dec_ref(v_a_2077_);
lean_dec(v_stx_2076_);
return v_res_2079_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_fmtRaw_spec__4(lean_object* v_msg_2080_){
_start:
{
lean_object* v___x_2081_; lean_object* v___x_2082_; 
v___x_2081_ = lean_unsigned_to_nat(0u);
v___x_2082_ = lean_panic_fn_borrowed(v___x_2081_, v_msg_2080_);
return v___x_2082_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(lean_object* v_x2_2083_, lean_object* v_as_2084_, size_t v_i_2085_, size_t v_stop_2086_){
_start:
{
uint8_t v___x_2087_; 
v___x_2087_ = lean_usize_dec_eq(v_i_2085_, v_stop_2086_);
if (v___x_2087_ == 0)
{
lean_object* v_startPos_2088_; lean_object* v___x_2089_; lean_object* v_start_2090_; uint8_t v___x_2091_; 
v_startPos_2088_ = lean_ctor_get(v_x2_2083_, 4);
v___x_2089_ = lean_array_uget_borrowed(v_as_2084_, v_i_2085_);
v_start_2090_ = lean_ctor_get(v___x_2089_, 0);
v___x_2091_ = lean_nat_dec_le(v_startPos_2088_, v_start_2090_);
if (v___x_2091_ == 0)
{
uint8_t v___x_2092_; 
v___x_2092_ = 1;
return v___x_2092_;
}
else
{
size_t v___x_2093_; size_t v___x_2094_; 
v___x_2093_ = ((size_t)1ULL);
v___x_2094_ = lean_usize_add(v_i_2085_, v___x_2093_);
v_i_2085_ = v___x_2094_;
goto _start;
}
}
else
{
uint8_t v___x_2096_; 
v___x_2096_ = 0;
return v___x_2096_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0___boxed(lean_object* v_x2_2097_, lean_object* v_as_2098_, lean_object* v_i_2099_, lean_object* v_stop_2100_){
_start:
{
size_t v_i_boxed_2101_; size_t v_stop_boxed_2102_; uint8_t v_res_2103_; lean_object* v_r_2104_; 
v_i_boxed_2101_ = lean_unbox_usize(v_i_2099_);
lean_dec(v_i_2099_);
v_stop_boxed_2102_ = lean_unbox_usize(v_stop_2100_);
lean_dec(v_stop_2100_);
v_res_2103_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(v_x2_2097_, v_as_2098_, v_i_boxed_2101_, v_stop_boxed_2102_);
lean_dec_ref(v_as_2098_);
lean_dec_ref(v_x2_2097_);
v_r_2104_ = lean_box(v_res_2103_);
return v_r_2104_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(lean_object* v_as_2105_, size_t v_i_2106_, size_t v_stop_2107_, lean_object* v_b_2108_){
_start:
{
lean_object* v___y_2110_; uint8_t v___x_2114_; 
v___x_2114_ = lean_usize_dec_eq(v_i_2106_, v_stop_2107_);
if (v___x_2114_ == 0)
{
lean_object* v___x_2115_; lean_object* v_length_2116_; lean_object* v_indentation_2117_; lean_object* v_tokenRanges_2118_; lean_object* v___x_2122_; lean_object* v___x_2123_; uint8_t v___x_2124_; 
v___x_2115_ = lean_array_uget_borrowed(v_as_2105_, v_i_2106_);
v_length_2116_ = lean_ctor_get(v___x_2115_, 0);
v_indentation_2117_ = lean_ctor_get(v___x_2115_, 1);
v_tokenRanges_2118_ = lean_ctor_get(v___x_2115_, 3);
v___x_2122_ = lean_unsigned_to_nat(0u);
v___x_2123_ = lean_array_get_size(v_tokenRanges_2118_);
v___x_2124_ = lean_nat_dec_lt(v___x_2122_, v___x_2123_);
if (v___x_2124_ == 0)
{
goto v___jp_2119_;
}
else
{
if (v___x_2124_ == 0)
{
goto v___jp_2119_;
}
else
{
size_t v___x_2125_; size_t v___x_2126_; uint8_t v___x_2127_; 
v___x_2125_ = ((size_t)0ULL);
v___x_2126_ = lean_usize_of_nat(v___x_2123_);
v___x_2127_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(v___x_2115_, v_tokenRanges_2118_, v___x_2125_, v___x_2126_);
if (v___x_2127_ == 0)
{
goto v___jp_2119_;
}
else
{
v___y_2110_ = v_b_2108_;
goto v___jp_2109_;
}
}
}
v___jp_2119_:
{
uint8_t v___x_2120_; 
v___x_2120_ = lean_nat_dec_lt(v_indentation_2117_, v_length_2116_);
if (v___x_2120_ == 0)
{
v___y_2110_ = v_b_2108_;
goto v___jp_2109_;
}
else
{
lean_object* v___x_2121_; 
lean_inc(v___x_2115_);
v___x_2121_ = lean_array_push(v_b_2108_, v___x_2115_);
v___y_2110_ = v___x_2121_;
goto v___jp_2109_;
}
}
}
else
{
return v_b_2108_;
}
v___jp_2109_:
{
size_t v___x_2111_; size_t v___x_2112_; 
v___x_2111_ = ((size_t)1ULL);
v___x_2112_ = lean_usize_add(v_i_2106_, v___x_2111_);
v_i_2106_ = v___x_2112_;
v_b_2108_ = v___y_2110_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5___boxed(lean_object* v_as_2128_, lean_object* v_i_2129_, lean_object* v_stop_2130_, lean_object* v_b_2131_){
_start:
{
size_t v_i_boxed_2132_; size_t v_stop_boxed_2133_; lean_object* v_res_2134_; 
v_i_boxed_2132_ = lean_unbox_usize(v_i_2129_);
lean_dec(v_i_2129_);
v_stop_boxed_2133_ = lean_unbox_usize(v_stop_2130_);
lean_dec(v_stop_2130_);
v_res_2134_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(v_as_2128_, v_i_boxed_2132_, v_stop_boxed_2133_, v_b_2131_);
lean_dec_ref(v_as_2128_);
return v_res_2134_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(lean_object* v___x_2135_, lean_object* v___x_2136_, lean_object* v___x_2137_, lean_object* v_as_2138_, size_t v_i_2139_, size_t v_stop_2140_){
_start:
{
uint8_t v___x_2141_; 
v___x_2141_ = lean_usize_dec_eq(v_i_2139_, v_stop_2140_);
if (v___x_2141_ == 0)
{
uint8_t v___x_2142_; uint8_t v___y_2144_; lean_object* v___x_2148_; uint8_t v___x_2149_; 
v___x_2142_ = 1;
v___x_2148_ = lean_array_uget_borrowed(v_as_2138_, v_i_2139_);
v___x_2149_ = lean_nat_dec_le(v___x_2135_, v___x_2148_);
if (v___x_2149_ == 0)
{
lean_object* v___x_2150_; uint8_t v___x_2151_; 
v___x_2150_ = lean_unsigned_to_nat(1u);
v___x_2151_ = lean_nat_dec_lt(v___x_2150_, v___x_2136_);
v___y_2144_ = v___x_2151_;
goto v___jp_2143_;
}
else
{
uint8_t v___x_2152_; 
v___x_2152_ = lean_nat_dec_le(v___x_2135_, v___x_2137_);
v___y_2144_ = v___x_2152_;
goto v___jp_2143_;
}
v___jp_2143_:
{
if (v___y_2144_ == 0)
{
size_t v___x_2145_; size_t v___x_2146_; 
v___x_2145_ = ((size_t)1ULL);
v___x_2146_ = lean_usize_add(v_i_2139_, v___x_2145_);
v_i_2139_ = v___x_2146_;
goto _start;
}
else
{
return v___x_2142_;
}
}
}
else
{
uint8_t v___x_2153_; 
v___x_2153_ = 0;
return v___x_2153_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2___boxed(lean_object* v___x_2154_, lean_object* v___x_2155_, lean_object* v___x_2156_, lean_object* v_as_2157_, lean_object* v_i_2158_, lean_object* v_stop_2159_){
_start:
{
size_t v_i_boxed_2160_; size_t v_stop_boxed_2161_; uint8_t v_res_2162_; lean_object* v_r_2163_; 
v_i_boxed_2160_ = lean_unbox_usize(v_i_2158_);
lean_dec(v_i_2158_);
v_stop_boxed_2161_ = lean_unbox_usize(v_stop_2159_);
lean_dec(v_stop_2159_);
v_res_2162_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(v___x_2154_, v___x_2155_, v___x_2156_, v_as_2157_, v_i_boxed_2160_, v_stop_boxed_2161_);
lean_dec_ref(v_as_2157_);
lean_dec(v___x_2156_);
lean_dec(v___x_2155_);
lean_dec(v___x_2154_);
v_r_2163_ = lean_box(v_res_2162_);
return v_r_2163_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(size_t v_sz_2164_, size_t v_i_2165_, lean_object* v_bs_2166_){
_start:
{
uint8_t v___x_2167_; 
v___x_2167_ = lean_usize_dec_lt(v_i_2165_, v_sz_2164_);
if (v___x_2167_ == 0)
{
return v_bs_2166_;
}
else
{
lean_object* v_v_2168_; lean_object* v_indentation_2169_; lean_object* v___x_2170_; lean_object* v_bs_x27_2171_; size_t v___x_2172_; size_t v___x_2173_; lean_object* v___x_2174_; 
v_v_2168_ = lean_array_uget_borrowed(v_bs_2166_, v_i_2165_);
v_indentation_2169_ = lean_ctor_get(v_v_2168_, 1);
lean_inc(v_indentation_2169_);
v___x_2170_ = lean_unsigned_to_nat(0u);
v_bs_x27_2171_ = lean_array_uset(v_bs_2166_, v_i_2165_, v___x_2170_);
v___x_2172_ = ((size_t)1ULL);
v___x_2173_ = lean_usize_add(v_i_2165_, v___x_2172_);
v___x_2174_ = lean_array_uset(v_bs_x27_2171_, v_i_2165_, v_indentation_2169_);
v_i_2165_ = v___x_2173_;
v_bs_2166_ = v___x_2174_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1___boxed(lean_object* v_sz_2176_, lean_object* v_i_2177_, lean_object* v_bs_2178_){
_start:
{
size_t v_sz_boxed_2179_; size_t v_i_boxed_2180_; lean_object* v_res_2181_; 
v_sz_boxed_2179_ = lean_unbox_usize(v_sz_2176_);
lean_dec(v_sz_2176_);
v_i_boxed_2180_ = lean_unbox_usize(v_i_2177_);
lean_dec(v_i_2177_);
v_res_2181_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(v_sz_boxed_2179_, v_i_boxed_2180_, v_bs_2178_);
return v_res_2181_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(lean_object* v_as_2182_, size_t v_i_2183_, size_t v_stop_2184_, lean_object* v_b_2185_){
_start:
{
lean_object* v___y_2187_; uint8_t v___x_2191_; 
v___x_2191_ = lean_usize_dec_eq(v_i_2183_, v_stop_2184_);
if (v___x_2191_ == 0)
{
lean_object* v___x_2192_; uint8_t v___x_2193_; 
v___x_2192_ = lean_array_uget_borrowed(v_as_2182_, v_i_2183_);
v___x_2193_ = lean_nat_dec_le(v_b_2185_, v___x_2192_);
if (v___x_2193_ == 0)
{
v___y_2187_ = v___x_2192_;
goto v___jp_2186_;
}
else
{
v___y_2187_ = v_b_2185_;
goto v___jp_2186_;
}
}
else
{
lean_inc(v_b_2185_);
return v_b_2185_;
}
v___jp_2186_:
{
size_t v___x_2188_; size_t v___x_2189_; 
v___x_2188_ = ((size_t)1ULL);
v___x_2189_ = lean_usize_add(v_i_2183_, v___x_2188_);
v_i_2183_ = v___x_2189_;
v_b_2185_ = v___y_2187_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5___boxed(lean_object* v_as_2194_, lean_object* v_i_2195_, lean_object* v_stop_2196_, lean_object* v_b_2197_){
_start:
{
size_t v_i_boxed_2198_; size_t v_stop_boxed_2199_; lean_object* v_res_2200_; 
v_i_boxed_2198_ = lean_unbox_usize(v_i_2195_);
lean_dec(v_i_2195_);
v_stop_boxed_2199_ = lean_unbox_usize(v_stop_2196_);
lean_dec(v_stop_2196_);
v_res_2200_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(v_as_2194_, v_i_boxed_2198_, v_stop_boxed_2199_, v_b_2197_);
lean_dec(v_b_2197_);
lean_dec_ref(v_as_2194_);
return v_res_2200_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(lean_object* v_arr_2201_){
_start:
{
lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; uint8_t v___x_2206_; 
v___x_2202_ = lean_unsigned_to_nat(0u);
v___x_2203_ = lean_array_fget_borrowed(v_arr_2201_, v___x_2202_);
v___x_2204_ = lean_unsigned_to_nat(1u);
v___x_2205_ = lean_array_get_size(v_arr_2201_);
v___x_2206_ = lean_nat_dec_lt(v___x_2204_, v___x_2205_);
if (v___x_2206_ == 0)
{
lean_inc(v___x_2203_);
return v___x_2203_;
}
else
{
size_t v___x_2207_; size_t v___x_2208_; lean_object* v___x_2209_; 
v___x_2207_ = ((size_t)1ULL);
v___x_2208_ = lean_usize_of_nat(v___x_2205_);
v___x_2209_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(v_arr_2201_, v___x_2207_, v___x_2208_, v___x_2203_);
return v___x_2209_;
}
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg___boxed(lean_object* v_arr_2210_){
_start:
{
lean_object* v_res_2211_; 
v_res_2211_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2210_);
lean_dec_ref(v_arr_2210_);
return v_res_2211_;
}
}
LEAN_EXPORT lean_object* l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(lean_object* v_arr_2212_){
_start:
{
lean_object* v___x_2213_; lean_object* v___x_2214_; uint8_t v___x_2215_; 
v___x_2213_ = lean_array_get_size(v_arr_2212_);
v___x_2214_ = lean_unsigned_to_nat(0u);
v___x_2215_ = lean_nat_dec_eq(v___x_2213_, v___x_2214_);
if (v___x_2215_ == 0)
{
lean_object* v___x_2216_; lean_object* v___x_2217_; 
v___x_2216_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2212_);
v___x_2217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2217_, 0, v___x_2216_);
return v___x_2217_;
}
else
{
lean_object* v___x_2218_; 
v___x_2218_ = lean_box(0);
return v___x_2218_;
}
}
}
LEAN_EXPORT lean_object* l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3___boxed(lean_object* v_arr_2219_){
_start:
{
lean_object* v_res_2220_; 
v_res_2220_ = l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(v_arr_2219_);
lean_dec_ref(v_arr_2219_);
return v_res_2220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRaw(uint8_t v_isFallback_2221_, lean_object* v_stx_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_){
_start:
{
lean_object* v_rawDoc_2226_; lean_object* v___y_2227_; uint8_t v___y_2232_; lean_object* v_rawDoc_2233_; lean_object* v___y_2234_; lean_object* v___y_2251_; uint8_t v___y_2252_; lean_object* v___y_2253_; lean_object* v___y_2256_; uint8_t v___y_2257_; lean_object* v___y_2258_; uint8_t v___x_2262_; lean_object* v___x_2263_; 
v___x_2262_ = 0;
v___x_2263_ = l_Lean_Syntax_getPos_x3f(v_stx_2222_, v___x_2262_);
if (lean_obj_tag(v___x_2263_) == 1)
{
lean_object* v_val_2264_; lean_object* v___x_2265_; 
v_val_2264_ = lean_ctor_get(v___x_2263_, 0);
lean_inc(v_val_2264_);
lean_dec_ref_known(v___x_2263_, 1);
v___x_2265_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2222_, v___x_2262_);
if (lean_obj_tag(v___x_2265_) == 1)
{
lean_object* v_val_2266_; lean_object* v___x_2267_; 
v_val_2266_ = lean_ctor_get(v___x_2265_, 0);
lean_inc_n(v_val_2266_, 2);
lean_dec_ref_known(v___x_2265_, 1);
lean_inc(v_val_2264_);
v___x_2267_ = l_Lean_Fmt_getLineInfos(v_val_2264_, v_val_2266_, v_a_2223_, v_a_2224_);
if (lean_ptr_tag(v___x_2267_) == 0)
{
lean_object* v_a_2268_; lean_object* v_a_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v_indentation_2273_; lean_object* v_line_2274_; lean_object* v_startPos_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; size_t v___y_2280_; lean_object* v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2296_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; uint8_t v___x_2312_; 
v_a_2268_ = lean_ctor_get(v___x_2267_, 0);
lean_inc_n(v_a_2268_, 2);
v_a_2269_ = lean_ctor_get(v___x_2267_, 1);
lean_inc(v_a_2269_);
lean_dec_ref_known(v___x_2267_, 2);
v___x_2270_ = l_Lean_Fmt_instInhabitedSyntaxLineInfo_default;
v___x_2271_ = lean_unsigned_to_nat(0u);
v___x_2272_ = lean_array_get_borrowed(v___x_2270_, v_a_2268_, v___x_2271_);
v_indentation_2273_ = lean_ctor_get(v___x_2272_, 1);
lean_inc(v_indentation_2273_);
v_line_2274_ = lean_ctor_get(v___x_2272_, 2);
v_startPos_2275_ = lean_ctor_get(v___x_2272_, 4);
v___x_2276_ = lean_nat_sub(v_val_2264_, v_startPos_2275_);
v___x_2277_ = l_String_Pos_Raw_offsetOfPosAux(v_line_2274_, v___x_2276_, v___x_2271_, v___x_2271_);
lean_dec(v___x_2276_);
v___x_2278_ = lean_unsigned_to_nat(1u);
v___x_2307_ = lean_array_get_size(v_a_2268_);
v___x_2308_ = l_Array_toSubarray___redArg(v_a_2268_, v___x_2278_, v___x_2307_);
v___x_2309_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__0));
v___x_2310_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v___x_2308_, v___x_2309_);
v___x_2311_ = lean_array_get_size(v___x_2310_);
v___x_2312_ = lean_nat_dec_lt(v___x_2271_, v___x_2311_);
if (v___x_2312_ == 0)
{
lean_dec_ref(v___x_2310_);
v___y_2296_ = v___x_2309_;
goto v___jp_2295_;
}
else
{
size_t v___x_2313_; size_t v___x_2314_; lean_object* v___x_2315_; 
v___x_2313_ = ((size_t)0ULL);
v___x_2314_ = lean_usize_of_nat(v___x_2311_);
v___x_2315_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(v___x_2310_, v___x_2313_, v___x_2314_, v___x_2309_);
lean_dec_ref(v___x_2310_);
v___y_2296_ = v___x_2315_;
goto v___jp_2295_;
}
v___jp_2279_:
{
uint8_t v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; 
v___x_2283_ = 1;
v___x_2284_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2284_, 0, v___y_2282_);
lean_ctor_set(v___x_2284_, 1, v_val_2264_);
lean_ctor_set(v___x_2284_, 2, v_val_2266_);
lean_inc(v_stx_2222_);
v___x_2285_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_stx_2222_, v___x_2283_, v___x_2284_, v_a_2223_, v_a_2269_);
lean_dec_ref_known(v___x_2284_, 3);
if (lean_ptr_tag(v___x_2285_) == 0)
{
lean_object* v_a_2286_; lean_object* v_a_2287_; lean_object* v___x_2288_; uint8_t v___x_2289_; 
v_a_2286_ = lean_ctor_get(v___x_2285_, 0);
lean_inc(v_a_2286_);
v_a_2287_ = lean_ctor_get(v___x_2285_, 1);
lean_inc(v_a_2287_);
lean_dec_ref_known(v___x_2285_, 2);
v___x_2288_ = lean_array_get_size(v_a_2268_);
lean_dec(v_a_2268_);
v___x_2289_ = lean_nat_dec_lt(v___x_2278_, v___x_2288_);
if (v___x_2289_ == 0)
{
lean_dec_ref(v___y_2281_);
lean_dec(v___x_2277_);
lean_dec(v_indentation_2273_);
v___y_2251_ = v_a_2287_;
v___y_2252_ = v___x_2289_;
v___y_2253_ = v_a_2286_;
goto v___jp_2250_;
}
else
{
uint8_t v___x_2290_; 
v___x_2290_ = lean_nat_dec_le(v___x_2277_, v_indentation_2273_);
if (v___x_2290_ == 0)
{
lean_object* v___x_2291_; uint8_t v___x_2292_; 
v___x_2291_ = lean_array_get_size(v___y_2281_);
v___x_2292_ = lean_nat_dec_lt(v___x_2271_, v___x_2291_);
if (v___x_2292_ == 0)
{
lean_dec_ref(v___y_2281_);
lean_dec(v___x_2277_);
lean_dec(v_indentation_2273_);
v___y_2256_ = v_a_2287_;
v___y_2257_ = v___x_2289_;
v___y_2258_ = v_a_2286_;
goto v___jp_2255_;
}
else
{
if (v___x_2292_ == 0)
{
lean_dec_ref(v___y_2281_);
lean_dec(v___x_2277_);
lean_dec(v_indentation_2273_);
v___y_2256_ = v_a_2287_;
v___y_2257_ = v___x_2289_;
v___y_2258_ = v_a_2286_;
goto v___jp_2255_;
}
else
{
size_t v___x_2293_; uint8_t v___x_2294_; 
v___x_2293_ = lean_usize_of_nat(v___x_2291_);
v___x_2294_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(v___x_2277_, v___x_2288_, v_indentation_2273_, v___y_2281_, v___y_2280_, v___x_2293_);
lean_dec_ref(v___y_2281_);
lean_dec(v_indentation_2273_);
lean_dec(v___x_2277_);
if (v___x_2294_ == 0)
{
v___y_2256_ = v_a_2287_;
v___y_2257_ = v___x_2289_;
v___y_2258_ = v_a_2286_;
goto v___jp_2255_;
}
else
{
v___y_2251_ = v_a_2287_;
v___y_2252_ = v___x_2289_;
v___y_2253_ = v_a_2286_;
goto v___jp_2250_;
}
}
}
}
else
{
lean_dec_ref(v___y_2281_);
lean_dec(v___x_2277_);
lean_dec(v_indentation_2273_);
v___y_2256_ = v_a_2287_;
v___y_2257_ = v___x_2289_;
v___y_2258_ = v_a_2286_;
goto v___jp_2255_;
}
}
}
else
{
lean_dec_ref(v___y_2281_);
lean_dec(v___x_2277_);
lean_dec(v_indentation_2273_);
lean_dec(v_a_2268_);
lean_dec(v_stx_2222_);
return v___x_2285_;
}
}
v___jp_2295_:
{
lean_object* v___x_2297_; lean_object* v___x_2298_; size_t v_sz_2299_; size_t v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2297_ = lean_mk_empty_array_with_capacity(v___x_2278_);
lean_inc(v___x_2277_);
v___x_2298_ = lean_array_push(v___x_2297_, v___x_2277_);
v_sz_2299_ = lean_array_size(v___y_2296_);
v___x_2300_ = ((size_t)0ULL);
v___x_2301_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(v_sz_2299_, v___x_2300_, v___y_2296_);
v___x_2302_ = l_Array_append___redArg(v___x_2298_, v___x_2301_);
v___x_2303_ = l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(v___x_2302_);
lean_dec_ref(v___x_2302_);
if (!lean_is_scalar(v___x_2303_))
{
lean_object* v_val_2306_; 
v_val_2306_ = lean_ctor_get(v___x_2303_, 0);
lean_inc(v_val_2306_);
lean_dec_ref_known(v___x_2303_, 1);
v___y_2280_ = v___x_2300_;
v___y_2281_ = v___x_2301_;
v___y_2282_ = v_val_2306_;
goto v___jp_2279_;
}
else
{
lean_object* v___x_2304_; lean_object* v___x_2305_; 
v___x_2304_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_2305_ = l_panic___at___00Lean_Fmt_fmtRaw_spec__4(v___x_2304_);
v___y_2280_ = v___x_2300_;
v___y_2281_ = v___x_2301_;
v___y_2282_ = v___x_2305_;
goto v___jp_2279_;
}
}
}
else
{
lean_object* v_a_2316_; lean_object* v_a_2317_; lean_object* v___x_2319_; uint8_t v_isShared_2320_; uint8_t v_isSharedCheck_2324_; 
lean_dec(v_val_2266_);
lean_dec(v_val_2264_);
lean_dec(v_stx_2222_);
v_a_2316_ = lean_ctor_get(v___x_2267_, 0);
v_a_2317_ = lean_ctor_get(v___x_2267_, 1);
v_isSharedCheck_2324_ = !lean_is_exclusive(v___x_2267_);
if (v_isSharedCheck_2324_ == 0)
{
v___x_2319_ = v___x_2267_;
v_isShared_2320_ = v_isSharedCheck_2324_;
goto v_resetjp_2318_;
}
else
{
lean_inc(v_a_2317_);
lean_inc(v_a_2316_);
lean_dec(v___x_2267_);
v___x_2319_ = lean_box(0);
v_isShared_2320_ = v_isSharedCheck_2324_;
goto v_resetjp_2318_;
}
v_resetjp_2318_:
{
lean_object* v___x_2322_; 
if (v_isShared_2320_ == 0)
{
v___x_2322_ = v___x_2319_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v_a_2316_);
lean_ctor_set(v_reuseFailAlloc_2323_, 1, v_a_2317_);
v___x_2322_ = v_reuseFailAlloc_2323_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
return v___x_2322_;
}
}
}
}
else
{
lean_object* v___x_2325_; lean_object* v___x_2326_; 
lean_dec(v___x_2265_);
lean_dec(v_val_2264_);
v___x_2325_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_2326_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_2325_, v_stx_2222_, v_a_2224_);
lean_dec(v_stx_2222_);
return v___x_2326_;
}
}
else
{
lean_object* v___x_2327_; lean_object* v___x_2328_; 
lean_dec(v___x_2263_);
v___x_2327_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_2328_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_2327_, v_stx_2222_, v_a_2224_);
lean_dec(v_stx_2222_);
return v___x_2328_;
}
v___jp_2225_:
{
if (v_isFallback_2221_ == 0)
{
lean_object* v___x_2228_; 
v___x_2228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2228_, 0, v_rawDoc_2226_);
lean_ctor_set(v___x_2228_, 1, v___y_2227_);
return v___x_2228_;
}
else
{
lean_object* v___x_2229_; lean_object* v___x_2230_; 
v___x_2229_ = l_Lean_Fmt_TaggedDoc_mkRawFallback(v_rawDoc_2226_);
v___x_2230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2230_, 0, v___x_2229_);
lean_ctor_set(v___x_2230_, 1, v___y_2227_);
return v___x_2230_;
}
}
v___jp_2231_:
{
lean_object* v_doc_2235_; lean_object* v_metaData_2236_; lean_object* v___x_2237_; 
v_doc_2235_ = lean_ctor_get(v_rawDoc_2233_, 0);
lean_inc(v_doc_2235_);
v_metaData_2236_ = lean_ctor_get(v_rawDoc_2233_, 1);
lean_inc(v_metaData_2236_);
lean_dec_ref(v_rawDoc_2233_);
v___x_2237_ = l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(v_doc_2235_, v_stx_2222_, v___y_2234_);
lean_dec(v_stx_2222_);
if (lean_ptr_tag(v___x_2237_) == 0)
{
lean_object* v_a_2238_; lean_object* v_a_2239_; lean_object* v_doc_2240_; lean_object* v___x_2242_; uint8_t v_isShared_2243_; uint8_t v_isSharedCheck_2248_; 
v_a_2238_ = lean_ctor_get(v___x_2237_, 0);
lean_inc(v_a_2238_);
v_a_2239_ = lean_ctor_get(v___x_2237_, 1);
lean_inc(v_a_2239_);
lean_dec_ref_known(v___x_2237_, 2);
v_doc_2240_ = lean_ctor_get(v_a_2238_, 0);
v_isSharedCheck_2248_ = !lean_is_exclusive(v_a_2238_);
if (v_isSharedCheck_2248_ == 0)
{
lean_object* v_unused_2249_; 
v_unused_2249_ = lean_ctor_get(v_a_2238_, 1);
lean_dec(v_unused_2249_);
v___x_2242_ = v_a_2238_;
v_isShared_2243_ = v_isSharedCheck_2248_;
goto v_resetjp_2241_;
}
else
{
lean_inc(v_doc_2240_);
lean_dec(v_a_2238_);
v___x_2242_ = lean_box(0);
v_isShared_2243_ = v_isSharedCheck_2248_;
goto v_resetjp_2241_;
}
v_resetjp_2241_:
{
lean_object* v___x_2245_; 
if (v_isShared_2243_ == 0)
{
lean_ctor_set(v___x_2242_, 1, v_metaData_2236_);
v___x_2245_ = v___x_2242_;
goto v_reusejp_2244_;
}
else
{
lean_object* v_reuseFailAlloc_2247_; 
v_reuseFailAlloc_2247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2247_, 0, v_doc_2240_);
lean_ctor_set(v_reuseFailAlloc_2247_, 1, v_metaData_2236_);
v___x_2245_ = v_reuseFailAlloc_2247_;
goto v_reusejp_2244_;
}
v_reusejp_2244_:
{
if (v___y_2232_ == 0)
{
v_rawDoc_2226_ = v___x_2245_;
v___y_2227_ = v_a_2239_;
goto v___jp_2225_;
}
else
{
lean_object* v___x_2246_; 
v___x_2246_ = l_Lean_Fmt_TaggedDoc_markMultiLineRaw(v___x_2245_);
v_rawDoc_2226_ = v___x_2246_;
v___y_2227_ = v_a_2239_;
goto v___jp_2225_;
}
}
}
}
else
{
lean_dec(v_metaData_2236_);
return v___x_2237_;
}
}
v___jp_2250_:
{
lean_object* v___x_2254_; 
v___x_2254_ = l_Lean_Fmt_TaggedDoc_nested(v___y_2253_);
v___y_2232_ = v___y_2252_;
v_rawDoc_2233_ = v___x_2254_;
v___y_2234_ = v___y_2251_;
goto v___jp_2231_;
}
v___jp_2255_:
{
lean_object* v_doc_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v_doc_2259_ = lean_ctor_get(v___y_2258_, 0);
lean_inc(v_doc_2259_);
lean_dec_ref(v___y_2258_);
v___x_2260_ = l_Lean_Fmt_Doc_aligned___override___redArg(v_doc_2259_);
v___x_2261_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2260_);
v___y_2232_ = v___y_2257_;
v_rawDoc_2233_ = v___x_2261_;
v___y_2234_ = v___y_2256_;
goto v___jp_2231_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRaw___boxed(lean_object* v_isFallback_2329_, lean_object* v_stx_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_){
_start:
{
uint8_t v_isFallback_boxed_2333_; lean_object* v_res_2334_; 
v_isFallback_boxed_2333_ = lean_unbox(v_isFallback_2329_);
v_res_2334_ = l_Lean_Fmt_fmtRaw(v_isFallback_boxed_2333_, v_stx_2330_, v_a_2331_, v_a_2332_);
lean_dec_ref(v_a_2331_);
return v_res_2334_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3(lean_object* v_arr_2335_, lean_object* v_h_2336_){
_start:
{
lean_object* v___x_2337_; 
v___x_2337_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2335_);
return v___x_2337_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___boxed(lean_object* v_arr_2338_, lean_object* v_h_2339_){
_start:
{
lean_object* v_res_2340_; 
v_res_2340_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3(v_arr_2338_, v_h_2339_);
lean_dec_ref(v_arr_2338_);
return v_res_2340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___lam__0(lean_object* v_a_2341_, lean_object* v_____r_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_){
_start:
{
lean_object* v___x_2345_; lean_object* v___x_2346_; 
v___x_2345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2345_, 0, v_a_2341_);
v___x_2346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2346_, 0, v___x_2345_);
lean_ctor_set(v___x_2346_, 1, v___y_2344_);
return v___x_2346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___lam__0___boxed(lean_object* v_a_2347_, lean_object* v_____r_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_){
_start:
{
lean_object* v_res_2351_; 
v_res_2351_ = l_Lean_Fmt_fmtWith___lam__0(v_a_2347_, v_____r_2348_, v___y_2349_, v___y_2350_);
lean_dec_ref(v___y_2349_);
return v_res_2351_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(lean_object* v_a_2352_, lean_object* v_b_2353_, lean_object* v_x_2354_){
_start:
{
if (!lean_is_scalar(v_x_2354_))
{
lean_object* v_key_2355_; lean_object* v_value_2356_; lean_object* v_tail_2357_; lean_object* v___x_2359_; uint8_t v_isShared_2360_; uint8_t v_isSharedCheck_2369_; 
v_key_2355_ = lean_ctor_get(v_x_2354_, 0);
v_value_2356_ = lean_ctor_get(v_x_2354_, 1);
v_tail_2357_ = lean_ctor_get(v_x_2354_, 2);
v_isSharedCheck_2369_ = !lean_is_exclusive(v_x_2354_);
if (v_isSharedCheck_2369_ == 0)
{
v___x_2359_ = v_x_2354_;
v_isShared_2360_ = v_isSharedCheck_2369_;
goto v_resetjp_2358_;
}
else
{
lean_inc(v_tail_2357_);
lean_inc(v_value_2356_);
lean_inc(v_key_2355_);
lean_dec(v_x_2354_);
v___x_2359_ = lean_box(0);
v_isShared_2360_ = v_isSharedCheck_2369_;
goto v_resetjp_2358_;
}
v_resetjp_2358_:
{
uint8_t v___x_2361_; 
v___x_2361_ = l_Lean_Syntax_instBEqRange_beq(v_key_2355_, v_a_2352_);
if (v___x_2361_ == 0)
{
lean_object* v___x_2362_; lean_object* v___x_2364_; 
v___x_2362_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(v_a_2352_, v_b_2353_, v_tail_2357_);
if (v_isShared_2360_ == 0)
{
lean_ctor_set(v___x_2359_, 2, v___x_2362_);
v___x_2364_ = v___x_2359_;
goto v_reusejp_2363_;
}
else
{
lean_object* v_reuseFailAlloc_2365_; 
v_reuseFailAlloc_2365_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2365_, 0, v_key_2355_);
lean_ctor_set(v_reuseFailAlloc_2365_, 1, v_value_2356_);
lean_ctor_set(v_reuseFailAlloc_2365_, 2, v___x_2362_);
v___x_2364_ = v_reuseFailAlloc_2365_;
goto v_reusejp_2363_;
}
v_reusejp_2363_:
{
return v___x_2364_;
}
}
else
{
lean_object* v___x_2367_; 
lean_dec(v_value_2356_);
lean_dec(v_key_2355_);
if (v_isShared_2360_ == 0)
{
lean_ctor_set(v___x_2359_, 1, v_b_2353_);
lean_ctor_set(v___x_2359_, 0, v_a_2352_);
v___x_2367_ = v___x_2359_;
goto v_reusejp_2366_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v_a_2352_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v_b_2353_);
lean_ctor_set(v_reuseFailAlloc_2368_, 2, v_tail_2357_);
v___x_2367_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2366_;
}
v_reusejp_2366_:
{
return v___x_2367_;
}
}
}
}
else
{
lean_dec(v_b_2353_);
lean_dec_ref(v_a_2352_);
return v_x_2354_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_2370_, lean_object* v_x_2371_){
_start:
{
if (!lean_is_scalar(v_x_2371_))
{
lean_object* v_key_2372_; lean_object* v_value_2373_; lean_object* v_tail_2374_; lean_object* v___x_2376_; uint8_t v_isShared_2377_; uint8_t v_isSharedCheck_2397_; 
v_key_2372_ = lean_ctor_get(v_x_2371_, 0);
v_value_2373_ = lean_ctor_get(v_x_2371_, 1);
v_tail_2374_ = lean_ctor_get(v_x_2371_, 2);
v_isSharedCheck_2397_ = !lean_is_exclusive(v_x_2371_);
if (v_isSharedCheck_2397_ == 0)
{
v___x_2376_ = v_x_2371_;
v_isShared_2377_ = v_isSharedCheck_2397_;
goto v_resetjp_2375_;
}
else
{
lean_inc(v_tail_2374_);
lean_inc(v_value_2373_);
lean_inc(v_key_2372_);
lean_dec(v_x_2371_);
v___x_2376_ = lean_box(0);
v_isShared_2377_ = v_isSharedCheck_2397_;
goto v_resetjp_2375_;
}
v_resetjp_2375_:
{
lean_object* v___x_2378_; uint64_t v___x_2379_; uint64_t v___x_2380_; uint64_t v___x_2381_; uint64_t v_fold_2382_; uint64_t v___x_2383_; uint64_t v___x_2384_; uint64_t v___x_2385_; size_t v___x_2386_; size_t v___x_2387_; size_t v___x_2388_; size_t v___x_2389_; size_t v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2393_; 
v___x_2378_ = lean_array_get_size(v_x_2370_);
v___x_2379_ = l_Lean_Syntax_instHashableRange_hash(v_key_2372_);
v___x_2380_ = 32ULL;
v___x_2381_ = lean_uint64_shift_right(v___x_2379_, v___x_2380_);
v_fold_2382_ = lean_uint64_xor(v___x_2379_, v___x_2381_);
v___x_2383_ = 16ULL;
v___x_2384_ = lean_uint64_shift_right(v_fold_2382_, v___x_2383_);
v___x_2385_ = lean_uint64_xor(v_fold_2382_, v___x_2384_);
v___x_2386_ = lean_uint64_to_usize(v___x_2385_);
v___x_2387_ = lean_usize_of_nat(v___x_2378_);
v___x_2388_ = ((size_t)1ULL);
v___x_2389_ = lean_usize_sub(v___x_2387_, v___x_2388_);
v___x_2390_ = lean_usize_land(v___x_2386_, v___x_2389_);
v___x_2391_ = lean_array_uget_borrowed(v_x_2370_, v___x_2390_);
lean_inc(v___x_2391_);
if (v_isShared_2377_ == 0)
{
lean_ctor_set(v___x_2376_, 2, v___x_2391_);
v___x_2393_ = v___x_2376_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2396_; 
v_reuseFailAlloc_2396_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2396_, 0, v_key_2372_);
lean_ctor_set(v_reuseFailAlloc_2396_, 1, v_value_2373_);
lean_ctor_set(v_reuseFailAlloc_2396_, 2, v___x_2391_);
v___x_2393_ = v_reuseFailAlloc_2396_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
lean_object* v___x_2394_; 
v___x_2394_ = lean_array_uset(v_x_2370_, v___x_2390_, v___x_2393_);
v_x_2370_ = v___x_2394_;
v_x_2371_ = v_tail_2374_;
goto _start;
}
}
}
else
{
return v_x_2370_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2398_, lean_object* v_source_2399_, lean_object* v_target_2400_){
_start:
{
lean_object* v___x_2401_; uint8_t v___x_2402_; 
v___x_2401_ = lean_array_get_size(v_source_2399_);
v___x_2402_ = lean_nat_dec_lt(v_i_2398_, v___x_2401_);
if (v___x_2402_ == 0)
{
lean_dec_ref(v_source_2399_);
lean_dec(v_i_2398_);
return v_target_2400_;
}
else
{
lean_object* v_xs_2403_; lean_object* v_es_2404_; lean_object* v___x_2405_; lean_object* v_source_2406_; lean_object* v_target_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; 
v_xs_2403_ = lean_ensure_exclusive_array(v_source_2399_);
v_es_2404_ = lean_array_fget_borrowed(v_xs_2403_, v_i_2398_);
v___x_2405_ = lean_box(0);
v_source_2406_ = lean_array_fset_exclusive_no_dec(v_xs_2403_, v_i_2398_, v___x_2405_);
v_target_2407_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(v_target_2400_, v_es_2404_);
v___x_2408_ = lean_unsigned_to_nat(1u);
v___x_2409_ = lean_nat_add(v_i_2398_, v___x_2408_);
lean_dec(v_i_2398_);
v_i_2398_ = v___x_2409_;
v_source_2399_ = v_source_2406_;
v_target_2400_ = v_target_2407_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1___redArg(lean_object* v_data_2411_){
_start:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v_nbuckets_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; 
v___x_2412_ = lean_array_get_size(v_data_2411_);
v___x_2413_ = lean_unsigned_to_nat(2u);
v_nbuckets_2414_ = lean_nat_mul(v___x_2412_, v___x_2413_);
v___x_2415_ = lean_unsigned_to_nat(0u);
v___x_2416_ = lean_box(0);
v___x_2417_ = lean_mk_array(v_nbuckets_2414_, v___x_2416_);
v___x_2418_ = lean_array_propagate_mark(v_data_2411_, v___x_2417_);
v___x_2419_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(v___x_2415_, v_data_2411_, v___x_2418_);
return v___x_2419_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(lean_object* v_a_2420_, lean_object* v_x_2421_){
_start:
{
if (!lean_is_scalar(v_x_2421_))
{
lean_object* v_key_2423_; lean_object* v_tail_2424_; uint8_t v___x_2425_; 
v_key_2423_ = lean_ctor_get(v_x_2421_, 0);
v_tail_2424_ = lean_ctor_get(v_x_2421_, 2);
v___x_2425_ = l_Lean_Syntax_instBEqRange_beq(v_key_2423_, v_a_2420_);
if (v___x_2425_ == 0)
{
v_x_2421_ = v_tail_2424_;
goto _start;
}
else
{
return v___x_2425_;
}
}
else
{
uint8_t v___x_2422_; 
v___x_2422_ = 0;
return v___x_2422_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg___boxed(lean_object* v_a_2427_, lean_object* v_x_2428_){
_start:
{
uint8_t v_res_2429_; lean_object* v_r_2430_; 
v_res_2429_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(v_a_2427_, v_x_2428_);
lean_dec(v_x_2428_);
lean_dec_ref(v_a_2427_);
v_r_2430_ = lean_box(v_res_2429_);
return v_r_2430_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(lean_object* v_m_2431_, lean_object* v_a_2432_, lean_object* v_b_2433_){
_start:
{
lean_object* v_size_2434_; lean_object* v_buckets_2435_; lean_object* v___x_2437_; uint8_t v_isShared_2438_; uint8_t v_isSharedCheck_2478_; 
v_size_2434_ = lean_ctor_get(v_m_2431_, 0);
v_buckets_2435_ = lean_ctor_get(v_m_2431_, 1);
v_isSharedCheck_2478_ = !lean_is_exclusive(v_m_2431_);
if (v_isSharedCheck_2478_ == 0)
{
v___x_2437_ = v_m_2431_;
v_isShared_2438_ = v_isSharedCheck_2478_;
goto v_resetjp_2436_;
}
else
{
lean_inc(v_buckets_2435_);
lean_inc(v_size_2434_);
lean_dec(v_m_2431_);
v___x_2437_ = lean_box(0);
v_isShared_2438_ = v_isSharedCheck_2478_;
goto v_resetjp_2436_;
}
v_resetjp_2436_:
{
lean_object* v___x_2439_; uint64_t v___x_2440_; uint64_t v___x_2441_; uint64_t v___x_2442_; uint64_t v_fold_2443_; uint64_t v___x_2444_; uint64_t v___x_2445_; uint64_t v___x_2446_; size_t v___x_2447_; size_t v___x_2448_; size_t v___x_2449_; size_t v___x_2450_; size_t v___x_2451_; lean_object* v_bkt_2452_; uint8_t v___x_2453_; 
v___x_2439_ = lean_array_get_size(v_buckets_2435_);
v___x_2440_ = l_Lean_Syntax_instHashableRange_hash(v_a_2432_);
v___x_2441_ = 32ULL;
v___x_2442_ = lean_uint64_shift_right(v___x_2440_, v___x_2441_);
v_fold_2443_ = lean_uint64_xor(v___x_2440_, v___x_2442_);
v___x_2444_ = 16ULL;
v___x_2445_ = lean_uint64_shift_right(v_fold_2443_, v___x_2444_);
v___x_2446_ = lean_uint64_xor(v_fold_2443_, v___x_2445_);
v___x_2447_ = lean_uint64_to_usize(v___x_2446_);
v___x_2448_ = lean_usize_of_nat(v___x_2439_);
v___x_2449_ = ((size_t)1ULL);
v___x_2450_ = lean_usize_sub(v___x_2448_, v___x_2449_);
v___x_2451_ = lean_usize_land(v___x_2447_, v___x_2450_);
v_bkt_2452_ = lean_array_uget_borrowed(v_buckets_2435_, v___x_2451_);
v___x_2453_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(v_a_2432_, v_bkt_2452_);
if (v___x_2453_ == 0)
{
lean_object* v___x_2454_; lean_object* v_size_x27_2455_; lean_object* v___x_2456_; lean_object* v_buckets_x27_2457_; lean_object* v___x_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; uint8_t v___x_2463_; 
v___x_2454_ = lean_unsigned_to_nat(1u);
v_size_x27_2455_ = lean_nat_add(v_size_2434_, v___x_2454_);
lean_dec(v_size_2434_);
lean_inc(v_bkt_2452_);
v___x_2456_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2456_, 0, v_a_2432_);
lean_ctor_set(v___x_2456_, 1, v_b_2433_);
lean_ctor_set(v___x_2456_, 2, v_bkt_2452_);
v_buckets_x27_2457_ = lean_array_uset(v_buckets_2435_, v___x_2451_, v___x_2456_);
v___x_2458_ = lean_unsigned_to_nat(4u);
v___x_2459_ = lean_nat_mul(v_size_x27_2455_, v___x_2458_);
v___x_2460_ = lean_unsigned_to_nat(3u);
v___x_2461_ = lean_nat_div(v___x_2459_, v___x_2460_);
lean_dec(v___x_2459_);
v___x_2462_ = lean_array_get_size(v_buckets_x27_2457_);
v___x_2463_ = lean_nat_dec_le(v___x_2461_, v___x_2462_);
lean_dec(v___x_2461_);
if (v___x_2463_ == 0)
{
lean_object* v_val_2464_; lean_object* v___x_2466_; 
v_val_2464_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1___redArg(v_buckets_x27_2457_);
if (v_isShared_2438_ == 0)
{
lean_ctor_set(v___x_2437_, 1, v_val_2464_);
lean_ctor_set(v___x_2437_, 0, v_size_x27_2455_);
v___x_2466_ = v___x_2437_;
goto v_reusejp_2465_;
}
else
{
lean_object* v_reuseFailAlloc_2467_; 
v_reuseFailAlloc_2467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2467_, 0, v_size_x27_2455_);
lean_ctor_set(v_reuseFailAlloc_2467_, 1, v_val_2464_);
v___x_2466_ = v_reuseFailAlloc_2467_;
goto v_reusejp_2465_;
}
v_reusejp_2465_:
{
return v___x_2466_;
}
}
else
{
lean_object* v___x_2469_; 
if (v_isShared_2438_ == 0)
{
lean_ctor_set(v___x_2437_, 1, v_buckets_x27_2457_);
lean_ctor_set(v___x_2437_, 0, v_size_x27_2455_);
v___x_2469_ = v___x_2437_;
goto v_reusejp_2468_;
}
else
{
lean_object* v_reuseFailAlloc_2470_; 
v_reuseFailAlloc_2470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2470_, 0, v_size_x27_2455_);
lean_ctor_set(v_reuseFailAlloc_2470_, 1, v_buckets_x27_2457_);
v___x_2469_ = v_reuseFailAlloc_2470_;
goto v_reusejp_2468_;
}
v_reusejp_2468_:
{
return v___x_2469_;
}
}
}
else
{
lean_object* v___x_2471_; lean_object* v_buckets_x27_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2476_; 
lean_inc(v_bkt_2452_);
v___x_2471_ = lean_box(0);
v_buckets_x27_2472_ = lean_array_uset(v_buckets_2435_, v___x_2451_, v___x_2471_);
v___x_2473_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(v_a_2432_, v_b_2433_, v_bkt_2452_);
v___x_2474_ = lean_array_uset(v_buckets_x27_2472_, v___x_2451_, v___x_2473_);
if (v_isShared_2438_ == 0)
{
lean_ctor_set(v___x_2437_, 1, v___x_2474_);
v___x_2476_ = v___x_2437_;
goto v_reusejp_2475_;
}
else
{
lean_object* v_reuseFailAlloc_2477_; 
v_reuseFailAlloc_2477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2477_, 0, v_size_2434_);
lean_ctor_set(v_reuseFailAlloc_2477_, 1, v___x_2474_);
v___x_2476_ = v_reuseFailAlloc_2477_;
goto v_reusejp_2475_;
}
v_reusejp_2475_:
{
return v___x_2476_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith(lean_object* v_f_2479_, lean_object* v_formatterName_2480_, lean_object* v_stx_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_){
_start:
{
lean_object* v___y_2485_; lean_object* v_a_2497_; lean_object* v_a_2498_; lean_object* v___x_2534_; 
lean_inc_ref(v_a_2482_);
lean_inc(v_stx_2481_);
v___x_2534_ = lean_apply_3(v_f_2479_, v_stx_2481_, v_a_2482_, v_a_2483_);
if (lean_ptr_tag(v___x_2534_) == 0)
{
lean_object* v_a_2535_; lean_object* v_a_2536_; lean_object* v___x_2537_; 
v_a_2535_ = lean_ctor_get(v___x_2534_, 0);
lean_inc(v_a_2535_);
v_a_2536_ = lean_ctor_get(v___x_2534_, 1);
lean_inc(v_a_2536_);
lean_dec_ref_known(v___x_2534_, 2);
v___x_2537_ = l_Lean_Fmt_TaggedDoc_tag___redArg(v_a_2535_, v_stx_2481_, v_a_2536_);
if (lean_ptr_tag(v___x_2537_) == 0)
{
lean_object* v_a_2538_; lean_object* v_a_2539_; lean_object* v___x_2541_; uint8_t v_isShared_2542_; uint8_t v_isSharedCheck_2563_; 
lean_dec(v_stx_2481_);
lean_dec(v_formatterName_2480_);
v_a_2538_ = lean_ctor_get(v___x_2537_, 1);
v_a_2539_ = lean_ctor_get(v___x_2537_, 0);
v_isSharedCheck_2563_ = !lean_is_exclusive(v___x_2537_);
if (v_isSharedCheck_2563_ == 0)
{
v___x_2541_ = v___x_2537_;
v_isShared_2542_ = v_isSharedCheck_2563_;
goto v_resetjp_2540_;
}
else
{
lean_inc(v_a_2538_);
lean_inc(v_a_2539_);
lean_dec(v___x_2537_);
v___x_2541_ = lean_box(0);
v_isShared_2542_ = v_isSharedCheck_2563_;
goto v_resetjp_2540_;
}
v_resetjp_2540_:
{
lean_object* v_toBacktrackableState_2543_; lean_object* v_shareCommonState_2544_; lean_object* v_freshTagId_2545_; lean_object* v_missingFormatters_2546_; lean_object* v_partialFormatters_2547_; lean_object* v_missingChoiceResolutions_2548_; lean_object* v___x_2550_; uint8_t v_isShared_2551_; uint8_t v_isSharedCheck_2562_; 
v_toBacktrackableState_2543_ = lean_ctor_get(v_a_2538_, 0);
v_shareCommonState_2544_ = lean_ctor_get(v_a_2538_, 1);
v_freshTagId_2545_ = lean_ctor_get(v_a_2538_, 2);
v_missingFormatters_2546_ = lean_ctor_get(v_a_2538_, 3);
v_partialFormatters_2547_ = lean_ctor_get(v_a_2538_, 4);
v_missingChoiceResolutions_2548_ = lean_ctor_get(v_a_2538_, 5);
v_isSharedCheck_2562_ = !lean_is_exclusive(v_a_2538_);
if (v_isSharedCheck_2562_ == 0)
{
v___x_2550_ = v_a_2538_;
v_isShared_2551_ = v_isSharedCheck_2562_;
goto v_resetjp_2549_;
}
else
{
lean_inc(v_missingChoiceResolutions_2548_);
lean_inc(v_partialFormatters_2547_);
lean_inc(v_missingFormatters_2546_);
lean_inc(v_freshTagId_2545_);
lean_inc(v_shareCommonState_2544_);
lean_inc(v_toBacktrackableState_2543_);
lean_dec(v_a_2538_);
v___x_2550_ = lean_box(0);
v_isShared_2551_ = v_isSharedCheck_2562_;
goto v_resetjp_2549_;
}
v_resetjp_2549_:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v_fst_2554_; lean_object* v_snd_2555_; lean_object* v___x_2557_; 
v___x_2552_ = l_Lean_ShareCommon_objectFactory;
v___x_2553_ = lean_state_sharecommon(v___x_2552_, v_shareCommonState_2544_, v_a_2539_);
v_fst_2554_ = lean_ctor_get(v___x_2553_, 0);
lean_inc(v_fst_2554_);
v_snd_2555_ = lean_ctor_get(v___x_2553_, 1);
lean_inc(v_snd_2555_);
lean_dec_ref(v___x_2553_);
if (v_isShared_2551_ == 0)
{
lean_ctor_set(v___x_2550_, 1, v_snd_2555_);
v___x_2557_ = v___x_2550_;
goto v_reusejp_2556_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v_toBacktrackableState_2543_);
lean_ctor_set(v_reuseFailAlloc_2561_, 1, v_snd_2555_);
lean_ctor_set(v_reuseFailAlloc_2561_, 2, v_freshTagId_2545_);
lean_ctor_set(v_reuseFailAlloc_2561_, 3, v_missingFormatters_2546_);
lean_ctor_set(v_reuseFailAlloc_2561_, 4, v_partialFormatters_2547_);
lean_ctor_set(v_reuseFailAlloc_2561_, 5, v_missingChoiceResolutions_2548_);
v___x_2557_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2556_;
}
v_reusejp_2556_:
{
lean_object* v___x_2559_; 
if (v_isShared_2542_ == 0)
{
lean_ctor_set(v___x_2541_, 1, v___x_2557_);
lean_ctor_set(v___x_2541_, 0, v_fst_2554_);
v___x_2559_ = v___x_2541_;
goto v_reusejp_2558_;
}
else
{
lean_object* v_reuseFailAlloc_2560_; 
v_reuseFailAlloc_2560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2560_, 0, v_fst_2554_);
lean_ctor_set(v_reuseFailAlloc_2560_, 1, v___x_2557_);
v___x_2559_ = v_reuseFailAlloc_2560_;
goto v_reusejp_2558_;
}
v_reusejp_2558_:
{
return v___x_2559_;
}
}
}
}
}
else
{
lean_object* v_a_2564_; lean_object* v_a_2565_; 
v_a_2564_ = lean_ctor_get(v___x_2537_, 0);
lean_inc(v_a_2564_);
v_a_2565_ = lean_ctor_get(v___x_2537_, 1);
lean_inc(v_a_2565_);
lean_dec_ref_known(v___x_2537_, 2);
v_a_2497_ = v_a_2564_;
v_a_2498_ = v_a_2565_;
goto v___jp_2496_;
}
}
else
{
lean_object* v_a_2566_; lean_object* v_a_2567_; 
v_a_2566_ = lean_ctor_get(v___x_2534_, 0);
lean_inc(v_a_2566_);
v_a_2567_ = lean_ctor_get(v___x_2534_, 1);
lean_inc(v_a_2567_);
lean_dec_ref_known(v___x_2534_, 2);
v_a_2497_ = v_a_2566_;
v_a_2498_ = v_a_2567_;
goto v___jp_2496_;
}
v___jp_2484_:
{
lean_object* v_a_2486_; lean_object* v_a_2487_; lean_object* v___x_2489_; uint8_t v_isShared_2490_; uint8_t v_isSharedCheck_2495_; 
v_a_2486_ = lean_ctor_get(v___y_2485_, 0);
v_a_2487_ = lean_ctor_get(v___y_2485_, 1);
v_isSharedCheck_2495_ = !lean_is_exclusive(v___y_2485_);
if (v_isSharedCheck_2495_ == 0)
{
v___x_2489_ = v___y_2485_;
v_isShared_2490_ = v_isSharedCheck_2495_;
goto v_resetjp_2488_;
}
else
{
lean_inc(v_a_2487_);
lean_inc(v_a_2486_);
lean_dec(v___y_2485_);
v___x_2489_ = lean_box(0);
v_isShared_2490_ = v_isSharedCheck_2495_;
goto v_resetjp_2488_;
}
v_resetjp_2488_:
{
lean_object* v_a_2491_; lean_object* v___x_2493_; 
v_a_2491_ = lean_ctor_get(v_a_2486_, 0);
lean_inc(v_a_2491_);
lean_dec(v_a_2486_);
if (v_isShared_2490_ == 0)
{
lean_ctor_set(v___x_2489_, 0, v_a_2491_);
v___x_2493_ = v___x_2489_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2494_; 
v_reuseFailAlloc_2494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2494_, 0, v_a_2491_);
lean_ctor_set(v_reuseFailAlloc_2494_, 1, v_a_2487_);
v___x_2493_ = v_reuseFailAlloc_2494_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
return v___x_2493_;
}
}
}
v___jp_2496_:
{
if (lean_ptr_tag(v_a_2497_) == 0)
{
uint8_t v_err_2499_; 
v_err_2499_ = lean_ctor_get_uint8(v_a_2497_, 0);
if (v_err_2499_ == 0)
{
uint8_t v___x_2500_; lean_object* v___x_2501_; 
lean_dec_ref_known(v_a_2497_, 0);
v___x_2500_ = 1;
lean_inc(v_stx_2481_);
v___x_2501_ = l_Lean_Fmt_fmtRaw(v___x_2500_, v_stx_2481_, v_a_2482_, v_a_2498_);
if (lean_ptr_tag(v___x_2501_) == 0)
{
lean_object* v_a_2502_; lean_object* v_a_2503_; lean_object* v___x_2505_; uint8_t v_isShared_2506_; uint8_t v_isSharedCheck_2531_; 
v_a_2502_ = lean_ctor_get(v___x_2501_, 0);
v_a_2503_ = lean_ctor_get(v___x_2501_, 1);
v_isSharedCheck_2531_ = !lean_is_exclusive(v___x_2501_);
if (v_isSharedCheck_2531_ == 0)
{
v___x_2505_ = v___x_2501_;
v_isShared_2506_ = v_isSharedCheck_2531_;
goto v_resetjp_2504_;
}
else
{
lean_inc(v_a_2503_);
lean_inc(v_a_2502_);
lean_dec(v___x_2501_);
v___x_2505_ = lean_box(0);
v_isShared_2506_ = v_isSharedCheck_2531_;
goto v_resetjp_2504_;
}
v_resetjp_2504_:
{
uint8_t v___x_2507_; lean_object* v___x_2508_; 
v___x_2507_ = 0;
v___x_2508_ = l_Lean_Syntax_getRange_x3f(v_stx_2481_, v___x_2507_);
if (lean_obj_tag(v___x_2508_) == 1)
{
lean_object* v_val_2509_; lean_object* v_toBacktrackableState_2510_; lean_object* v_shareCommonState_2511_; lean_object* v_freshTagId_2512_; lean_object* v_missingFormatters_2513_; lean_object* v_partialFormatters_2514_; lean_object* v_missingChoiceResolutions_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2528_; 
v_val_2509_ = lean_ctor_get(v___x_2508_, 0);
lean_inc(v_val_2509_);
lean_dec_ref_known(v___x_2508_, 1);
v_toBacktrackableState_2510_ = lean_ctor_get(v_a_2503_, 0);
v_shareCommonState_2511_ = lean_ctor_get(v_a_2503_, 1);
v_freshTagId_2512_ = lean_ctor_get(v_a_2503_, 2);
v_missingFormatters_2513_ = lean_ctor_get(v_a_2503_, 3);
v_partialFormatters_2514_ = lean_ctor_get(v_a_2503_, 4);
v_missingChoiceResolutions_2515_ = lean_ctor_get(v_a_2503_, 5);
v_isSharedCheck_2528_ = !lean_is_exclusive(v_a_2503_);
if (v_isSharedCheck_2528_ == 0)
{
v___x_2517_ = v_a_2503_;
v_isShared_2518_ = v_isSharedCheck_2528_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_missingChoiceResolutions_2515_);
lean_inc(v_partialFormatters_2514_);
lean_inc(v_missingFormatters_2513_);
lean_inc(v_freshTagId_2512_);
lean_inc(v_shareCommonState_2511_);
lean_inc(v_toBacktrackableState_2510_);
lean_dec(v_a_2503_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2528_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
lean_object* v___x_2519_; lean_object* v___x_2521_; 
v___x_2519_ = lean_box(0);
if (v_isShared_2506_ == 0)
{
lean_ctor_set(v___x_2505_, 1, v_formatterName_2480_);
lean_ctor_set(v___x_2505_, 0, v_stx_2481_);
v___x_2521_ = v___x_2505_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2527_; 
v_reuseFailAlloc_2527_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2527_, 0, v_stx_2481_);
lean_ctor_set(v_reuseFailAlloc_2527_, 1, v_formatterName_2480_);
v___x_2521_ = v_reuseFailAlloc_2527_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
lean_object* v___x_2522_; lean_object* v___x_2524_; 
v___x_2522_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_partialFormatters_2514_, v_val_2509_, v___x_2521_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 4, v___x_2522_);
v___x_2524_ = v___x_2517_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v_toBacktrackableState_2510_);
lean_ctor_set(v_reuseFailAlloc_2526_, 1, v_shareCommonState_2511_);
lean_ctor_set(v_reuseFailAlloc_2526_, 2, v_freshTagId_2512_);
lean_ctor_set(v_reuseFailAlloc_2526_, 3, v_missingFormatters_2513_);
lean_ctor_set(v_reuseFailAlloc_2526_, 4, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2526_, 5, v_missingChoiceResolutions_2515_);
v___x_2524_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
lean_object* v___x_2525_; 
v___x_2525_ = l_Lean_Fmt_fmtWith___lam__0(v_a_2502_, v___x_2519_, v_a_2482_, v___x_2524_);
v___y_2485_ = v___x_2525_;
goto v___jp_2484_;
}
}
}
}
else
{
lean_object* v___x_2529_; lean_object* v___x_2530_; 
lean_dec(v___x_2508_);
lean_del_object(v___x_2505_);
lean_dec(v_stx_2481_);
lean_dec(v_formatterName_2480_);
v___x_2529_ = lean_box(0);
v___x_2530_ = l_Lean_Fmt_fmtWith___lam__0(v_a_2502_, v___x_2529_, v_a_2482_, v_a_2503_);
v___y_2485_ = v___x_2530_;
goto v___jp_2484_;
}
}
}
else
{
lean_dec(v_stx_2481_);
lean_dec(v_formatterName_2480_);
return v___x_2501_;
}
}
else
{
lean_object* v___x_2532_; 
lean_dec(v_stx_2481_);
lean_dec(v_formatterName_2480_);
v___x_2532_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2532_, 0, v_a_2497_);
lean_ctor_set(v___x_2532_, 1, v_a_2498_);
return v___x_2532_;
}
}
else
{
lean_object* v___x_2533_; 
lean_dec(v_stx_2481_);
lean_dec(v_formatterName_2480_);
v___x_2533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2533_, 0, v_a_2497_);
lean_ctor_set(v___x_2533_, 1, v_a_2498_);
return v___x_2533_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___boxed(lean_object* v_f_2568_, lean_object* v_formatterName_2569_, lean_object* v_stx_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_){
_start:
{
lean_object* v_res_2573_; 
v_res_2573_ = l_Lean_Fmt_fmtWith(v_f_2568_, v_formatterName_2569_, v_stx_2570_, v_a_2571_, v_a_2572_);
lean_dec_ref(v_a_2571_);
return v_res_2573_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0(lean_object* v_00_u03b2_2574_, lean_object* v_m_2575_, lean_object* v_a_2576_, lean_object* v_b_2577_){
_start:
{
lean_object* v___x_2578_; 
v___x_2578_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_m_2575_, v_a_2576_, v_b_2577_);
return v___x_2578_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0(lean_object* v_00_u03b2_2579_, lean_object* v_a_2580_, lean_object* v_x_2581_){
_start:
{
uint8_t v___x_2582_; 
v___x_2582_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(v_a_2580_, v_x_2581_);
return v___x_2582_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2583_, lean_object* v_a_2584_, lean_object* v_x_2585_){
_start:
{
uint8_t v_res_2586_; lean_object* v_r_2587_; 
v_res_2586_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0(v_00_u03b2_2583_, v_a_2584_, v_x_2585_);
lean_dec(v_x_2585_);
lean_dec_ref(v_a_2584_);
v_r_2587_ = lean_box(v_res_2586_);
return v_r_2587_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1(lean_object* v_00_u03b2_2588_, lean_object* v_data_2589_){
_start:
{
lean_object* v___x_2590_; 
v___x_2590_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1___redArg(v_data_2589_);
return v___x_2590_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2(lean_object* v_00_u03b2_2591_, lean_object* v_a_2592_, lean_object* v_b_2593_, lean_object* v_x_2594_){
_start:
{
lean_object* v___x_2595_; 
v___x_2595_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(v_a_2592_, v_b_2593_, v_x_2594_);
return v___x_2595_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2596_, lean_object* v_i_2597_, lean_object* v_source_2598_, lean_object* v_target_2599_){
_start:
{
lean_object* v___x_2600_; 
v___x_2600_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(v_i_2597_, v_source_2598_, v_target_2599_);
return v___x_2600_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2601_, lean_object* v_x_2602_, lean_object* v_x_2603_){
_start:
{
lean_object* v___x_2604_; 
v___x_2604_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(v_x_2602_, v_x_2603_);
return v___x_2604_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0(lean_object* v_a_2608_, lean_object* v_kind_2609_, lean_object* v_as_2610_, size_t v_sz_2611_, size_t v_i_2612_, lean_object* v_b_2613_){
_start:
{
uint8_t v___x_2614_; 
v___x_2614_ = lean_usize_dec_lt(v_i_2612_, v_sz_2611_);
if (v___x_2614_ == 0)
{
lean_dec(v_kind_2609_);
lean_inc_ref(v_b_2613_);
return v_b_2613_;
}
else
{
lean_object* v_a_2615_; lean_object* v_provider_2616_; lean_object* v___x_2618_; uint8_t v_isShared_2619_; uint8_t v_isSharedCheck_2632_; 
v_a_2615_ = lean_array_uget(v_as_2610_, v_i_2612_);
v_provider_2616_ = lean_ctor_get(v_a_2615_, 1);
v_isSharedCheck_2632_ = !lean_is_exclusive(v_a_2615_);
if (v_isSharedCheck_2632_ == 0)
{
lean_object* v_unused_2633_; 
v_unused_2633_ = lean_ctor_get(v_a_2615_, 0);
lean_dec(v_unused_2633_);
v___x_2618_ = v_a_2615_;
v_isShared_2619_ = v_isSharedCheck_2632_;
goto v_resetjp_2617_;
}
else
{
lean_inc(v_provider_2616_);
lean_dec(v_a_2615_);
v___x_2618_ = lean_box(0);
v_isShared_2619_ = v_isSharedCheck_2632_;
goto v_resetjp_2617_;
}
v_resetjp_2617_:
{
lean_object* v_env_2620_; lean_object* v_opts_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; 
v_env_2620_ = lean_ctor_get(v_a_2608_, 0);
v_opts_2621_ = lean_ctor_get(v_a_2608_, 3);
v___x_2622_ = lean_box(0);
lean_inc(v_kind_2609_);
lean_inc_ref(v_opts_2621_);
lean_inc_ref(v_env_2620_);
v___x_2623_ = lean_apply_3(v_provider_2616_, v_env_2620_, v_opts_2621_, v_kind_2609_);
if (!lean_is_scalar(v___x_2623_))
{
lean_object* v___x_2628_; lean_object* v___x_2630_; 
lean_dec(v_kind_2609_);
v___x_2628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2628_, 0, v___x_2623_);
if (v_isShared_2619_ == 0)
{
lean_ctor_set(v___x_2618_, 1, v___x_2622_);
lean_ctor_set(v___x_2618_, 0, v___x_2628_);
v___x_2630_ = v___x_2618_;
goto v_reusejp_2629_;
}
else
{
lean_object* v_reuseFailAlloc_2631_; 
v_reuseFailAlloc_2631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2631_, 0, v___x_2628_);
lean_ctor_set(v_reuseFailAlloc_2631_, 1, v___x_2622_);
v___x_2630_ = v_reuseFailAlloc_2631_;
goto v_reusejp_2629_;
}
v_reusejp_2629_:
{
return v___x_2630_;
}
}
else
{
lean_object* v___x_2624_; size_t v___x_2625_; size_t v___x_2626_; 
lean_del_object(v___x_2618_);
v___x_2624_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___closed__0));
v___x_2625_ = ((size_t)1ULL);
v___x_2626_ = lean_usize_add(v_i_2612_, v___x_2625_);
v_i_2612_ = v___x_2626_;
v_b_2613_ = v___x_2624_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___boxed(lean_object* v_a_2634_, lean_object* v_kind_2635_, lean_object* v_as_2636_, lean_object* v_sz_2637_, lean_object* v_i_2638_, lean_object* v_b_2639_){
_start:
{
size_t v_sz_boxed_2640_; size_t v_i_boxed_2641_; lean_object* v_res_2642_; 
v_sz_boxed_2640_ = lean_unbox_usize(v_sz_2637_);
lean_dec(v_sz_2637_);
v_i_boxed_2641_ = lean_unbox_usize(v_i_2638_);
lean_dec(v_i_2638_);
v_res_2642_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0(v_a_2634_, v_kind_2635_, v_as_2636_, v_sz_boxed_2640_, v_i_boxed_2641_, v_b_2639_);
lean_dec_ref(v_b_2639_);
lean_dec_ref(v_as_2636_);
lean_dec_ref(v_a_2634_);
return v_res_2642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getFormatterForKind_x3f(lean_object* v_kind_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_){
_start:
{
lean_object* v_env_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; size_t v_sz_2650_; size_t v___x_2651_; lean_object* v___x_2652_; lean_object* v_fst_2653_; lean_object* v___x_2655_; uint8_t v_isShared_2656_; uint8_t v_isSharedCheck_2664_; 
v_env_2646_ = lean_ctor_get(v_a_2644_, 0);
v___x_2647_ = l_Lean_Fmt_getFmtProviders(v_env_2646_);
v___x_2648_ = lean_box(0);
v___x_2649_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___closed__0));
v_sz_2650_ = lean_array_size(v___x_2647_);
v___x_2651_ = ((size_t)0ULL);
v___x_2652_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0(v_a_2644_, v_kind_2643_, v___x_2647_, v_sz_2650_, v___x_2651_, v___x_2649_);
lean_dec_ref(v___x_2647_);
v_fst_2653_ = lean_ctor_get(v___x_2652_, 0);
v_isSharedCheck_2664_ = !lean_is_exclusive(v___x_2652_);
if (v_isSharedCheck_2664_ == 0)
{
lean_object* v_unused_2665_; 
v_unused_2665_ = lean_ctor_get(v___x_2652_, 1);
lean_dec(v_unused_2665_);
v___x_2655_ = v___x_2652_;
v_isShared_2656_ = v_isSharedCheck_2664_;
goto v_resetjp_2654_;
}
else
{
lean_inc(v_fst_2653_);
lean_dec(v___x_2652_);
v___x_2655_ = lean_box(0);
v_isShared_2656_ = v_isSharedCheck_2664_;
goto v_resetjp_2654_;
}
v_resetjp_2654_:
{
if (!lean_is_scalar(v_fst_2653_))
{
lean_object* v_val_2660_; lean_object* v___x_2662_; 
v_val_2660_ = lean_ctor_get(v_fst_2653_, 0);
lean_inc(v_val_2660_);
lean_dec_ref_known(v_fst_2653_, 1);
if (v_isShared_2656_ == 0)
{
lean_ctor_set(v___x_2655_, 1, v_a_2645_);
lean_ctor_set(v___x_2655_, 0, v_val_2660_);
v___x_2662_ = v___x_2655_;
goto v_reusejp_2661_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v_val_2660_);
lean_ctor_set(v_reuseFailAlloc_2663_, 1, v_a_2645_);
v___x_2662_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2661_;
}
v_reusejp_2661_:
{
return v___x_2662_;
}
}
else
{
lean_object* v___x_2658_; 
if (v_isShared_2656_ == 0)
{
lean_ctor_set(v___x_2655_, 1, v_a_2645_);
lean_ctor_set(v___x_2655_, 0, v___x_2648_);
v___x_2658_ = v___x_2655_;
goto v_reusejp_2657_;
}
else
{
lean_object* v_reuseFailAlloc_2659_; 
v_reuseFailAlloc_2659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2659_, 0, v___x_2648_);
lean_ctor_set(v_reuseFailAlloc_2659_, 1, v_a_2645_);
v___x_2658_ = v_reuseFailAlloc_2659_;
goto v_reusejp_2657_;
}
v_reusejp_2657_:
{
return v___x_2658_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getFormatterForKind_x3f___boxed(lean_object* v_kind_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_){
_start:
{
lean_object* v_res_2669_; 
v_res_2669_ = l_Lean_Fmt_getFormatterForKind_x3f(v_kind_2666_, v_a_2667_, v_a_2668_);
lean_dec_ref(v_a_2667_);
return v_res_2669_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt(lean_object* v_stx_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_){
_start:
{
switch(lean_obj_tag(v_stx_2670_))
{
case 0:
{
lean_object* v___x_2673_; lean_object* v___x_2674_; 
v___x_2673_ = l_Lean_Fmt_TaggedDoc_failure;
v___x_2674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2674_, 0, v___x_2673_);
lean_ctor_set(v___x_2674_, 1, v_a_2672_);
return v___x_2674_;
}
case 1:
{
lean_object* v_kind_2675_; lean_object* v___x_2676_; lean_object* v_a_2677_; 
lean_inc_ref(v_stx_2670_);
v_kind_2675_ = l_Lean_Syntax_getKind(v_stx_2670_);
lean_inc(v_kind_2675_);
v___x_2676_ = l_Lean_Fmt_getFormatterForKind_x3f(v_kind_2675_, v_a_2671_, v_a_2672_);
v_a_2677_ = lean_ctor_get(v___x_2676_, 0);
if (lean_obj_tag(v_a_2677_) == 1)
{
lean_object* v_val_2678_; lean_object* v_a_2679_; lean_object* v_fst_2680_; lean_object* v_snd_2681_; lean_object* v___x_2682_; 
lean_dec(v_kind_2675_);
v_val_2678_ = lean_ctor_get(v_a_2677_, 0);
lean_inc(v_val_2678_);
v_a_2679_ = lean_ctor_get(v___x_2676_, 1);
lean_inc(v_a_2679_);
lean_dec_ref(v___x_2676_);
v_fst_2680_ = lean_ctor_get(v_val_2678_, 0);
lean_inc(v_fst_2680_);
v_snd_2681_ = lean_ctor_get(v_val_2678_, 1);
lean_inc(v_snd_2681_);
lean_dec(v_val_2678_);
v___x_2682_ = l_Lean_Fmt_fmtWith(v_snd_2681_, v_fst_2680_, v_stx_2670_, v_a_2671_, v_a_2679_);
return v___x_2682_;
}
else
{
lean_object* v_a_2683_; uint8_t v___x_2684_; lean_object* v___x_2685_; 
v_a_2683_ = lean_ctor_get(v___x_2676_, 1);
lean_inc(v_a_2683_);
lean_dec_ref(v___x_2676_);
v___x_2684_ = 1;
lean_inc_ref(v_stx_2670_);
v___x_2685_ = l_Lean_Fmt_fmtRaw(v___x_2684_, v_stx_2670_, v_a_2671_, v_a_2683_);
if (lean_ptr_tag(v___x_2685_) == 0)
{
lean_object* v_a_2686_; lean_object* v_a_2687_; uint8_t v___x_2688_; lean_object* v___x_2689_; 
v_a_2686_ = lean_ctor_get(v___x_2685_, 0);
v_a_2687_ = lean_ctor_get(v___x_2685_, 1);
lean_inc(v_a_2687_);
v___x_2688_ = 0;
v___x_2689_ = l_Lean_Syntax_getRange_x3f(v_stx_2670_, v___x_2688_);
lean_dec_ref_known(v_stx_2670_, 3);
if (lean_obj_tag(v___x_2689_) == 1)
{
lean_object* v___x_2691_; uint8_t v_isShared_2692_; uint8_t v_isSharedCheck_2711_; 
lean_inc(v_a_2686_);
v_isSharedCheck_2711_ = !lean_is_exclusive(v___x_2685_);
if (v_isSharedCheck_2711_ == 0)
{
lean_object* v_unused_2712_; lean_object* v_unused_2713_; 
v_unused_2712_ = lean_ctor_get(v___x_2685_, 1);
lean_dec(v_unused_2712_);
v_unused_2713_ = lean_ctor_get(v___x_2685_, 0);
lean_dec(v_unused_2713_);
v___x_2691_ = v___x_2685_;
v_isShared_2692_ = v_isSharedCheck_2711_;
goto v_resetjp_2690_;
}
else
{
lean_dec(v___x_2685_);
v___x_2691_ = lean_box(0);
v_isShared_2692_ = v_isSharedCheck_2711_;
goto v_resetjp_2690_;
}
v_resetjp_2690_:
{
lean_object* v_val_2693_; lean_object* v_toBacktrackableState_2694_; lean_object* v_shareCommonState_2695_; lean_object* v_freshTagId_2696_; lean_object* v_missingFormatters_2697_; lean_object* v_partialFormatters_2698_; lean_object* v_missingChoiceResolutions_2699_; lean_object* v___x_2701_; uint8_t v_isShared_2702_; uint8_t v_isSharedCheck_2710_; 
v_val_2693_ = lean_ctor_get(v___x_2689_, 0);
lean_inc(v_val_2693_);
lean_dec_ref_known(v___x_2689_, 1);
v_toBacktrackableState_2694_ = lean_ctor_get(v_a_2687_, 0);
v_shareCommonState_2695_ = lean_ctor_get(v_a_2687_, 1);
v_freshTagId_2696_ = lean_ctor_get(v_a_2687_, 2);
v_missingFormatters_2697_ = lean_ctor_get(v_a_2687_, 3);
v_partialFormatters_2698_ = lean_ctor_get(v_a_2687_, 4);
v_missingChoiceResolutions_2699_ = lean_ctor_get(v_a_2687_, 5);
v_isSharedCheck_2710_ = !lean_is_exclusive(v_a_2687_);
if (v_isSharedCheck_2710_ == 0)
{
v___x_2701_ = v_a_2687_;
v_isShared_2702_ = v_isSharedCheck_2710_;
goto v_resetjp_2700_;
}
else
{
lean_inc(v_missingChoiceResolutions_2699_);
lean_inc(v_partialFormatters_2698_);
lean_inc(v_missingFormatters_2697_);
lean_inc(v_freshTagId_2696_);
lean_inc(v_shareCommonState_2695_);
lean_inc(v_toBacktrackableState_2694_);
lean_dec(v_a_2687_);
v___x_2701_ = lean_box(0);
v_isShared_2702_ = v_isSharedCheck_2710_;
goto v_resetjp_2700_;
}
v_resetjp_2700_:
{
lean_object* v___x_2703_; lean_object* v___x_2705_; 
v___x_2703_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_missingFormatters_2697_, v_val_2693_, v_kind_2675_);
if (v_isShared_2702_ == 0)
{
lean_ctor_set(v___x_2701_, 3, v___x_2703_);
v___x_2705_ = v___x_2701_;
goto v_reusejp_2704_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v_toBacktrackableState_2694_);
lean_ctor_set(v_reuseFailAlloc_2709_, 1, v_shareCommonState_2695_);
lean_ctor_set(v_reuseFailAlloc_2709_, 2, v_freshTagId_2696_);
lean_ctor_set(v_reuseFailAlloc_2709_, 3, v___x_2703_);
lean_ctor_set(v_reuseFailAlloc_2709_, 4, v_partialFormatters_2698_);
lean_ctor_set(v_reuseFailAlloc_2709_, 5, v_missingChoiceResolutions_2699_);
v___x_2705_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2704_;
}
v_reusejp_2704_:
{
lean_object* v___x_2707_; 
if (v_isShared_2692_ == 0)
{
lean_ctor_set(v___x_2691_, 1, v___x_2705_);
v___x_2707_ = v___x_2691_;
goto v_reusejp_2706_;
}
else
{
lean_object* v_reuseFailAlloc_2708_; 
v_reuseFailAlloc_2708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2708_, 0, v_a_2686_);
lean_ctor_set(v_reuseFailAlloc_2708_, 1, v___x_2705_);
v___x_2707_ = v_reuseFailAlloc_2708_;
goto v_reusejp_2706_;
}
v_reusejp_2706_:
{
return v___x_2707_;
}
}
}
}
}
else
{
lean_dec(v___x_2689_);
lean_dec(v_a_2687_);
lean_dec(v_kind_2675_);
return v___x_2685_;
}
}
else
{
lean_dec(v_kind_2675_);
lean_dec_ref_known(v_stx_2670_, 3);
return v___x_2685_;
}
}
}
case 2:
{
lean_object* v_val_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
v_val_2714_ = lean_ctor_get(v_stx_2670_, 1);
lean_inc_ref(v_val_2714_);
v___x_2715_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(v_val_2714_);
v___x_2716_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_2715_, v_stx_2670_, v_a_2672_);
lean_dec_ref_known(v_stx_2670_, 2);
return v___x_2716_;
}
case 3:
{
lean_object* v_rawVal_2717_; lean_object* v_str_2718_; lean_object* v_startPos_2719_; lean_object* v_stopPos_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; 
v_rawVal_2717_ = lean_ctor_get(v_stx_2670_, 1);
v_str_2718_ = lean_ctor_get(v_rawVal_2717_, 0);
v_startPos_2719_ = lean_ctor_get(v_rawVal_2717_, 1);
v_stopPos_2720_ = lean_ctor_get(v_rawVal_2717_, 2);
v___x_2721_ = lean_string_utf8_extract(v_str_2718_, v_startPos_2719_, v_stopPos_2720_);
v___x_2722_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(v___x_2721_);
v___x_2723_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_2722_, v_stx_2670_, v_a_2672_);
lean_dec_ref_known(v_stx_2670_, 4);
return v___x_2723_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt___boxed(lean_object* v_stx_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_){
_start:
{
lean_object* v_res_2727_; 
v_res_2727_ = l_Lean_Fmt_fmt(v_stx_2724_, v_a_2725_, v_a_2726_);
lean_dec_ref(v_a_2725_);
return v_res_2727_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(lean_object* v_x_2728_, lean_object* v_x_2729_){
_start:
{
lean_object* v_aPtr_2730_; lean_object* v_aPtr_2731_; lean_object* v_bPtr_2732_; lean_object* v_bPtr_2733_; size_t v_ptr_2734_; size_t v_ptr_2735_; uint8_t v___x_2736_; 
v_aPtr_2730_ = lean_ctor_get(v_x_2728_, 0);
v_aPtr_2731_ = lean_ctor_get(v_x_2729_, 0);
v_bPtr_2732_ = lean_ctor_get(v_x_2728_, 1);
v_bPtr_2733_ = lean_ctor_get(v_x_2729_, 1);
v_ptr_2734_ = lean_ctor_get_usize(v_aPtr_2730_, 1);
v_ptr_2735_ = lean_ctor_get_usize(v_aPtr_2731_, 1);
v___x_2736_ = lean_usize_dec_eq(v_ptr_2734_, v_ptr_2735_);
if (v___x_2736_ == 0)
{
return v___x_2736_;
}
else
{
size_t v_ptr_2737_; size_t v_ptr_2738_; uint8_t v___x_2739_; 
v_ptr_2737_ = lean_ctor_get_usize(v_bPtr_2732_, 1);
v_ptr_2738_ = lean_ctor_get_usize(v_bPtr_2733_, 1);
v___x_2739_ = lean_usize_dec_eq(v_ptr_2737_, v_ptr_2738_);
return v___x_2739_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9___boxed(lean_object* v_x_2740_, lean_object* v_x_2741_){
_start:
{
uint8_t v_res_2742_; lean_object* v_r_2743_; 
v_res_2742_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_x_2740_, v_x_2741_);
lean_dec_ref(v_x_2741_);
lean_dec_ref(v_x_2740_);
v_r_2743_ = lean_box(v_res_2742_);
return v_r_2743_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(lean_object* v_a_2744_, lean_object* v_b_2745_, lean_object* v_x_2746_){
_start:
{
if (!lean_is_scalar(v_x_2746_))
{
lean_object* v_key_2747_; lean_object* v_value_2748_; lean_object* v_tail_2749_; lean_object* v___x_2751_; uint8_t v_isShared_2752_; uint8_t v_isSharedCheck_2761_; 
v_key_2747_ = lean_ctor_get(v_x_2746_, 0);
v_value_2748_ = lean_ctor_get(v_x_2746_, 1);
v_tail_2749_ = lean_ctor_get(v_x_2746_, 2);
v_isSharedCheck_2761_ = !lean_is_exclusive(v_x_2746_);
if (v_isSharedCheck_2761_ == 0)
{
v___x_2751_ = v_x_2746_;
v_isShared_2752_ = v_isSharedCheck_2761_;
goto v_resetjp_2750_;
}
else
{
lean_inc(v_tail_2749_);
lean_inc(v_value_2748_);
lean_inc(v_key_2747_);
lean_dec(v_x_2746_);
v___x_2751_ = lean_box(0);
v_isShared_2752_ = v_isSharedCheck_2761_;
goto v_resetjp_2750_;
}
v_resetjp_2750_:
{
uint8_t v___x_2753_; 
v___x_2753_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2747_, v_a_2744_);
if (v___x_2753_ == 0)
{
lean_object* v___x_2754_; lean_object* v___x_2756_; 
v___x_2754_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_2744_, v_b_2745_, v_tail_2749_);
if (v_isShared_2752_ == 0)
{
lean_ctor_set(v___x_2751_, 2, v___x_2754_);
v___x_2756_ = v___x_2751_;
goto v_reusejp_2755_;
}
else
{
lean_object* v_reuseFailAlloc_2757_; 
v_reuseFailAlloc_2757_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2757_, 0, v_key_2747_);
lean_ctor_set(v_reuseFailAlloc_2757_, 1, v_value_2748_);
lean_ctor_set(v_reuseFailAlloc_2757_, 2, v___x_2754_);
v___x_2756_ = v_reuseFailAlloc_2757_;
goto v_reusejp_2755_;
}
v_reusejp_2755_:
{
return v___x_2756_;
}
}
else
{
lean_object* v___x_2759_; 
lean_dec(v_value_2748_);
lean_dec(v_key_2747_);
if (v_isShared_2752_ == 0)
{
lean_ctor_set(v___x_2751_, 1, v_b_2745_);
lean_ctor_set(v___x_2751_, 0, v_a_2744_);
v___x_2759_ = v___x_2751_;
goto v_reusejp_2758_;
}
else
{
lean_object* v_reuseFailAlloc_2760_; 
v_reuseFailAlloc_2760_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2760_, 0, v_a_2744_);
lean_ctor_set(v_reuseFailAlloc_2760_, 1, v_b_2745_);
lean_ctor_set(v_reuseFailAlloc_2760_, 2, v_tail_2749_);
v___x_2759_ = v_reuseFailAlloc_2760_;
goto v_reusejp_2758_;
}
v_reusejp_2758_:
{
return v___x_2759_;
}
}
}
}
else
{
lean_dec(v_b_2745_);
lean_dec_ref(v_a_2744_);
return v_x_2746_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(lean_object* v_x_2762_, lean_object* v_x_2763_){
_start:
{
if (!lean_is_scalar(v_x_2763_))
{
lean_object* v_key_2764_; lean_object* v_value_2765_; lean_object* v_tail_2766_; lean_object* v___x_2768_; uint8_t v_isShared_2769_; uint8_t v_isSharedCheck_2789_; 
v_key_2764_ = lean_ctor_get(v_x_2763_, 0);
v_value_2765_ = lean_ctor_get(v_x_2763_, 1);
v_tail_2766_ = lean_ctor_get(v_x_2763_, 2);
v_isSharedCheck_2789_ = !lean_is_exclusive(v_x_2763_);
if (v_isSharedCheck_2789_ == 0)
{
v___x_2768_ = v_x_2763_;
v_isShared_2769_ = v_isSharedCheck_2789_;
goto v_resetjp_2767_;
}
else
{
lean_inc(v_tail_2766_);
lean_inc(v_value_2765_);
lean_inc(v_key_2764_);
lean_dec(v_x_2763_);
v___x_2768_ = lean_box(0);
v_isShared_2769_ = v_isSharedCheck_2789_;
goto v_resetjp_2767_;
}
v_resetjp_2767_:
{
lean_object* v___x_2770_; uint64_t v___x_2771_; uint64_t v___x_2772_; uint64_t v___x_2773_; uint64_t v_fold_2774_; uint64_t v___x_2775_; uint64_t v___x_2776_; uint64_t v___x_2777_; size_t v___x_2778_; size_t v___x_2779_; size_t v___x_2780_; size_t v___x_2781_; size_t v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2785_; 
v___x_2770_ = lean_array_get_size(v_x_2762_);
v___x_2771_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_key_2764_);
v___x_2772_ = 32ULL;
v___x_2773_ = lean_uint64_shift_right(v___x_2771_, v___x_2772_);
v_fold_2774_ = lean_uint64_xor(v___x_2771_, v___x_2773_);
v___x_2775_ = 16ULL;
v___x_2776_ = lean_uint64_shift_right(v_fold_2774_, v___x_2775_);
v___x_2777_ = lean_uint64_xor(v_fold_2774_, v___x_2776_);
v___x_2778_ = lean_uint64_to_usize(v___x_2777_);
v___x_2779_ = lean_usize_of_nat(v___x_2770_);
v___x_2780_ = ((size_t)1ULL);
v___x_2781_ = lean_usize_sub(v___x_2779_, v___x_2780_);
v___x_2782_ = lean_usize_land(v___x_2778_, v___x_2781_);
v___x_2783_ = lean_array_uget_borrowed(v_x_2762_, v___x_2782_);
lean_inc(v___x_2783_);
if (v_isShared_2769_ == 0)
{
lean_ctor_set(v___x_2768_, 2, v___x_2783_);
v___x_2785_ = v___x_2768_;
goto v_reusejp_2784_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v_key_2764_);
lean_ctor_set(v_reuseFailAlloc_2788_, 1, v_value_2765_);
lean_ctor_set(v_reuseFailAlloc_2788_, 2, v___x_2783_);
v___x_2785_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2784_;
}
v_reusejp_2784_:
{
lean_object* v___x_2786_; 
v___x_2786_ = lean_array_uset(v_x_2762_, v___x_2782_, v___x_2785_);
v_x_2762_ = v___x_2786_;
v_x_2763_ = v_tail_2766_;
goto _start;
}
}
}
else
{
return v_x_2762_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(lean_object* v_i_2790_, lean_object* v_source_2791_, lean_object* v_target_2792_){
_start:
{
lean_object* v___x_2793_; uint8_t v___x_2794_; 
v___x_2793_ = lean_array_get_size(v_source_2791_);
v___x_2794_ = lean_nat_dec_lt(v_i_2790_, v___x_2793_);
if (v___x_2794_ == 0)
{
lean_dec_ref(v_source_2791_);
lean_dec(v_i_2790_);
return v_target_2792_;
}
else
{
lean_object* v_xs_2795_; lean_object* v_es_2796_; lean_object* v___x_2797_; lean_object* v_source_2798_; lean_object* v_target_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; 
v_xs_2795_ = lean_ensure_exclusive_array(v_source_2791_);
v_es_2796_ = lean_array_fget_borrowed(v_xs_2795_, v_i_2790_);
v___x_2797_ = lean_box(0);
v_source_2798_ = lean_array_fset_exclusive_no_dec(v_xs_2795_, v_i_2790_, v___x_2797_);
v_target_2799_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(v_target_2792_, v_es_2796_);
v___x_2800_ = lean_unsigned_to_nat(1u);
v___x_2801_ = lean_nat_add(v_i_2790_, v___x_2800_);
lean_dec(v_i_2790_);
v_i_2790_ = v___x_2801_;
v_source_2791_ = v_source_2798_;
v_target_2792_ = v_target_2799_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(lean_object* v_data_2803_){
_start:
{
lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v_nbuckets_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; 
v___x_2804_ = lean_array_get_size(v_data_2803_);
v___x_2805_ = lean_unsigned_to_nat(2u);
v_nbuckets_2806_ = lean_nat_mul(v___x_2804_, v___x_2805_);
v___x_2807_ = lean_unsigned_to_nat(0u);
v___x_2808_ = lean_box(0);
v___x_2809_ = lean_mk_array(v_nbuckets_2806_, v___x_2808_);
v___x_2810_ = lean_array_propagate_mark(v_data_2803_, v___x_2809_);
v___x_2811_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(v___x_2807_, v_data_2803_, v___x_2810_);
return v___x_2811_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(lean_object* v_a_2812_, lean_object* v_x_2813_){
_start:
{
if (!lean_is_scalar(v_x_2813_))
{
lean_object* v_key_2815_; lean_object* v_tail_2816_; uint8_t v___x_2817_; 
v_key_2815_ = lean_ctor_get(v_x_2813_, 0);
v_tail_2816_ = lean_ctor_get(v_x_2813_, 2);
v___x_2817_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2815_, v_a_2812_);
if (v___x_2817_ == 0)
{
v_x_2813_ = v_tail_2816_;
goto _start;
}
else
{
return v___x_2817_;
}
}
else
{
uint8_t v___x_2814_; 
v___x_2814_ = 0;
return v___x_2814_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg___boxed(lean_object* v_a_2819_, lean_object* v_x_2820_){
_start:
{
uint8_t v_res_2821_; lean_object* v_r_2822_; 
v_res_2821_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_2819_, v_x_2820_);
lean_dec(v_x_2820_);
lean_dec_ref(v_a_2819_);
v_r_2822_ = lean_box(v_res_2821_);
return v_r_2822_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(lean_object* v_m_2823_, lean_object* v_a_2824_, lean_object* v_b_2825_){
_start:
{
lean_object* v_size_2826_; lean_object* v_buckets_2827_; lean_object* v___x_2829_; uint8_t v_isShared_2830_; uint8_t v_isSharedCheck_2870_; 
v_size_2826_ = lean_ctor_get(v_m_2823_, 0);
v_buckets_2827_ = lean_ctor_get(v_m_2823_, 1);
v_isSharedCheck_2870_ = !lean_is_exclusive(v_m_2823_);
if (v_isSharedCheck_2870_ == 0)
{
v___x_2829_ = v_m_2823_;
v_isShared_2830_ = v_isSharedCheck_2870_;
goto v_resetjp_2828_;
}
else
{
lean_inc(v_buckets_2827_);
lean_inc(v_size_2826_);
lean_dec(v_m_2823_);
v___x_2829_ = lean_box(0);
v_isShared_2830_ = v_isSharedCheck_2870_;
goto v_resetjp_2828_;
}
v_resetjp_2828_:
{
lean_object* v___x_2831_; uint64_t v___x_2832_; uint64_t v___x_2833_; uint64_t v___x_2834_; uint64_t v_fold_2835_; uint64_t v___x_2836_; uint64_t v___x_2837_; uint64_t v___x_2838_; size_t v___x_2839_; size_t v___x_2840_; size_t v___x_2841_; size_t v___x_2842_; size_t v___x_2843_; lean_object* v_bkt_2844_; uint8_t v___x_2845_; 
v___x_2831_ = lean_array_get_size(v_buckets_2827_);
v___x_2832_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_a_2824_);
v___x_2833_ = 32ULL;
v___x_2834_ = lean_uint64_shift_right(v___x_2832_, v___x_2833_);
v_fold_2835_ = lean_uint64_xor(v___x_2832_, v___x_2834_);
v___x_2836_ = 16ULL;
v___x_2837_ = lean_uint64_shift_right(v_fold_2835_, v___x_2836_);
v___x_2838_ = lean_uint64_xor(v_fold_2835_, v___x_2837_);
v___x_2839_ = lean_uint64_to_usize(v___x_2838_);
v___x_2840_ = lean_usize_of_nat(v___x_2831_);
v___x_2841_ = ((size_t)1ULL);
v___x_2842_ = lean_usize_sub(v___x_2840_, v___x_2841_);
v___x_2843_ = lean_usize_land(v___x_2839_, v___x_2842_);
v_bkt_2844_ = lean_array_uget_borrowed(v_buckets_2827_, v___x_2843_);
v___x_2845_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_2824_, v_bkt_2844_);
if (v___x_2845_ == 0)
{
lean_object* v___x_2846_; lean_object* v_size_x27_2847_; lean_object* v___x_2848_; lean_object* v_buckets_x27_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; uint8_t v___x_2855_; 
v___x_2846_ = lean_unsigned_to_nat(1u);
v_size_x27_2847_ = lean_nat_add(v_size_2826_, v___x_2846_);
lean_dec(v_size_2826_);
lean_inc(v_bkt_2844_);
v___x_2848_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2848_, 0, v_a_2824_);
lean_ctor_set(v___x_2848_, 1, v_b_2825_);
lean_ctor_set(v___x_2848_, 2, v_bkt_2844_);
v_buckets_x27_2849_ = lean_array_uset(v_buckets_2827_, v___x_2843_, v___x_2848_);
v___x_2850_ = lean_unsigned_to_nat(4u);
v___x_2851_ = lean_nat_mul(v_size_x27_2847_, v___x_2850_);
v___x_2852_ = lean_unsigned_to_nat(3u);
v___x_2853_ = lean_nat_div(v___x_2851_, v___x_2852_);
lean_dec(v___x_2851_);
v___x_2854_ = lean_array_get_size(v_buckets_x27_2849_);
v___x_2855_ = lean_nat_dec_le(v___x_2853_, v___x_2854_);
lean_dec(v___x_2853_);
if (v___x_2855_ == 0)
{
lean_object* v_val_2856_; lean_object* v___x_2858_; 
v_val_2856_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(v_buckets_x27_2849_);
if (v_isShared_2830_ == 0)
{
lean_ctor_set(v___x_2829_, 1, v_val_2856_);
lean_ctor_set(v___x_2829_, 0, v_size_x27_2847_);
v___x_2858_ = v___x_2829_;
goto v_reusejp_2857_;
}
else
{
lean_object* v_reuseFailAlloc_2859_; 
v_reuseFailAlloc_2859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2859_, 0, v_size_x27_2847_);
lean_ctor_set(v_reuseFailAlloc_2859_, 1, v_val_2856_);
v___x_2858_ = v_reuseFailAlloc_2859_;
goto v_reusejp_2857_;
}
v_reusejp_2857_:
{
return v___x_2858_;
}
}
else
{
lean_object* v___x_2861_; 
if (v_isShared_2830_ == 0)
{
lean_ctor_set(v___x_2829_, 1, v_buckets_x27_2849_);
lean_ctor_set(v___x_2829_, 0, v_size_x27_2847_);
v___x_2861_ = v___x_2829_;
goto v_reusejp_2860_;
}
else
{
lean_object* v_reuseFailAlloc_2862_; 
v_reuseFailAlloc_2862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2862_, 0, v_size_x27_2847_);
lean_ctor_set(v_reuseFailAlloc_2862_, 1, v_buckets_x27_2849_);
v___x_2861_ = v_reuseFailAlloc_2862_;
goto v_reusejp_2860_;
}
v_reusejp_2860_:
{
return v___x_2861_;
}
}
}
else
{
lean_object* v___x_2863_; lean_object* v_buckets_x27_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2868_; 
lean_inc(v_bkt_2844_);
v___x_2863_ = lean_box(0);
v_buckets_x27_2864_ = lean_array_uset(v_buckets_2827_, v___x_2843_, v___x_2863_);
v___x_2865_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_2824_, v_b_2825_, v_bkt_2844_);
v___x_2866_ = lean_array_uset(v_buckets_x27_2864_, v___x_2843_, v___x_2865_);
if (v_isShared_2830_ == 0)
{
lean_ctor_set(v___x_2829_, 1, v___x_2866_);
v___x_2868_ = v___x_2829_;
goto v_reusejp_2867_;
}
else
{
lean_object* v_reuseFailAlloc_2869_; 
v_reuseFailAlloc_2869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2869_, 0, v_size_2826_);
lean_ctor_set(v_reuseFailAlloc_2869_, 1, v___x_2866_);
v___x_2868_ = v_reuseFailAlloc_2869_;
goto v_reusejp_2867_;
}
v_reusejp_2867_:
{
return v___x_2868_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(lean_object* v_a_2871_, lean_object* v_x_2872_){
_start:
{
if (!lean_is_scalar(v_x_2872_))
{
lean_object* v_key_2874_; lean_object* v_value_2875_; lean_object* v_tail_2876_; uint8_t v___x_2877_; 
v_key_2874_ = lean_ctor_get(v_x_2872_, 0);
v_value_2875_ = lean_ctor_get(v_x_2872_, 1);
v_tail_2876_ = lean_ctor_get(v_x_2872_, 2);
v___x_2877_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2874_, v_a_2871_);
if (v___x_2877_ == 0)
{
v_x_2872_ = v_tail_2876_;
goto _start;
}
else
{
lean_object* v___x_2879_; 
lean_inc(v_value_2875_);
v___x_2879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2879_, 0, v_value_2875_);
return v___x_2879_;
}
}
else
{
lean_object* v___x_2873_; 
v___x_2873_ = lean_box(0);
return v___x_2873_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg___boxed(lean_object* v_a_2880_, lean_object* v_x_2881_){
_start:
{
lean_object* v_res_2882_; 
v_res_2882_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_2880_, v_x_2881_);
lean_dec(v_x_2881_);
lean_dec_ref(v_a_2880_);
return v_res_2882_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(lean_object* v_m_2883_, lean_object* v_a_2884_){
_start:
{
lean_object* v_buckets_2885_; lean_object* v___x_2886_; uint64_t v___x_2887_; uint64_t v___x_2888_; uint64_t v___x_2889_; uint64_t v_fold_2890_; uint64_t v___x_2891_; uint64_t v___x_2892_; uint64_t v___x_2893_; size_t v___x_2894_; size_t v___x_2895_; size_t v___x_2896_; size_t v___x_2897_; size_t v___x_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; 
v_buckets_2885_ = lean_ctor_get(v_m_2883_, 1);
v___x_2886_ = lean_array_get_size(v_buckets_2885_);
v___x_2887_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_a_2884_);
v___x_2888_ = 32ULL;
v___x_2889_ = lean_uint64_shift_right(v___x_2887_, v___x_2888_);
v_fold_2890_ = lean_uint64_xor(v___x_2887_, v___x_2889_);
v___x_2891_ = 16ULL;
v___x_2892_ = lean_uint64_shift_right(v_fold_2890_, v___x_2891_);
v___x_2893_ = lean_uint64_xor(v_fold_2890_, v___x_2892_);
v___x_2894_ = lean_uint64_to_usize(v___x_2893_);
v___x_2895_ = lean_usize_of_nat(v___x_2886_);
v___x_2896_ = ((size_t)1ULL);
v___x_2897_ = lean_usize_sub(v___x_2895_, v___x_2896_);
v___x_2898_ = lean_usize_land(v___x_2894_, v___x_2897_);
v___x_2899_ = lean_array_uget_borrowed(v_buckets_2885_, v___x_2898_);
v___x_2900_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_2884_, v___x_2899_);
return v___x_2900_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_2901_, lean_object* v_a_2902_){
_start:
{
lean_object* v_res_2903_; 
v_res_2903_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_m_2901_, v_a_2902_);
lean_dec_ref(v_a_2902_);
lean_dec_ref(v_m_2901_);
return v_res_2903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__2(lean_object* v_a_2904_, lean_object* v_b_2905_, lean_object* v_a_2906_){
_start:
{
lean_object* v___y_2908_; lean_object* v_da1_2913_; lean_object* v_da2_2914_; lean_object* v_db1_2915_; lean_object* v_db2_2916_; lean_object* v___y_2917_; lean_object* v_sa_2924_; lean_object* v_sb_2925_; lean_object* v___y_2926_; 
switch(lean_obj_tag(v_a_2904_))
{
case 0:
{
if (lean_obj_tag(v_b_2905_) == 0)
{
uint8_t v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; 
v___x_2934_ = 1;
v___x_2935_ = lean_box(v___x_2934_);
v___x_2936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2936_, 0, v___x_2935_);
lean_ctor_set(v___x_2936_, 1, v_a_2906_);
return v___x_2936_;
}
else
{
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 1:
{
if (lean_obj_tag(v_b_2905_) == 1)
{
lean_object* v_f_2937_; lean_object* v_f_2938_; 
v_f_2937_ = lean_ctor_get(v_a_2904_, 1);
lean_inc_ref(v_f_2937_);
lean_dec_ref_known(v_a_2904_, 2);
v_f_2938_ = lean_ctor_get(v_b_2905_, 1);
lean_inc_ref(v_f_2938_);
lean_dec_ref_known(v_b_2905_, 2);
v_sa_2924_ = v_f_2937_;
v_sb_2925_ = v_f_2938_;
v___y_2926_ = v_a_2906_;
goto v___jp_2923_;
}
else
{
lean_dec_ref_known(v_a_2904_, 2);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 2:
{
if (lean_obj_tag(v_b_2905_) == 2)
{
lean_object* v_s_2939_; lean_object* v_s_2940_; 
v_s_2939_ = lean_ctor_get(v_a_2904_, 1);
lean_inc_ref(v_s_2939_);
lean_dec_ref_known(v_a_2904_, 2);
v_s_2940_ = lean_ctor_get(v_b_2905_, 1);
lean_inc_ref(v_s_2940_);
lean_dec_ref_known(v_b_2905_, 2);
v_sa_2924_ = v_s_2939_;
v_sb_2925_ = v_s_2940_;
v___y_2926_ = v_a_2906_;
goto v___jp_2923_;
}
else
{
lean_dec_ref_known(v_a_2904_, 2);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 3:
{
if (lean_obj_tag(v_b_2905_) == 3)
{
lean_object* v_id_2941_; lean_object* v_d_2942_; lean_object* v_id_2943_; lean_object* v_d_2944_; uint8_t v___x_2945_; 
v_id_2941_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_id_2941_);
v_d_2942_ = lean_ctor_get(v_a_2904_, 2);
lean_inc(v_d_2942_);
lean_dec_ref_known(v_a_2904_, 3);
v_id_2943_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_id_2943_);
v_d_2944_ = lean_ctor_get(v_b_2905_, 2);
lean_inc(v_d_2944_);
lean_dec_ref_known(v_b_2905_, 3);
v___x_2945_ = lean_nat_dec_eq(v_id_2941_, v_id_2943_);
lean_dec(v_id_2943_);
lean_dec(v_id_2941_);
if (v___x_2945_ == 0)
{
lean_object* v___x_2946_; lean_object* v___x_2947_; 
lean_dec(v_d_2944_);
lean_dec(v_d_2942_);
v___x_2946_ = lean_box(v___x_2945_);
v___x_2947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2947_, 0, v___x_2946_);
lean_ctor_set(v___x_2947_, 1, v_a_2906_);
return v___x_2947_;
}
else
{
lean_object* v___x_2948_; 
v___x_2948_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2942_, v_d_2944_, v_a_2906_);
return v___x_2948_;
}
}
else
{
lean_dec_ref_known(v_a_2904_, 3);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 4:
{
if (lean_obj_tag(v_b_2905_) == 4)
{
lean_object* v_d_2949_; lean_object* v_d_2950_; lean_object* v___x_2951_; 
v_d_2949_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_d_2949_);
lean_dec_ref_known(v_a_2904_, 2);
v_d_2950_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_d_2950_);
lean_dec_ref_known(v_b_2905_, 2);
v___x_2951_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2949_, v_d_2950_, v_a_2906_);
return v___x_2951_;
}
else
{
lean_dec_ref_known(v_a_2904_, 2);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 5:
{
if (lean_obj_tag(v_b_2905_) == 5)
{
lean_object* v_d_2952_; lean_object* v_d_2953_; lean_object* v___x_2954_; 
v_d_2952_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_d_2952_);
lean_dec_ref_known(v_a_2904_, 2);
v_d_2953_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_d_2953_);
lean_dec_ref_known(v_b_2905_, 2);
v___x_2954_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2952_, v_d_2953_, v_a_2906_);
return v___x_2954_;
}
else
{
lean_dec_ref_known(v_a_2904_, 2);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 6:
{
if (lean_obj_tag(v_b_2905_) == 6)
{
lean_object* v_n_2955_; uint8_t v_isCumulative_2956_; lean_object* v_d_2957_; lean_object* v_n_2958_; uint8_t v_isCumulative_2959_; lean_object* v_d_2960_; uint8_t v___x_2961_; 
v_n_2955_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_n_2955_);
v_isCumulative_2956_ = lean_ctor_get_uint8(v_a_2904_, sizeof(void*)*3 + 8);
v_d_2957_ = lean_ctor_get(v_a_2904_, 2);
lean_inc(v_d_2957_);
lean_dec_ref_known(v_a_2904_, 3);
v_n_2958_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_n_2958_);
v_isCumulative_2959_ = lean_ctor_get_uint8(v_b_2905_, sizeof(void*)*3 + 8);
v_d_2960_ = lean_ctor_get(v_b_2905_, 2);
lean_inc(v_d_2960_);
lean_dec_ref_known(v_b_2905_, 3);
v___x_2961_ = lean_nat_dec_eq(v_n_2955_, v_n_2958_);
lean_dec(v_n_2958_);
lean_dec(v_n_2955_);
if (v___x_2961_ == 0)
{
lean_dec(v_d_2960_);
lean_dec(v_d_2957_);
goto v___jp_2930_;
}
else
{
if (v_isCumulative_2959_ == 0)
{
if (v_isCumulative_2956_ == 0)
{
lean_object* v___x_2962_; 
v___x_2962_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2957_, v_d_2960_, v_a_2906_);
return v___x_2962_;
}
else
{
lean_dec(v_d_2960_);
lean_dec(v_d_2957_);
goto v___jp_2930_;
}
}
else
{
if (v_isCumulative_2956_ == 0)
{
lean_dec(v_d_2960_);
lean_dec(v_d_2957_);
goto v___jp_2930_;
}
else
{
lean_object* v___x_2963_; 
v___x_2963_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2957_, v_d_2960_, v_a_2906_);
return v___x_2963_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_2904_, 3);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 7:
{
if (lean_obj_tag(v_b_2905_) == 7)
{
lean_object* v_d_2964_; lean_object* v_d_2965_; lean_object* v___x_2966_; 
v_d_2964_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_d_2964_);
lean_dec_ref_known(v_a_2904_, 2);
v_d_2965_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_d_2965_);
lean_dec_ref_known(v_b_2905_, 2);
v___x_2966_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2964_, v_d_2965_, v_a_2906_);
return v___x_2966_;
}
else
{
lean_dec_ref_known(v_a_2904_, 2);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 8:
{
if (lean_obj_tag(v_b_2905_) == 8)
{
uint8_t v_onlyNonCumulative_2967_; 
v_onlyNonCumulative_2967_ = lean_ctor_get_uint8(v_b_2905_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2967_ == 0)
{
uint8_t v_onlyNonCumulative_2968_; 
v_onlyNonCumulative_2968_ = lean_ctor_get_uint8(v_a_2904_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2968_ == 0)
{
lean_object* v_d_2969_; lean_object* v_d_2970_; lean_object* v___x_2971_; 
v_d_2969_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_d_2969_);
lean_dec_ref_known(v_a_2904_, 2);
v_d_2970_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_d_2970_);
lean_dec_ref_known(v_b_2905_, 2);
v___x_2971_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2969_, v_d_2970_, v_a_2906_);
return v___x_2971_;
}
else
{
lean_object* v___x_2972_; lean_object* v___x_2973_; 
lean_dec_ref_known(v_b_2905_, 2);
lean_dec_ref_known(v_a_2904_, 2);
v___x_2972_ = lean_box(v_onlyNonCumulative_2967_);
v___x_2973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2973_, 0, v___x_2972_);
lean_ctor_set(v___x_2973_, 1, v_a_2906_);
return v___x_2973_;
}
}
else
{
uint8_t v_onlyNonCumulative_2974_; 
v_onlyNonCumulative_2974_ = lean_ctor_get_uint8(v_a_2904_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2974_ == 0)
{
lean_object* v___x_2975_; lean_object* v___x_2976_; 
lean_dec_ref_known(v_b_2905_, 2);
lean_dec_ref_known(v_a_2904_, 2);
v___x_2975_ = lean_box(v_onlyNonCumulative_2974_);
v___x_2976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2976_, 0, v___x_2975_);
lean_ctor_set(v___x_2976_, 1, v_a_2906_);
return v___x_2976_;
}
else
{
lean_object* v_d_2977_; lean_object* v_d_2978_; lean_object* v___x_2979_; 
v_d_2977_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_d_2977_);
lean_dec_ref_known(v_a_2904_, 2);
v_d_2978_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_d_2978_);
lean_dec_ref_known(v_b_2905_, 2);
v___x_2979_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2977_, v_d_2978_, v_a_2906_);
return v___x_2979_;
}
}
}
else
{
lean_dec_ref_known(v_a_2904_, 2);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 9:
{
if (lean_obj_tag(v_b_2905_) == 9)
{
lean_object* v_d_2980_; lean_object* v_d_2981_; lean_object* v___x_2982_; 
v_d_2980_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_d_2980_);
lean_dec_ref_known(v_a_2904_, 2);
v_d_2981_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_d_2981_);
lean_dec_ref_known(v_b_2905_, 2);
v___x_2982_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2980_, v_d_2981_, v_a_2906_);
return v___x_2982_;
}
else
{
lean_dec_ref_known(v_a_2904_, 2);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 10:
{
if (lean_obj_tag(v_b_2905_) == 10)
{
lean_object* v_d_2983_; lean_object* v_d_2984_; lean_object* v___x_2985_; 
v_d_2983_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_d_2983_);
lean_dec_ref_known(v_a_2904_, 2);
v_d_2984_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_d_2984_);
lean_dec_ref_known(v_b_2905_, 2);
v___x_2985_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2983_, v_d_2984_, v_a_2906_);
return v___x_2985_;
}
else
{
lean_dec_ref_known(v_a_2904_, 2);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 11:
{
if (lean_obj_tag(v_b_2905_) == 11)
{
lean_object* v_d_2986_; lean_object* v_d_2987_; lean_object* v___x_2988_; 
v_d_2986_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_d_2986_);
lean_dec_ref_known(v_a_2904_, 2);
v_d_2987_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_d_2987_);
lean_dec_ref_known(v_b_2905_, 2);
v___x_2988_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2986_, v_d_2987_, v_a_2906_);
return v___x_2988_;
}
else
{
lean_dec_ref_known(v_a_2904_, 2);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 12:
{
if (lean_obj_tag(v_b_2905_) == 12)
{
lean_object* v_p_2989_; lean_object* v_p_2990_; lean_object* v_d_2991_; lean_object* v_d_2992_; lean_object* v_id_2993_; lean_object* v_id_2994_; lean_object* v___x_2996_; uint8_t v_isShared_2997_; uint8_t v_isSharedCheck_3004_; 
v_p_2989_ = lean_ctor_get(v_a_2904_, 1);
lean_inc_ref(v_p_2989_);
v_p_2990_ = lean_ctor_get(v_b_2905_, 1);
lean_inc_ref(v_p_2990_);
v_d_2991_ = lean_ctor_get(v_a_2904_, 2);
lean_inc(v_d_2991_);
lean_dec_ref_known(v_a_2904_, 3);
v_d_2992_ = lean_ctor_get(v_b_2905_, 2);
lean_inc(v_d_2992_);
lean_dec_ref_known(v_b_2905_, 3);
v_id_2993_ = lean_ctor_get(v_p_2989_, 1);
lean_inc(v_id_2993_);
lean_dec_ref(v_p_2989_);
v_id_2994_ = lean_ctor_get(v_p_2990_, 1);
v_isSharedCheck_3004_ = !lean_is_exclusive(v_p_2990_);
if (v_isSharedCheck_3004_ == 0)
{
lean_object* v_unused_3005_; 
v_unused_3005_ = lean_ctor_get(v_p_2990_, 0);
lean_dec(v_unused_3005_);
v___x_2996_ = v_p_2990_;
v_isShared_2997_ = v_isSharedCheck_3004_;
goto v_resetjp_2995_;
}
else
{
lean_inc(v_id_2994_);
lean_dec(v_p_2990_);
v___x_2996_ = lean_box(0);
v_isShared_2997_ = v_isSharedCheck_3004_;
goto v_resetjp_2995_;
}
v_resetjp_2995_:
{
uint8_t v___x_2998_; 
v___x_2998_ = lean_name_eq(v_id_2993_, v_id_2994_);
lean_dec(v_id_2994_);
lean_dec(v_id_2993_);
if (v___x_2998_ == 0)
{
lean_object* v___x_2999_; lean_object* v___x_3001_; 
lean_dec(v_d_2992_);
lean_dec(v_d_2991_);
v___x_2999_ = lean_box(v___x_2998_);
if (v_isShared_2997_ == 0)
{
lean_ctor_set(v___x_2996_, 1, v_a_2906_);
lean_ctor_set(v___x_2996_, 0, v___x_2999_);
v___x_3001_ = v___x_2996_;
goto v_reusejp_3000_;
}
else
{
lean_object* v_reuseFailAlloc_3002_; 
v_reuseFailAlloc_3002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3002_, 0, v___x_2999_);
lean_ctor_set(v_reuseFailAlloc_3002_, 1, v_a_2906_);
v___x_3001_ = v_reuseFailAlloc_3002_;
goto v_reusejp_3000_;
}
v_reusejp_3000_:
{
return v___x_3001_;
}
}
else
{
lean_object* v___x_3003_; 
lean_del_object(v___x_2996_);
v___x_3003_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2991_, v_d_2992_, v_a_2906_);
return v___x_3003_;
}
}
}
else
{
lean_dec_ref_known(v_a_2904_, 3);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 13:
{
if (lean_obj_tag(v_b_2905_) == 13)
{
lean_object* v_cost_3006_; lean_object* v_d_3007_; lean_object* v_cost_3008_; lean_object* v_d_3009_; uint8_t v___x_3010_; 
v_cost_3006_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_cost_3006_);
v_d_3007_ = lean_ctor_get(v_a_2904_, 2);
lean_inc(v_d_3007_);
lean_dec_ref_known(v_a_2904_, 3);
v_cost_3008_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_cost_3008_);
v_d_3009_ = lean_ctor_get(v_b_2905_, 2);
lean_inc(v_d_3009_);
lean_dec_ref_known(v_b_2905_, 3);
v___x_3010_ = l_Lean_Fmt_instBEqDefaultCost_beq___redArg(v_cost_3006_, v_cost_3008_);
lean_dec(v_cost_3008_);
lean_dec(v_cost_3006_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; lean_object* v___x_3012_; 
lean_dec(v_d_3009_);
lean_dec(v_d_3007_);
v___x_3011_ = lean_box(v___x_3010_);
v___x_3012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3012_, 0, v___x_3011_);
lean_ctor_set(v___x_3012_, 1, v_a_2906_);
return v___x_3012_;
}
else
{
lean_object* v___x_3013_; 
v___x_3013_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3007_, v_d_3009_, v_a_2906_);
return v___x_3013_;
}
}
else
{
lean_dec_ref_known(v_a_2904_, 3);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 14:
{
if (lean_obj_tag(v_b_2905_) == 14)
{
lean_object* v_a_3014_; lean_object* v_b_3015_; lean_object* v_a_3016_; lean_object* v_b_3017_; 
v_a_3014_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_a_3014_);
v_b_3015_ = lean_ctor_get(v_a_2904_, 2);
lean_inc(v_b_3015_);
lean_dec_ref_known(v_a_2904_, 3);
v_a_3016_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_a_3016_);
v_b_3017_ = lean_ctor_get(v_b_2905_, 2);
lean_inc(v_b_3017_);
lean_dec_ref_known(v_b_2905_, 3);
v_da1_2913_ = v_a_3014_;
v_da2_2914_ = v_b_3015_;
v_db1_2915_ = v_a_3016_;
v_db2_2916_ = v_b_3017_;
v___y_2917_ = v_a_2906_;
goto v___jp_2912_;
}
else
{
lean_dec_ref_known(v_a_2904_, 3);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
case 15:
{
if (lean_obj_tag(v_b_2905_) == 15)
{
lean_object* v_a_3018_; lean_object* v_b_3019_; lean_object* v_a_3020_; lean_object* v_b_3021_; 
v_a_3018_ = lean_ctor_get(v_a_2904_, 1);
lean_inc(v_a_3018_);
v_b_3019_ = lean_ctor_get(v_a_2904_, 2);
lean_inc(v_b_3019_);
lean_dec_ref_known(v_a_2904_, 3);
v_a_3020_ = lean_ctor_get(v_b_2905_, 1);
lean_inc(v_a_3020_);
v_b_3021_ = lean_ctor_get(v_b_2905_, 2);
lean_inc(v_b_3021_);
lean_dec_ref_known(v_b_2905_, 3);
v_da1_2913_ = v_a_3018_;
v_da2_2914_ = v_b_3019_;
v_db1_2915_ = v_a_3020_;
v_db2_2916_ = v_b_3021_;
v___y_2917_ = v_a_2906_;
goto v___jp_2912_;
}
else
{
lean_dec_ref_known(v_a_2904_, 3);
lean_dec(v_b_2905_);
v___y_2908_ = v_a_2906_;
goto v___jp_2907_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2907_:
{
uint8_t v___x_2909_; lean_object* v___x_2910_; lean_object* v___x_2911_; 
v___x_2909_ = 0;
v___x_2910_ = lean_box(v___x_2909_);
v___x_2911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2911_, 0, v___x_2910_);
lean_ctor_set(v___x_2911_, 1, v___y_2908_);
return v___x_2911_;
}
v___jp_2912_:
{
lean_object* v___x_2918_; lean_object* v_fst_2919_; uint8_t v___x_2920_; 
v___x_2918_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_da1_2913_, v_db1_2915_, v___y_2917_);
v_fst_2919_ = lean_ctor_get(v___x_2918_, 0);
v___x_2920_ = lean_unbox(v_fst_2919_);
if (v___x_2920_ == 0)
{
lean_dec(v_db2_2916_);
lean_dec(v_da2_2914_);
return v___x_2918_;
}
else
{
lean_object* v_snd_2921_; lean_object* v___x_2922_; 
v_snd_2921_ = lean_ctor_get(v___x_2918_, 1);
lean_inc(v_snd_2921_);
lean_dec_ref(v___x_2918_);
v___x_2922_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_da2_2914_, v_db2_2916_, v_snd_2921_);
return v___x_2922_;
}
}
v___jp_2923_:
{
uint8_t v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; 
v___x_2927_ = lean_string_dec_eq(v_sa_2924_, v_sb_2925_);
lean_dec_ref(v_sb_2925_);
lean_dec_ref(v_sa_2924_);
v___x_2928_ = lean_box(v___x_2927_);
v___x_2929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2929_, 0, v___x_2928_);
lean_ctor_set(v___x_2929_, 1, v___y_2926_);
return v___x_2929_;
}
v___jp_2930_:
{
uint8_t v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; 
v___x_2931_ = 0;
v___x_2932_ = lean_box(v___x_2931_);
v___x_2933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2933_, 0, v___x_2932_);
lean_ctor_set(v___x_2933_, 1, v_a_2906_);
return v___x_2933_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(lean_object* v_a_3022_, lean_object* v_b_3023_, lean_object* v_a_3024_){
_start:
{
lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v_cacheKey_3027_; lean_object* v___x_3028_; 
lean_inc(v_a_3022_);
v___x_3025_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_3022_);
lean_inc(v_b_3023_);
v___x_3026_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_3023_);
v_cacheKey_3027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cacheKey_3027_, 0, v___x_3025_);
lean_ctor_set(v_cacheKey_3027_, 1, v___x_3026_);
v___x_3028_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_a_3024_, v_cacheKey_3027_);
if (lean_obj_tag(v___x_3028_) == 1)
{
lean_object* v_val_3029_; lean_object* v___x_3030_; 
lean_dec_ref_known(v_cacheKey_3027_, 2);
lean_dec(v_b_3023_);
lean_dec(v_a_3022_);
v_val_3029_ = lean_ctor_get(v___x_3028_, 0);
lean_inc(v_val_3029_);
lean_dec_ref_known(v___x_3028_, 1);
v___x_3030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3030_, 0, v_val_3029_);
lean_ctor_set(v___x_3030_, 1, v_a_3024_);
return v___x_3030_;
}
else
{
lean_object* v___x_3031_; lean_object* v_fst_3032_; lean_object* v_snd_3033_; lean_object* v___x_3035_; uint8_t v_isShared_3036_; uint8_t v_isSharedCheck_3041_; 
lean_dec(v___x_3028_);
v___x_3031_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__2(v_a_3022_, v_b_3023_, v_a_3024_);
v_fst_3032_ = lean_ctor_get(v___x_3031_, 0);
v_snd_3033_ = lean_ctor_get(v___x_3031_, 1);
v_isSharedCheck_3041_ = !lean_is_exclusive(v___x_3031_);
if (v_isSharedCheck_3041_ == 0)
{
v___x_3035_ = v___x_3031_;
v_isShared_3036_ = v_isSharedCheck_3041_;
goto v_resetjp_3034_;
}
else
{
lean_inc(v_snd_3033_);
lean_inc(v_fst_3032_);
lean_dec(v___x_3031_);
v___x_3035_ = lean_box(0);
v_isShared_3036_ = v_isSharedCheck_3041_;
goto v_resetjp_3034_;
}
v_resetjp_3034_:
{
lean_object* v___x_3037_; lean_object* v___x_3039_; 
lean_inc(v_fst_3032_);
v___x_3037_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(v_snd_3033_, v_cacheKey_3027_, v_fst_3032_);
if (v_isShared_3036_ == 0)
{
lean_ctor_set(v___x_3035_, 1, v___x_3037_);
v___x_3039_ = v___x_3035_;
goto v_reusejp_3038_;
}
else
{
lean_object* v_reuseFailAlloc_3040_; 
v_reuseFailAlloc_3040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3040_, 0, v_fst_3032_);
lean_ctor_set(v_reuseFailAlloc_3040_, 1, v___x_3037_);
v___x_3039_ = v_reuseFailAlloc_3040_;
goto v_reusejp_3038_;
}
v_reusejp_3038_:
{
return v___x_3039_;
}
}
}
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; 
v___x_3042_ = lean_box(0);
v___x_3043_ = lean_unsigned_to_nat(16u);
v___x_3044_ = lean_mk_array(v___x_3043_, v___x_3042_);
return v___x_3044_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1(void){
_start:
{
lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___x_3045_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0, &l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0_once, _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0);
v___x_3046_ = lean_unsigned_to_nat(0u);
v___x_3047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3047_, 0, v___x_3046_);
lean_ctor_set(v___x_3047_, 1, v___x_3045_);
return v___x_3047_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(lean_object* v_a_3048_, lean_object* v_b_3049_){
_start:
{
lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v_fst_3052_; uint8_t v___x_3053_; 
v___x_3050_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1, &l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1_once, _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1);
v___x_3051_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_a_3048_, v_b_3049_, v___x_3050_);
v_fst_3052_ = lean_ctor_get(v___x_3051_, 0);
lean_inc(v_fst_3052_);
lean_dec_ref(v___x_3051_);
v___x_3053_ = lean_unbox(v_fst_3052_);
lean_dec(v_fst_3052_);
return v___x_3053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___boxed(lean_object* v_a_3054_, lean_object* v_b_3055_){
_start:
{
uint8_t v_res_3056_; lean_object* v_r_3057_; 
v_res_3056_ = l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(v_a_3054_, v_b_3055_);
v_r_3057_ = lean_box(v_res_3056_);
return v_r_3057_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__3(lean_object* v_x_3058_, lean_object* v_x_3059_){
_start:
{
if (!lean_is_scalar(v_x_3059_))
{
lean_object* v_key_3060_; lean_object* v_value_3061_; lean_object* v_tail_3062_; lean_object* v___x_3063_; 
v_key_3060_ = lean_ctor_get(v_x_3059_, 0);
lean_inc(v_key_3060_);
v_value_3061_ = lean_ctor_get(v_x_3059_, 1);
lean_inc(v_value_3061_);
v_tail_3062_ = lean_ctor_get(v_x_3059_, 2);
lean_inc(v_tail_3062_);
lean_dec_ref_known(v_x_3059_, 3);
v___x_3063_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_x_3058_, v_key_3060_, v_value_3061_);
v_x_3058_ = v___x_3063_;
v_x_3059_ = v_tail_3062_;
goto _start;
}
else
{
return v_x_3058_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(lean_object* v_as_3065_, size_t v_i_3066_, size_t v_stop_3067_, lean_object* v_b_3068_){
_start:
{
uint8_t v___x_3069_; 
v___x_3069_ = lean_usize_dec_eq(v_i_3066_, v_stop_3067_);
if (v___x_3069_ == 0)
{
lean_object* v___x_3070_; lean_object* v___x_3071_; size_t v___x_3072_; size_t v___x_3073_; 
v___x_3070_ = lean_array_uget_borrowed(v_as_3065_, v_i_3066_);
lean_inc(v___x_3070_);
v___x_3071_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__3(v_b_3068_, v___x_3070_);
v___x_3072_ = ((size_t)1ULL);
v___x_3073_ = lean_usize_add(v_i_3066_, v___x_3072_);
v_i_3066_ = v___x_3073_;
v_b_3068_ = v___x_3071_;
goto _start;
}
else
{
return v_b_3068_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4___boxed(lean_object* v_as_3075_, lean_object* v_i_3076_, lean_object* v_stop_3077_, lean_object* v_b_3078_){
_start:
{
size_t v_i_boxed_3079_; size_t v_stop_boxed_3080_; lean_object* v_res_3081_; 
v_i_boxed_3079_ = lean_unbox_usize(v_i_3076_);
lean_dec(v_i_3076_);
v_stop_boxed_3080_ = lean_unbox_usize(v_stop_3077_);
lean_dec(v_stop_3077_);
v_res_3081_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(v_as_3075_, v_i_boxed_3079_, v_stop_boxed_3080_, v_b_3078_);
lean_dec_ref(v_as_3075_);
return v_res_3081_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__1(lean_object* v_x_3082_, lean_object* v_x_3083_){
_start:
{
if (!lean_is_scalar(v_x_3083_))
{
lean_object* v_key_3084_; lean_object* v_value_3085_; lean_object* v_tail_3086_; lean_object* v___x_3087_; 
v_key_3084_ = lean_ctor_get(v_x_3083_, 0);
lean_inc(v_key_3084_);
v_value_3085_ = lean_ctor_get(v_x_3083_, 1);
lean_inc(v_value_3085_);
v_tail_3086_ = lean_ctor_get(v_x_3083_, 2);
lean_inc(v_tail_3086_);
lean_dec_ref_known(v_x_3083_, 3);
v___x_3087_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_x_3082_, v_key_3084_, v_value_3085_);
v_x_3082_ = v___x_3087_;
v_x_3083_ = v_tail_3086_;
goto _start;
}
else
{
return v_x_3082_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(lean_object* v_as_3089_, size_t v_i_3090_, size_t v_stop_3091_, lean_object* v_b_3092_){
_start:
{
uint8_t v___x_3093_; 
v___x_3093_ = lean_usize_dec_eq(v_i_3090_, v_stop_3091_);
if (v___x_3093_ == 0)
{
lean_object* v___x_3094_; lean_object* v___x_3095_; size_t v___x_3096_; size_t v___x_3097_; 
v___x_3094_ = lean_array_uget_borrowed(v_as_3089_, v_i_3090_);
lean_inc(v___x_3094_);
v___x_3095_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__1(v_b_3092_, v___x_3094_);
v___x_3096_ = ((size_t)1ULL);
v___x_3097_ = lean_usize_add(v_i_3090_, v___x_3096_);
v_i_3090_ = v___x_3097_;
v_b_3092_ = v___x_3095_;
goto _start;
}
else
{
return v_b_3092_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2___boxed(lean_object* v_as_3099_, lean_object* v_i_3100_, lean_object* v_stop_3101_, lean_object* v_b_3102_){
_start:
{
size_t v_i_boxed_3103_; size_t v_stop_boxed_3104_; lean_object* v_res_3105_; 
v_i_boxed_3103_ = lean_unbox_usize(v_i_3100_);
lean_dec(v_i_3100_);
v_stop_boxed_3104_ = lean_unbox_usize(v_stop_3101_);
lean_dec(v_stop_3101_);
v_res_3105_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(v_as_3099_, v_i_boxed_3103_, v_stop_boxed_3104_, v_b_3102_);
lean_dec_ref(v_as_3099_);
return v_res_3105_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(lean_object* v_a_3106_, lean_object* v___x_3107_, lean_object* v_as_3108_, size_t v_sz_3109_, size_t v_i_3110_, lean_object* v_b_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_){
_start:
{
lean_object* v_a_3115_; lean_object* v_a_3116_; uint8_t v___x_3120_; 
v___x_3120_ = lean_usize_dec_lt(v_i_3110_, v_sz_3109_);
if (v___x_3120_ == 0)
{
lean_object* v___x_3121_; 
lean_dec_ref(v_a_3106_);
v___x_3121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3121_, 0, v_b_3111_);
lean_ctor_set(v___x_3121_, 1, v___y_3113_);
return v___x_3121_;
}
else
{
lean_object* v_a_3122_; lean_object* v___x_3123_; 
lean_dec_ref(v___y_3113_);
v_a_3122_ = lean_array_uget_borrowed(v_as_3108_, v_i_3110_);
lean_inc_ref(v_a_3106_);
lean_inc(v_a_3122_);
v___x_3123_ = l_Lean_Fmt_fmt(v_a_3122_, v___y_3112_, v_a_3106_);
if (lean_ptr_tag(v___x_3123_) == 0)
{
lean_object* v_snd_3124_; lean_object* v_snd_3125_; lean_object* v_a_3126_; lean_object* v_missingFormatters_3127_; lean_object* v_a_3128_; lean_object* v_fst_3129_; lean_object* v___x_3131_; uint8_t v_isShared_3132_; uint8_t v_isSharedCheck_3223_; 
v_snd_3124_ = lean_ctor_get(v_b_3111_, 1);
lean_inc(v_snd_3124_);
v_snd_3125_ = lean_ctor_get(v_snd_3124_, 1);
lean_inc(v_snd_3125_);
v_a_3126_ = lean_ctor_get(v___x_3123_, 1);
lean_inc(v_a_3126_);
v_missingFormatters_3127_ = lean_ctor_get(v_a_3126_, 3);
lean_inc_ref(v_missingFormatters_3127_);
v_a_3128_ = lean_ctor_get(v___x_3123_, 0);
lean_inc(v_a_3128_);
lean_dec_ref_known(v___x_3123_, 2);
v_fst_3129_ = lean_ctor_get(v_b_3111_, 0);
v_isSharedCheck_3223_ = !lean_is_exclusive(v_b_3111_);
if (v_isSharedCheck_3223_ == 0)
{
lean_object* v_unused_3224_; 
v_unused_3224_ = lean_ctor_get(v_b_3111_, 1);
lean_dec(v_unused_3224_);
v___x_3131_ = v_b_3111_;
v_isShared_3132_ = v_isSharedCheck_3223_;
goto v_resetjp_3130_;
}
else
{
lean_inc(v_fst_3129_);
lean_dec(v_b_3111_);
v___x_3131_ = lean_box(0);
v_isShared_3132_ = v_isSharedCheck_3223_;
goto v_resetjp_3130_;
}
v_resetjp_3130_:
{
lean_object* v_fst_3133_; lean_object* v___x_3135_; uint8_t v_isShared_3136_; uint8_t v_isSharedCheck_3221_; 
v_fst_3133_ = lean_ctor_get(v_snd_3124_, 0);
v_isSharedCheck_3221_ = !lean_is_exclusive(v_snd_3124_);
if (v_isSharedCheck_3221_ == 0)
{
lean_object* v_unused_3222_; 
v_unused_3222_ = lean_ctor_get(v_snd_3124_, 1);
lean_dec(v_unused_3222_);
v___x_3135_ = v_snd_3124_;
v_isShared_3136_ = v_isSharedCheck_3221_;
goto v_resetjp_3134_;
}
else
{
lean_inc(v_fst_3133_);
lean_dec(v_snd_3124_);
v___x_3135_ = lean_box(0);
v_isShared_3136_ = v_isSharedCheck_3221_;
goto v_resetjp_3134_;
}
v_resetjp_3134_:
{
lean_object* v_fst_3137_; lean_object* v_snd_3138_; lean_object* v___x_3140_; uint8_t v_isShared_3141_; uint8_t v_isSharedCheck_3220_; 
v_fst_3137_ = lean_ctor_get(v_snd_3125_, 0);
v_snd_3138_ = lean_ctor_get(v_snd_3125_, 1);
v_isSharedCheck_3220_ = !lean_is_exclusive(v_snd_3125_);
if (v_isSharedCheck_3220_ == 0)
{
v___x_3140_ = v_snd_3125_;
v_isShared_3141_ = v_isSharedCheck_3220_;
goto v_resetjp_3139_;
}
else
{
lean_inc(v_snd_3138_);
lean_inc(v_fst_3137_);
lean_dec(v_snd_3125_);
v___x_3140_ = lean_box(0);
v_isShared_3141_ = v_isSharedCheck_3220_;
goto v_resetjp_3139_;
}
v_resetjp_3139_:
{
lean_object* v_partialFormatters_3142_; lean_object* v_buckets_3143_; lean_object* v___x_3145_; uint8_t v_isShared_3146_; uint8_t v_isSharedCheck_3218_; 
v_partialFormatters_3142_ = lean_ctor_get(v_a_3126_, 4);
v_buckets_3143_ = lean_ctor_get(v_missingFormatters_3127_, 1);
v_isSharedCheck_3218_ = !lean_is_exclusive(v_missingFormatters_3127_);
if (v_isSharedCheck_3218_ == 0)
{
lean_object* v_unused_3219_; 
v_unused_3219_ = lean_ctor_get(v_missingFormatters_3127_, 0);
lean_dec(v_unused_3219_);
v___x_3145_ = v_missingFormatters_3127_;
v_isShared_3146_ = v_isSharedCheck_3218_;
goto v_resetjp_3144_;
}
else
{
lean_inc(v_buckets_3143_);
lean_dec(v_missingFormatters_3127_);
v___x_3145_ = lean_box(0);
v_isShared_3146_ = v_isSharedCheck_3218_;
goto v_resetjp_3144_;
}
v_resetjp_3144_:
{
lean_object* v___x_3147_; uint8_t v_areFormattedAlike_3148_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3206_; lean_object* v___x_3213_; uint8_t v___x_3214_; 
v___x_3147_ = lean_unsigned_to_nat(0u);
v_areFormattedAlike_3148_ = lean_nat_dec_eq(v___x_3107_, v___x_3147_);
v___x_3213_ = lean_array_get_size(v_buckets_3143_);
v___x_3214_ = lean_nat_dec_lt(v___x_3147_, v___x_3213_);
if (v___x_3214_ == 0)
{
lean_dec_ref(v_buckets_3143_);
v___y_3206_ = v_fst_3137_;
goto v___jp_3205_;
}
else
{
size_t v___x_3215_; size_t v___x_3216_; lean_object* v___x_3217_; 
v___x_3215_ = ((size_t)0ULL);
v___x_3216_ = lean_usize_of_nat(v___x_3213_);
v___x_3217_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(v_buckets_3143_, v___x_3215_, v___x_3216_, v_fst_3137_);
lean_dec_ref(v_buckets_3143_);
v___y_3206_ = v___x_3217_;
goto v___jp_3205_;
}
v___jp_3149_:
{
uint8_t v___x_3152_; 
lean_inc(v_a_3128_);
v___x_3152_ = l_Lean_Fmt_TaggedDoc_isRawFallback(v_a_3128_);
if (v___x_3152_ == 0)
{
if (lean_obj_tag(v_fst_3129_) == 1)
{
lean_object* v_val_3153_; lean_object* v_fst_3154_; lean_object* v___x_3156_; uint8_t v_isShared_3157_; uint8_t v_isSharedCheck_3180_; 
lean_del_object(v___x_3145_);
lean_del_object(v___x_3131_);
v_val_3153_ = lean_ctor_get(v_fst_3129_, 0);
lean_inc(v_val_3153_);
v_fst_3154_ = lean_ctor_get(v_val_3153_, 0);
v_isSharedCheck_3180_ = !lean_is_exclusive(v_val_3153_);
if (v_isSharedCheck_3180_ == 0)
{
lean_object* v_unused_3181_; 
v_unused_3181_ = lean_ctor_get(v_val_3153_, 1);
lean_dec(v_unused_3181_);
v___x_3156_ = v_val_3153_;
v_isShared_3157_ = v_isSharedCheck_3180_;
goto v_resetjp_3155_;
}
else
{
lean_inc(v_fst_3154_);
lean_dec(v_val_3153_);
v___x_3156_ = lean_box(0);
v_isShared_3157_ = v_isSharedCheck_3180_;
goto v_resetjp_3155_;
}
v_resetjp_3155_:
{
lean_object* v_doc_3158_; lean_object* v_doc_3159_; uint8_t v___x_3160_; 
v_doc_3158_ = lean_ctor_get(v_a_3128_, 0);
lean_inc(v_doc_3158_);
lean_dec(v_a_3128_);
v_doc_3159_ = lean_ctor_get(v_fst_3154_, 0);
lean_inc(v_doc_3159_);
lean_dec(v_fst_3154_);
v___x_3160_ = l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(v_doc_3158_, v_doc_3159_);
if (v___x_3160_ == 0)
{
lean_object* v___x_3162_; 
lean_dec(v_fst_3133_);
if (v_isShared_3157_ == 0)
{
lean_ctor_set(v___x_3156_, 1, v___y_3151_);
lean_ctor_set(v___x_3156_, 0, v___y_3150_);
v___x_3162_ = v___x_3156_;
goto v_reusejp_3161_;
}
else
{
lean_object* v_reuseFailAlloc_3170_; 
v_reuseFailAlloc_3170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3170_, 0, v___y_3150_);
lean_ctor_set(v_reuseFailAlloc_3170_, 1, v___y_3151_);
v___x_3162_ = v_reuseFailAlloc_3170_;
goto v_reusejp_3161_;
}
v_reusejp_3161_:
{
lean_object* v___x_3163_; lean_object* v___x_3165_; 
v___x_3163_ = lean_box(v___x_3152_);
if (v_isShared_3141_ == 0)
{
lean_ctor_set(v___x_3140_, 1, v___x_3162_);
lean_ctor_set(v___x_3140_, 0, v___x_3163_);
v___x_3165_ = v___x_3140_;
goto v_reusejp_3164_;
}
else
{
lean_object* v_reuseFailAlloc_3169_; 
v_reuseFailAlloc_3169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3169_, 0, v___x_3163_);
lean_ctor_set(v_reuseFailAlloc_3169_, 1, v___x_3162_);
v___x_3165_ = v_reuseFailAlloc_3169_;
goto v_reusejp_3164_;
}
v_reusejp_3164_:
{
lean_object* v___x_3167_; 
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 1, v___x_3165_);
lean_ctor_set(v___x_3135_, 0, v_fst_3129_);
v___x_3167_ = v___x_3135_;
goto v_reusejp_3166_;
}
else
{
lean_object* v_reuseFailAlloc_3168_; 
v_reuseFailAlloc_3168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3168_, 0, v_fst_3129_);
lean_ctor_set(v_reuseFailAlloc_3168_, 1, v___x_3165_);
v___x_3167_ = v_reuseFailAlloc_3168_;
goto v_reusejp_3166_;
}
v_reusejp_3166_:
{
v_a_3115_ = v___x_3167_;
v_a_3116_ = v_a_3126_;
goto v___jp_3114_;
}
}
}
}
else
{
lean_object* v___x_3172_; 
if (v_isShared_3157_ == 0)
{
lean_ctor_set(v___x_3156_, 1, v___y_3151_);
lean_ctor_set(v___x_3156_, 0, v___y_3150_);
v___x_3172_ = v___x_3156_;
goto v_reusejp_3171_;
}
else
{
lean_object* v_reuseFailAlloc_3179_; 
v_reuseFailAlloc_3179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3179_, 0, v___y_3150_);
lean_ctor_set(v_reuseFailAlloc_3179_, 1, v___y_3151_);
v___x_3172_ = v_reuseFailAlloc_3179_;
goto v_reusejp_3171_;
}
v_reusejp_3171_:
{
lean_object* v___x_3174_; 
if (v_isShared_3141_ == 0)
{
lean_ctor_set(v___x_3140_, 1, v___x_3172_);
lean_ctor_set(v___x_3140_, 0, v_fst_3133_);
v___x_3174_ = v___x_3140_;
goto v_reusejp_3173_;
}
else
{
lean_object* v_reuseFailAlloc_3178_; 
v_reuseFailAlloc_3178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3178_, 0, v_fst_3133_);
lean_ctor_set(v_reuseFailAlloc_3178_, 1, v___x_3172_);
v___x_3174_ = v_reuseFailAlloc_3178_;
goto v_reusejp_3173_;
}
v_reusejp_3173_:
{
lean_object* v___x_3176_; 
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 1, v___x_3174_);
lean_ctor_set(v___x_3135_, 0, v_fst_3129_);
v___x_3176_ = v___x_3135_;
goto v_reusejp_3175_;
}
else
{
lean_object* v_reuseFailAlloc_3177_; 
v_reuseFailAlloc_3177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3177_, 0, v_fst_3129_);
lean_ctor_set(v_reuseFailAlloc_3177_, 1, v___x_3174_);
v___x_3176_ = v_reuseFailAlloc_3177_;
goto v_reusejp_3175_;
}
v_reusejp_3175_:
{
v_a_3115_ = v___x_3176_;
v_a_3116_ = v_a_3126_;
goto v___jp_3114_;
}
}
}
}
}
}
else
{
lean_object* v___x_3183_; 
lean_dec(v_fst_3129_);
lean_inc(v_a_3126_);
if (v_isShared_3141_ == 0)
{
lean_ctor_set(v___x_3140_, 1, v_a_3126_);
lean_ctor_set(v___x_3140_, 0, v_a_3128_);
v___x_3183_ = v___x_3140_;
goto v_reusejp_3182_;
}
else
{
lean_object* v_reuseFailAlloc_3194_; 
v_reuseFailAlloc_3194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3194_, 0, v_a_3128_);
lean_ctor_set(v_reuseFailAlloc_3194_, 1, v_a_3126_);
v___x_3183_ = v_reuseFailAlloc_3194_;
goto v_reusejp_3182_;
}
v_reusejp_3182_:
{
lean_object* v___x_3184_; lean_object* v___x_3186_; 
v___x_3184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3184_, 0, v___x_3183_);
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 1, v___y_3151_);
lean_ctor_set(v___x_3135_, 0, v___y_3150_);
v___x_3186_ = v___x_3135_;
goto v_reusejp_3185_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v___y_3150_);
lean_ctor_set(v_reuseFailAlloc_3193_, 1, v___y_3151_);
v___x_3186_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3185_;
}
v_reusejp_3185_:
{
lean_object* v___x_3188_; 
if (v_isShared_3132_ == 0)
{
lean_ctor_set(v___x_3131_, 1, v___x_3186_);
lean_ctor_set(v___x_3131_, 0, v_fst_3133_);
v___x_3188_ = v___x_3131_;
goto v_reusejp_3187_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v_fst_3133_);
lean_ctor_set(v_reuseFailAlloc_3192_, 1, v___x_3186_);
v___x_3188_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3187_;
}
v_reusejp_3187_:
{
lean_object* v___x_3190_; 
if (v_isShared_3146_ == 0)
{
lean_ctor_set(v___x_3145_, 1, v___x_3188_);
lean_ctor_set(v___x_3145_, 0, v___x_3184_);
v___x_3190_ = v___x_3145_;
goto v_reusejp_3189_;
}
else
{
lean_object* v_reuseFailAlloc_3191_; 
v_reuseFailAlloc_3191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3191_, 0, v___x_3184_);
lean_ctor_set(v_reuseFailAlloc_3191_, 1, v___x_3188_);
v___x_3190_ = v_reuseFailAlloc_3191_;
goto v_reusejp_3189_;
}
v_reusejp_3189_:
{
v_a_3115_ = v___x_3190_;
v_a_3116_ = v_a_3126_;
goto v___jp_3114_;
}
}
}
}
}
}
else
{
lean_object* v___x_3196_; 
lean_del_object(v___x_3145_);
lean_dec(v_fst_3133_);
lean_dec(v_a_3128_);
if (v_isShared_3141_ == 0)
{
lean_ctor_set(v___x_3140_, 1, v___y_3151_);
lean_ctor_set(v___x_3140_, 0, v___y_3150_);
v___x_3196_ = v___x_3140_;
goto v_reusejp_3195_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v___y_3150_);
lean_ctor_set(v_reuseFailAlloc_3204_, 1, v___y_3151_);
v___x_3196_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3195_;
}
v_reusejp_3195_:
{
lean_object* v___x_3197_; lean_object* v___x_3199_; 
v___x_3197_ = lean_box(v_areFormattedAlike_3148_);
if (v_isShared_3136_ == 0)
{
lean_ctor_set(v___x_3135_, 1, v___x_3196_);
lean_ctor_set(v___x_3135_, 0, v___x_3197_);
v___x_3199_ = v___x_3135_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3203_; 
v_reuseFailAlloc_3203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3203_, 0, v___x_3197_);
lean_ctor_set(v_reuseFailAlloc_3203_, 1, v___x_3196_);
v___x_3199_ = v_reuseFailAlloc_3203_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
lean_object* v___x_3201_; 
if (v_isShared_3132_ == 0)
{
lean_ctor_set(v___x_3131_, 1, v___x_3199_);
v___x_3201_ = v___x_3131_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3202_; 
v_reuseFailAlloc_3202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3202_, 0, v_fst_3129_);
lean_ctor_set(v_reuseFailAlloc_3202_, 1, v___x_3199_);
v___x_3201_ = v_reuseFailAlloc_3202_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
v_a_3115_ = v___x_3201_;
v_a_3116_ = v_a_3126_;
goto v___jp_3114_;
}
}
}
}
}
v___jp_3205_:
{
lean_object* v_buckets_3207_; lean_object* v___x_3208_; uint8_t v___x_3209_; 
v_buckets_3207_ = lean_ctor_get(v_partialFormatters_3142_, 1);
v___x_3208_ = lean_array_get_size(v_buckets_3207_);
v___x_3209_ = lean_nat_dec_lt(v___x_3147_, v___x_3208_);
if (v___x_3209_ == 0)
{
v___y_3150_ = v___y_3206_;
v___y_3151_ = v_snd_3138_;
goto v___jp_3149_;
}
else
{
size_t v___x_3210_; size_t v___x_3211_; lean_object* v___x_3212_; 
v___x_3210_ = ((size_t)0ULL);
v___x_3211_ = lean_usize_of_nat(v___x_3208_);
v___x_3212_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(v_buckets_3207_, v___x_3210_, v___x_3211_, v_snd_3138_);
v___y_3150_ = v___y_3206_;
v___y_3151_ = v___x_3212_;
goto v___jp_3149_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3225_; lean_object* v_a_3226_; lean_object* v___x_3228_; uint8_t v_isShared_3229_; uint8_t v_isSharedCheck_3233_; 
lean_dec_ref(v_b_3111_);
lean_dec_ref(v_a_3106_);
v_a_3225_ = lean_ctor_get(v___x_3123_, 0);
v_a_3226_ = lean_ctor_get(v___x_3123_, 1);
v_isSharedCheck_3233_ = !lean_is_exclusive(v___x_3123_);
if (v_isSharedCheck_3233_ == 0)
{
v___x_3228_ = v___x_3123_;
v_isShared_3229_ = v_isSharedCheck_3233_;
goto v_resetjp_3227_;
}
else
{
lean_inc(v_a_3226_);
lean_inc(v_a_3225_);
lean_dec(v___x_3123_);
v___x_3228_ = lean_box(0);
v_isShared_3229_ = v_isSharedCheck_3233_;
goto v_resetjp_3227_;
}
v_resetjp_3227_:
{
lean_object* v___x_3231_; 
if (v_isShared_3229_ == 0)
{
v___x_3231_ = v___x_3228_;
goto v_reusejp_3230_;
}
else
{
lean_object* v_reuseFailAlloc_3232_; 
v_reuseFailAlloc_3232_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3232_, 0, v_a_3225_);
lean_ctor_set(v_reuseFailAlloc_3232_, 1, v_a_3226_);
v___x_3231_ = v_reuseFailAlloc_3232_;
goto v_reusejp_3230_;
}
v_reusejp_3230_:
{
return v___x_3231_;
}
}
}
}
v___jp_3114_:
{
size_t v___x_3117_; size_t v___x_3118_; 
v___x_3117_ = ((size_t)1ULL);
v___x_3118_ = lean_usize_add(v_i_3110_, v___x_3117_);
v_i_3110_ = v___x_3118_;
v_b_3111_ = v_a_3115_;
v___y_3113_ = v_a_3116_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5___boxed(lean_object* v_a_3234_, lean_object* v___x_3235_, lean_object* v_as_3236_, lean_object* v_sz_3237_, lean_object* v_i_3238_, lean_object* v_b_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_){
_start:
{
size_t v_sz_boxed_3242_; size_t v_i_boxed_3243_; lean_object* v_res_3244_; 
v_sz_boxed_3242_ = lean_unbox_usize(v_sz_3237_);
lean_dec(v_sz_3237_);
v_i_boxed_3243_ = lean_unbox_usize(v_i_3238_);
lean_dec(v_i_3238_);
v_res_3244_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(v_a_3234_, v___x_3235_, v_as_3236_, v_sz_boxed_3242_, v_i_boxed_3243_, v_b_3239_, v___y_3240_, v___y_3241_);
lean_dec_ref(v___y_3240_);
lean_dec_ref(v_as_3236_);
lean_dec(v___x_3235_);
return v_res_3244_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(size_t v_sz_3245_, size_t v_i_3246_, lean_object* v_bs_3247_){
_start:
{
uint8_t v___x_3248_; 
v___x_3248_ = lean_usize_dec_lt(v_i_3246_, v_sz_3245_);
if (v___x_3248_ == 0)
{
return v_bs_3247_;
}
else
{
lean_object* v_v_3249_; lean_object* v___x_3250_; lean_object* v_bs_x27_3251_; lean_object* v___x_3252_; size_t v___x_3253_; size_t v___x_3254_; lean_object* v___x_3255_; 
v_v_3249_ = lean_array_uget(v_bs_3247_, v_i_3246_);
v___x_3250_ = lean_unsigned_to_nat(0u);
v_bs_x27_3251_ = lean_array_uset(v_bs_3247_, v_i_3246_, v___x_3250_);
v___x_3252_ = l_Lean_Syntax_getKind(v_v_3249_);
v___x_3253_ = ((size_t)1ULL);
v___x_3254_ = lean_usize_add(v_i_3246_, v___x_3253_);
v___x_3255_ = lean_array_uset(v_bs_x27_3251_, v_i_3246_, v___x_3252_);
v_i_3246_ = v___x_3254_;
v_bs_3247_ = v___x_3255_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6___boxed(lean_object* v_sz_3257_, lean_object* v_i_3258_, lean_object* v_bs_3259_){
_start:
{
size_t v_sz_boxed_3260_; size_t v_i_boxed_3261_; lean_object* v_res_3262_; 
v_sz_boxed_3260_ = lean_unbox_usize(v_sz_3257_);
lean_dec(v_sz_3257_);
v_i_boxed_3261_ = lean_unbox_usize(v_i_3258_);
lean_dec(v_i_3258_);
v_res_3262_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(v_sz_boxed_3260_, v_i_boxed_3261_, v_bs_3259_);
return v_res_3262_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode(lean_object* v_choiceStx_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_){
_start:
{
lean_object* v___x_3266_; lean_object* v___x_3267_; uint8_t v_areFormattedAlike_3268_; 
v___x_3266_ = l_Lean_Syntax_getNumArgs(v_choiceStx_3263_);
v___x_3267_ = lean_unsigned_to_nat(0u);
v_areFormattedAlike_3268_ = lean_nat_dec_eq(v___x_3266_, v___x_3267_);
if (v_areFormattedAlike_3268_ == 0)
{
lean_object* v_toBacktrackableState_3269_; lean_object* v_shareCommonState_3270_; lean_object* v_freshTagId_3271_; lean_object* v_missingFormatters_3272_; lean_object* v_partialFormatters_3273_; lean_object* v_missingChoiceResolutions_3274_; uint8_t v_areFormattedAlike_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; size_t v_sz_3282_; size_t v___x_3283_; lean_object* v___x_3284_; 
v_toBacktrackableState_3269_ = lean_ctor_get(v_a_3265_, 0);
lean_inc_ref(v_toBacktrackableState_3269_);
v_shareCommonState_3270_ = lean_ctor_get(v_a_3265_, 1);
lean_inc(v_shareCommonState_3270_);
v_freshTagId_3271_ = lean_ctor_get(v_a_3265_, 2);
lean_inc(v_freshTagId_3271_);
v_missingFormatters_3272_ = lean_ctor_get(v_a_3265_, 3);
v_partialFormatters_3273_ = lean_ctor_get(v_a_3265_, 4);
v_missingChoiceResolutions_3274_ = lean_ctor_get(v_a_3265_, 5);
lean_inc_ref(v_missingChoiceResolutions_3274_);
v_areFormattedAlike_3275_ = 1;
v___x_3276_ = lean_box(0);
v___x_3277_ = l_Lean_Syntax_getArgs(v_choiceStx_3263_);
lean_inc_ref(v_partialFormatters_3273_);
lean_inc_ref(v_missingFormatters_3272_);
v___x_3278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3278_, 0, v_missingFormatters_3272_);
lean_ctor_set(v___x_3278_, 1, v_partialFormatters_3273_);
v___x_3279_ = lean_box(v_areFormattedAlike_3275_);
v___x_3280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3280_, 0, v___x_3279_);
lean_ctor_set(v___x_3280_, 1, v___x_3278_);
v___x_3281_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3281_, 0, v___x_3276_);
lean_ctor_set(v___x_3281_, 1, v___x_3280_);
v_sz_3282_ = lean_array_size(v___x_3277_);
v___x_3283_ = ((size_t)0ULL);
lean_inc_ref(v_a_3265_);
v___x_3284_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(v_a_3265_, v___x_3266_, v___x_3277_, v_sz_3282_, v___x_3283_, v___x_3281_, v_a_3264_, v_a_3265_);
lean_dec(v___x_3266_);
if (lean_ptr_tag(v___x_3284_) == 0)
{
lean_object* v_a_3285_; lean_object* v___x_3287_; uint8_t v_isShared_3288_; uint8_t v_isSharedCheck_3334_; 
v_a_3285_ = lean_ctor_get(v___x_3284_, 0);
v_isSharedCheck_3334_ = !lean_is_exclusive(v___x_3284_);
if (v_isSharedCheck_3334_ == 0)
{
lean_object* v_unused_3335_; 
v_unused_3335_ = lean_ctor_get(v___x_3284_, 1);
lean_dec(v_unused_3335_);
v___x_3287_ = v___x_3284_;
v_isShared_3288_ = v_isSharedCheck_3334_;
goto v_resetjp_3286_;
}
else
{
lean_inc(v_a_3285_);
lean_dec(v___x_3284_);
v___x_3287_ = lean_box(0);
v_isShared_3288_ = v_isSharedCheck_3334_;
goto v_resetjp_3286_;
}
v_resetjp_3286_:
{
lean_object* v_snd_3289_; lean_object* v_snd_3290_; lean_object* v_fst_3291_; lean_object* v_fst_3292_; lean_object* v_fst_3293_; lean_object* v_snd_3294_; lean_object* v___y_3296_; uint8_t v___x_3327_; 
v_snd_3289_ = lean_ctor_get(v_a_3285_, 1);
lean_inc(v_snd_3289_);
v_snd_3290_ = lean_ctor_get(v_snd_3289_, 1);
lean_inc(v_snd_3290_);
v_fst_3291_ = lean_ctor_get(v_a_3285_, 0);
lean_inc(v_fst_3291_);
lean_dec(v_a_3285_);
v_fst_3292_ = lean_ctor_get(v_snd_3289_, 0);
lean_inc(v_fst_3292_);
lean_dec(v_snd_3289_);
v_fst_3293_ = lean_ctor_get(v_snd_3290_, 0);
lean_inc(v_fst_3293_);
v_snd_3294_ = lean_ctor_get(v_snd_3290_, 1);
lean_inc(v_snd_3294_);
lean_dec(v_snd_3290_);
v___x_3327_ = lean_unbox(v_fst_3292_);
lean_dec(v_fst_3292_);
if (v___x_3327_ == 0)
{
lean_dec(v_fst_3291_);
lean_del_object(v___x_3287_);
v___y_3296_ = v_a_3264_;
goto v___jp_3295_;
}
else
{
if (lean_obj_tag(v_fst_3291_) == 1)
{
lean_object* v_val_3328_; lean_object* v_fst_3329_; lean_object* v_snd_3330_; lean_object* v___x_3332_; 
lean_dec(v_snd_3294_);
lean_dec(v_fst_3293_);
lean_dec_ref(v___x_3277_);
lean_dec_ref(v_missingChoiceResolutions_3274_);
lean_dec(v_freshTagId_3271_);
lean_dec(v_shareCommonState_3270_);
lean_dec_ref(v_toBacktrackableState_3269_);
lean_dec(v_choiceStx_3263_);
v_val_3328_ = lean_ctor_get(v_fst_3291_, 0);
lean_inc(v_val_3328_);
lean_dec_ref_known(v_fst_3291_, 1);
v_fst_3329_ = lean_ctor_get(v_val_3328_, 0);
lean_inc(v_fst_3329_);
v_snd_3330_ = lean_ctor_get(v_val_3328_, 1);
lean_inc(v_snd_3330_);
lean_dec(v_val_3328_);
if (v_isShared_3288_ == 0)
{
lean_ctor_set(v___x_3287_, 1, v_snd_3330_);
lean_ctor_set(v___x_3287_, 0, v_fst_3329_);
v___x_3332_ = v___x_3287_;
goto v_reusejp_3331_;
}
else
{
lean_object* v_reuseFailAlloc_3333_; 
v_reuseFailAlloc_3333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3333_, 0, v_fst_3329_);
lean_ctor_set(v_reuseFailAlloc_3333_, 1, v_snd_3330_);
v___x_3332_ = v_reuseFailAlloc_3333_;
goto v_reusejp_3331_;
}
v_reusejp_3331_:
{
return v___x_3332_;
}
}
else
{
lean_dec(v_fst_3291_);
lean_del_object(v___x_3287_);
v___y_3296_ = v_a_3264_;
goto v___jp_3295_;
}
}
v___jp_3295_:
{
lean_object* v___x_3297_; lean_object* v___x_3298_; 
v___x_3297_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3297_, 0, v_toBacktrackableState_3269_);
lean_ctor_set(v___x_3297_, 1, v_shareCommonState_3270_);
lean_ctor_set(v___x_3297_, 2, v_freshTagId_3271_);
lean_ctor_set(v___x_3297_, 3, v_fst_3293_);
lean_ctor_set(v___x_3297_, 4, v_snd_3294_);
lean_ctor_set(v___x_3297_, 5, v_missingChoiceResolutions_3274_);
lean_inc(v_choiceStx_3263_);
v___x_3298_ = l_Lean_Fmt_fmtRaw(v_areFormattedAlike_3275_, v_choiceStx_3263_, v___y_3296_, v___x_3297_);
if (lean_ptr_tag(v___x_3298_) == 0)
{
lean_object* v_a_3299_; lean_object* v_a_3300_; lean_object* v___x_3301_; 
v_a_3299_ = lean_ctor_get(v___x_3298_, 0);
v_a_3300_ = lean_ctor_get(v___x_3298_, 1);
lean_inc(v_a_3300_);
v___x_3301_ = l_Lean_Syntax_getRange_x3f(v_choiceStx_3263_, v_areFormattedAlike_3268_);
lean_dec(v_choiceStx_3263_);
if (lean_obj_tag(v___x_3301_) == 1)
{
lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3324_; 
lean_inc(v_a_3299_);
v_isSharedCheck_3324_ = !lean_is_exclusive(v___x_3298_);
if (v_isSharedCheck_3324_ == 0)
{
lean_object* v_unused_3325_; lean_object* v_unused_3326_; 
v_unused_3325_ = lean_ctor_get(v___x_3298_, 1);
lean_dec(v_unused_3325_);
v_unused_3326_ = lean_ctor_get(v___x_3298_, 0);
lean_dec(v_unused_3326_);
v___x_3303_ = v___x_3298_;
v_isShared_3304_ = v_isSharedCheck_3324_;
goto v_resetjp_3302_;
}
else
{
lean_dec(v___x_3298_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3324_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v_val_3305_; lean_object* v_toBacktrackableState_3306_; lean_object* v_shareCommonState_3307_; lean_object* v_freshTagId_3308_; lean_object* v_missingFormatters_3309_; lean_object* v_partialFormatters_3310_; lean_object* v_missingChoiceResolutions_3311_; lean_object* v___x_3313_; uint8_t v_isShared_3314_; uint8_t v_isSharedCheck_3323_; 
v_val_3305_ = lean_ctor_get(v___x_3301_, 0);
lean_inc(v_val_3305_);
lean_dec_ref_known(v___x_3301_, 1);
v_toBacktrackableState_3306_ = lean_ctor_get(v_a_3300_, 0);
v_shareCommonState_3307_ = lean_ctor_get(v_a_3300_, 1);
v_freshTagId_3308_ = lean_ctor_get(v_a_3300_, 2);
v_missingFormatters_3309_ = lean_ctor_get(v_a_3300_, 3);
v_partialFormatters_3310_ = lean_ctor_get(v_a_3300_, 4);
v_missingChoiceResolutions_3311_ = lean_ctor_get(v_a_3300_, 5);
v_isSharedCheck_3323_ = !lean_is_exclusive(v_a_3300_);
if (v_isSharedCheck_3323_ == 0)
{
v___x_3313_ = v_a_3300_;
v_isShared_3314_ = v_isSharedCheck_3323_;
goto v_resetjp_3312_;
}
else
{
lean_inc(v_missingChoiceResolutions_3311_);
lean_inc(v_partialFormatters_3310_);
lean_inc(v_missingFormatters_3309_);
lean_inc(v_freshTagId_3308_);
lean_inc(v_shareCommonState_3307_);
lean_inc(v_toBacktrackableState_3306_);
lean_dec(v_a_3300_);
v___x_3313_ = lean_box(0);
v_isShared_3314_ = v_isSharedCheck_3323_;
goto v_resetjp_3312_;
}
v_resetjp_3312_:
{
lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3318_; 
v___x_3315_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(v_sz_3282_, v___x_3283_, v___x_3277_);
v___x_3316_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_missingChoiceResolutions_3311_, v_val_3305_, v___x_3315_);
if (v_isShared_3314_ == 0)
{
lean_ctor_set(v___x_3313_, 5, v___x_3316_);
v___x_3318_ = v___x_3313_;
goto v_reusejp_3317_;
}
else
{
lean_object* v_reuseFailAlloc_3322_; 
v_reuseFailAlloc_3322_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3322_, 0, v_toBacktrackableState_3306_);
lean_ctor_set(v_reuseFailAlloc_3322_, 1, v_shareCommonState_3307_);
lean_ctor_set(v_reuseFailAlloc_3322_, 2, v_freshTagId_3308_);
lean_ctor_set(v_reuseFailAlloc_3322_, 3, v_missingFormatters_3309_);
lean_ctor_set(v_reuseFailAlloc_3322_, 4, v_partialFormatters_3310_);
lean_ctor_set(v_reuseFailAlloc_3322_, 5, v___x_3316_);
v___x_3318_ = v_reuseFailAlloc_3322_;
goto v_reusejp_3317_;
}
v_reusejp_3317_:
{
lean_object* v___x_3320_; 
if (v_isShared_3304_ == 0)
{
lean_ctor_set(v___x_3303_, 1, v___x_3318_);
v___x_3320_ = v___x_3303_;
goto v_reusejp_3319_;
}
else
{
lean_object* v_reuseFailAlloc_3321_; 
v_reuseFailAlloc_3321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3321_, 0, v_a_3299_);
lean_ctor_set(v_reuseFailAlloc_3321_, 1, v___x_3318_);
v___x_3320_ = v_reuseFailAlloc_3321_;
goto v_reusejp_3319_;
}
v_reusejp_3319_:
{
return v___x_3320_;
}
}
}
}
}
else
{
lean_dec(v___x_3301_);
lean_dec(v_a_3300_);
lean_dec_ref(v___x_3277_);
return v___x_3298_;
}
}
else
{
lean_dec_ref(v___x_3277_);
lean_dec(v_choiceStx_3263_);
return v___x_3298_;
}
}
}
}
else
{
lean_object* v_a_3336_; lean_object* v_a_3337_; lean_object* v___x_3339_; uint8_t v_isShared_3340_; uint8_t v_isSharedCheck_3344_; 
lean_dec_ref(v___x_3277_);
lean_dec_ref(v_missingChoiceResolutions_3274_);
lean_dec(v_freshTagId_3271_);
lean_dec(v_shareCommonState_3270_);
lean_dec_ref(v_toBacktrackableState_3269_);
lean_dec(v_choiceStx_3263_);
v_a_3336_ = lean_ctor_get(v___x_3284_, 0);
v_a_3337_ = lean_ctor_get(v___x_3284_, 1);
v_isSharedCheck_3344_ = !lean_is_exclusive(v___x_3284_);
if (v_isSharedCheck_3344_ == 0)
{
v___x_3339_ = v___x_3284_;
v_isShared_3340_ = v_isSharedCheck_3344_;
goto v_resetjp_3338_;
}
else
{
lean_inc(v_a_3337_);
lean_inc(v_a_3336_);
lean_dec(v___x_3284_);
v___x_3339_ = lean_box(0);
v_isShared_3340_ = v_isSharedCheck_3344_;
goto v_resetjp_3338_;
}
v_resetjp_3338_:
{
lean_object* v___x_3342_; 
if (v_isShared_3340_ == 0)
{
v___x_3342_ = v___x_3339_;
goto v_reusejp_3341_;
}
else
{
lean_object* v_reuseFailAlloc_3343_; 
v_reuseFailAlloc_3343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3343_, 0, v_a_3336_);
lean_ctor_set(v_reuseFailAlloc_3343_, 1, v_a_3337_);
v___x_3342_ = v_reuseFailAlloc_3343_;
goto v_reusejp_3341_;
}
v_reusejp_3341_:
{
return v___x_3342_;
}
}
}
}
else
{
lean_object* v___x_3345_; lean_object* v___x_3346_; 
lean_dec(v___x_3266_);
v___x_3345_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_3346_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_3345_, v_choiceStx_3263_, v_a_3265_);
lean_dec(v_choiceStx_3263_);
return v___x_3346_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode___boxed(lean_object* v_choiceStx_3347_, lean_object* v_a_3348_, lean_object* v_a_3349_){
_start:
{
lean_object* v_res_3350_; 
v_res_3350_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode(v_choiceStx_3347_, v_a_3348_, v_a_3349_);
lean_dec_ref(v_a_3348_);
return v_res_3350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3351_, lean_object* v_m_3352_, lean_object* v_a_3353_){
_start:
{
lean_object* v___x_3354_; 
v___x_3354_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_m_3352_, v_a_3353_);
return v___x_3354_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3355_, lean_object* v_m_3356_, lean_object* v_a_3357_){
_start:
{
lean_object* v_res_3358_; 
v_res_3358_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1(v_00_u03b2_3355_, v_m_3356_, v_a_3357_);
lean_dec_ref(v_a_3357_);
lean_dec_ref(v_m_3356_);
return v_res_3358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_3359_, lean_object* v_m_3360_, lean_object* v_a_3361_, lean_object* v_b_3362_){
_start:
{
lean_object* v___x_3363_; 
v___x_3363_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(v_m_3360_, v_a_3361_, v_b_3362_);
return v___x_3363_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8(lean_object* v_00_u03b2_3364_, lean_object* v_a_3365_, lean_object* v_x_3366_){
_start:
{
lean_object* v___x_3367_; 
v___x_3367_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_3365_, v_x_3366_);
return v___x_3367_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___boxed(lean_object* v_00_u03b2_3368_, lean_object* v_a_3369_, lean_object* v_x_3370_){
_start:
{
lean_object* v_res_3371_; 
v_res_3371_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8(v_00_u03b2_3368_, v_a_3369_, v_x_3370_);
lean_dec(v_x_3370_);
lean_dec_ref(v_a_3369_);
return v_res_3371_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11(lean_object* v_00_u03b2_3372_, lean_object* v_a_3373_, lean_object* v_x_3374_){
_start:
{
uint8_t v___x_3375_; 
v___x_3375_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_3373_, v_x_3374_);
return v___x_3375_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___boxed(lean_object* v_00_u03b2_3376_, lean_object* v_a_3377_, lean_object* v_x_3378_){
_start:
{
uint8_t v_res_3379_; lean_object* v_r_3380_; 
v_res_3379_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11(v_00_u03b2_3376_, v_a_3377_, v_x_3378_);
lean_dec(v_x_3378_);
lean_dec_ref(v_a_3377_);
v_r_3380_ = lean_box(v_res_3379_);
return v_r_3380_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12(lean_object* v_00_u03b2_3381_, lean_object* v_data_3382_){
_start:
{
lean_object* v___x_3383_; 
v___x_3383_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(v_data_3382_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13(lean_object* v_00_u03b2_3384_, lean_object* v_a_3385_, lean_object* v_b_3386_, lean_object* v_x_3387_){
_start:
{
lean_object* v___x_3388_; 
v___x_3388_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_3385_, v_b_3386_, v_x_3387_);
return v___x_3388_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14(lean_object* v_00_u03b2_3389_, lean_object* v_i_3390_, lean_object* v_source_3391_, lean_object* v_target_3392_){
_start:
{
lean_object* v___x_3393_; 
v___x_3393_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(v_i_3390_, v_source_3391_, v_target_3392_);
return v___x_3393_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15(lean_object* v_00_u03b2_3394_, lean_object* v_x_3395_, lean_object* v_x_3396_){
_start:
{
lean_object* v___x_3397_; 
v___x_3397_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(v_x_3395_, v_x_3396_);
return v___x_3397_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(size_t v_sz_3398_, size_t v_i_3399_, lean_object* v_bs_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_){
_start:
{
uint8_t v___x_3403_; 
v___x_3403_ = lean_usize_dec_lt(v_i_3399_, v_sz_3398_);
if (v___x_3403_ == 0)
{
lean_object* v___x_3404_; 
v___x_3404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3404_, 0, v_bs_3400_);
lean_ctor_set(v___x_3404_, 1, v___y_3402_);
return v___x_3404_;
}
else
{
lean_object* v_v_3405_; lean_object* v___x_3406_; 
v_v_3405_ = lean_array_uget_borrowed(v_bs_3400_, v_i_3399_);
lean_inc(v_v_3405_);
v___x_3406_ = l_Lean_Fmt_fmt(v_v_3405_, v___y_3401_, v___y_3402_);
if (lean_ptr_tag(v___x_3406_) == 0)
{
lean_object* v_a_3407_; lean_object* v_a_3408_; lean_object* v___x_3409_; lean_object* v_bs_x27_3410_; size_t v___x_3411_; size_t v___x_3412_; lean_object* v___x_3413_; 
v_a_3407_ = lean_ctor_get(v___x_3406_, 0);
lean_inc(v_a_3407_);
v_a_3408_ = lean_ctor_get(v___x_3406_, 1);
lean_inc(v_a_3408_);
lean_dec_ref_known(v___x_3406_, 2);
v___x_3409_ = lean_unsigned_to_nat(0u);
v_bs_x27_3410_ = lean_array_uset(v_bs_3400_, v_i_3399_, v___x_3409_);
v___x_3411_ = ((size_t)1ULL);
v___x_3412_ = lean_usize_add(v_i_3399_, v___x_3411_);
v___x_3413_ = lean_array_uset(v_bs_x27_3410_, v_i_3399_, v_a_3407_);
v_i_3399_ = v___x_3412_;
v_bs_3400_ = v___x_3413_;
v___y_3402_ = v_a_3408_;
goto _start;
}
else
{
lean_object* v_a_3415_; lean_object* v_a_3416_; lean_object* v___x_3418_; uint8_t v_isShared_3419_; uint8_t v_isSharedCheck_3423_; 
lean_dec_ref(v_bs_3400_);
v_a_3415_ = lean_ctor_get(v___x_3406_, 0);
v_a_3416_ = lean_ctor_get(v___x_3406_, 1);
v_isSharedCheck_3423_ = !lean_is_exclusive(v___x_3406_);
if (v_isSharedCheck_3423_ == 0)
{
v___x_3418_ = v___x_3406_;
v_isShared_3419_ = v_isSharedCheck_3423_;
goto v_resetjp_3417_;
}
else
{
lean_inc(v_a_3416_);
lean_inc(v_a_3415_);
lean_dec(v___x_3406_);
v___x_3418_ = lean_box(0);
v_isShared_3419_ = v_isSharedCheck_3423_;
goto v_resetjp_3417_;
}
v_resetjp_3417_:
{
lean_object* v___x_3421_; 
if (v_isShared_3419_ == 0)
{
v___x_3421_ = v___x_3418_;
goto v_reusejp_3420_;
}
else
{
lean_object* v_reuseFailAlloc_3422_; 
v_reuseFailAlloc_3422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3422_, 0, v_a_3415_);
lean_ctor_set(v_reuseFailAlloc_3422_, 1, v_a_3416_);
v___x_3421_ = v_reuseFailAlloc_3422_;
goto v_reusejp_3420_;
}
v_reusejp_3420_:
{
return v___x_3421_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1___boxed(lean_object* v_sz_3424_, lean_object* v_i_3425_, lean_object* v_bs_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_){
_start:
{
size_t v_sz_boxed_3429_; size_t v_i_boxed_3430_; lean_object* v_res_3431_; 
v_sz_boxed_3429_ = lean_unbox_usize(v_sz_3424_);
lean_dec(v_sz_3424_);
v_i_boxed_3430_ = lean_unbox_usize(v_i_3425_);
lean_dec(v_i_3425_);
v_res_3431_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_boxed_3429_, v_i_boxed_3430_, v_bs_3426_, v___y_3427_, v___y_3428_);
lean_dec_ref(v___y_3427_);
return v_res_3431_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_3432_, lean_object* v_x_3433_){
_start:
{
if (!lean_is_scalar(v_x_3433_))
{
lean_object* v_key_3434_; lean_object* v_value_3435_; lean_object* v_tail_3436_; lean_object* v___x_3438_; uint8_t v_isShared_3439_; uint8_t v_isSharedCheck_3462_; 
v_key_3434_ = lean_ctor_get(v_x_3433_, 0);
v_value_3435_ = lean_ctor_get(v_x_3433_, 1);
v_tail_3436_ = lean_ctor_get(v_x_3433_, 2);
v_isSharedCheck_3462_ = !lean_is_exclusive(v_x_3433_);
if (v_isSharedCheck_3462_ == 0)
{
v___x_3438_ = v_x_3433_;
v_isShared_3439_ = v_isSharedCheck_3462_;
goto v_resetjp_3437_;
}
else
{
lean_inc(v_tail_3436_);
lean_inc(v_value_3435_);
lean_inc(v_key_3434_);
lean_dec(v_x_3433_);
v___x_3438_ = lean_box(0);
v_isShared_3439_ = v_isSharedCheck_3462_;
goto v_resetjp_3437_;
}
v_resetjp_3437_:
{
lean_object* v___x_3440_; uint64_t v___y_3442_; 
v___x_3440_ = lean_array_get_size(v_x_3432_);
if (lean_obj_tag(v_key_3434_) == 0)
{
uint64_t v___x_3460_; 
v___x_3460_ = 1723ULL;
v___y_3442_ = v___x_3460_;
goto v___jp_3441_;
}
else
{
uint64_t v_hash_3461_; 
v_hash_3461_ = lean_ctor_get_uint64(v_key_3434_, sizeof(void*)*2);
v___y_3442_ = v_hash_3461_;
goto v___jp_3441_;
}
v___jp_3441_:
{
uint64_t v___x_3443_; uint64_t v___x_3444_; uint64_t v_fold_3445_; uint64_t v___x_3446_; uint64_t v___x_3447_; uint64_t v___x_3448_; size_t v___x_3449_; size_t v___x_3450_; size_t v___x_3451_; size_t v___x_3452_; size_t v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3456_; 
v___x_3443_ = 32ULL;
v___x_3444_ = lean_uint64_shift_right(v___y_3442_, v___x_3443_);
v_fold_3445_ = lean_uint64_xor(v___y_3442_, v___x_3444_);
v___x_3446_ = 16ULL;
v___x_3447_ = lean_uint64_shift_right(v_fold_3445_, v___x_3446_);
v___x_3448_ = lean_uint64_xor(v_fold_3445_, v___x_3447_);
v___x_3449_ = lean_uint64_to_usize(v___x_3448_);
v___x_3450_ = lean_usize_of_nat(v___x_3440_);
v___x_3451_ = ((size_t)1ULL);
v___x_3452_ = lean_usize_sub(v___x_3450_, v___x_3451_);
v___x_3453_ = lean_usize_land(v___x_3449_, v___x_3452_);
v___x_3454_ = lean_array_uget_borrowed(v_x_3432_, v___x_3453_);
lean_inc(v___x_3454_);
if (v_isShared_3439_ == 0)
{
lean_ctor_set(v___x_3438_, 2, v___x_3454_);
v___x_3456_ = v___x_3438_;
goto v_reusejp_3455_;
}
else
{
lean_object* v_reuseFailAlloc_3459_; 
v_reuseFailAlloc_3459_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3459_, 0, v_key_3434_);
lean_ctor_set(v_reuseFailAlloc_3459_, 1, v_value_3435_);
lean_ctor_set(v_reuseFailAlloc_3459_, 2, v___x_3454_);
v___x_3456_ = v_reuseFailAlloc_3459_;
goto v_reusejp_3455_;
}
v_reusejp_3455_:
{
lean_object* v___x_3457_; 
v___x_3457_ = lean_array_uset(v_x_3432_, v___x_3453_, v___x_3456_);
v_x_3432_ = v___x_3457_;
v_x_3433_ = v_tail_3436_;
goto _start;
}
}
}
}
else
{
return v_x_3432_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(lean_object* v_i_3463_, lean_object* v_source_3464_, lean_object* v_target_3465_){
_start:
{
lean_object* v___x_3466_; uint8_t v___x_3467_; 
v___x_3466_ = lean_array_get_size(v_source_3464_);
v___x_3467_ = lean_nat_dec_lt(v_i_3463_, v___x_3466_);
if (v___x_3467_ == 0)
{
lean_dec_ref(v_source_3464_);
lean_dec(v_i_3463_);
return v_target_3465_;
}
else
{
lean_object* v_xs_3468_; lean_object* v_es_3469_; lean_object* v___x_3470_; lean_object* v_source_3471_; lean_object* v_target_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; 
v_xs_3468_ = lean_ensure_exclusive_array(v_source_3464_);
v_es_3469_ = lean_array_fget_borrowed(v_xs_3468_, v_i_3463_);
v___x_3470_ = lean_box(0);
v_source_3471_ = lean_array_fset_exclusive_no_dec(v_xs_3468_, v_i_3463_, v___x_3470_);
v_target_3472_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(v_target_3465_, v_es_3469_);
v___x_3473_ = lean_unsigned_to_nat(1u);
v___x_3474_ = lean_nat_add(v_i_3463_, v___x_3473_);
lean_dec(v_i_3463_);
v_i_3463_ = v___x_3474_;
v_source_3464_ = v_source_3471_;
v_target_3465_ = v_target_3472_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(lean_object* v_data_3476_){
_start:
{
lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v_nbuckets_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; lean_object* v___x_3484_; 
v___x_3477_ = lean_array_get_size(v_data_3476_);
v___x_3478_ = lean_unsigned_to_nat(2u);
v_nbuckets_3479_ = lean_nat_mul(v___x_3477_, v___x_3478_);
v___x_3480_ = lean_unsigned_to_nat(0u);
v___x_3481_ = lean_box(0);
v___x_3482_ = lean_mk_array(v_nbuckets_3479_, v___x_3481_);
v___x_3483_ = lean_array_propagate_mark(v_data_3476_, v___x_3482_);
v___x_3484_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(v___x_3480_, v_data_3476_, v___x_3483_);
return v___x_3484_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(lean_object* v_m_3485_, lean_object* v_a_3486_, lean_object* v_b_3487_){
_start:
{
lean_object* v_size_3488_; lean_object* v_buckets_3489_; lean_object* v___x_3490_; uint64_t v___y_3492_; 
v_size_3488_ = lean_ctor_get(v_m_3485_, 0);
v_buckets_3489_ = lean_ctor_get(v_m_3485_, 1);
v___x_3490_ = lean_array_get_size(v_buckets_3489_);
if (lean_obj_tag(v_a_3486_) == 0)
{
uint64_t v___x_3529_; 
v___x_3529_ = 1723ULL;
v___y_3492_ = v___x_3529_;
goto v___jp_3491_;
}
else
{
uint64_t v_hash_3530_; 
v_hash_3530_ = lean_ctor_get_uint64(v_a_3486_, sizeof(void*)*2);
v___y_3492_ = v_hash_3530_;
goto v___jp_3491_;
}
v___jp_3491_:
{
uint64_t v___x_3493_; uint64_t v___x_3494_; uint64_t v_fold_3495_; uint64_t v___x_3496_; uint64_t v___x_3497_; uint64_t v___x_3498_; size_t v___x_3499_; size_t v___x_3500_; size_t v___x_3501_; size_t v___x_3502_; size_t v___x_3503_; lean_object* v_bkt_3504_; uint8_t v___x_3505_; 
v___x_3493_ = 32ULL;
v___x_3494_ = lean_uint64_shift_right(v___y_3492_, v___x_3493_);
v_fold_3495_ = lean_uint64_xor(v___y_3492_, v___x_3494_);
v___x_3496_ = 16ULL;
v___x_3497_ = lean_uint64_shift_right(v_fold_3495_, v___x_3496_);
v___x_3498_ = lean_uint64_xor(v_fold_3495_, v___x_3497_);
v___x_3499_ = lean_uint64_to_usize(v___x_3498_);
v___x_3500_ = lean_usize_of_nat(v___x_3490_);
v___x_3501_ = ((size_t)1ULL);
v___x_3502_ = lean_usize_sub(v___x_3500_, v___x_3501_);
v___x_3503_ = lean_usize_land(v___x_3499_, v___x_3502_);
v_bkt_3504_ = lean_array_uget_borrowed(v_buckets_3489_, v___x_3503_);
v___x_3505_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_3486_, v_bkt_3504_);
if (v___x_3505_ == 0)
{
lean_object* v___x_3507_; uint8_t v_isShared_3508_; uint8_t v_isSharedCheck_3526_; 
lean_inc_ref(v_buckets_3489_);
lean_inc(v_size_3488_);
v_isSharedCheck_3526_ = !lean_is_exclusive(v_m_3485_);
if (v_isSharedCheck_3526_ == 0)
{
lean_object* v_unused_3527_; lean_object* v_unused_3528_; 
v_unused_3527_ = lean_ctor_get(v_m_3485_, 1);
lean_dec(v_unused_3527_);
v_unused_3528_ = lean_ctor_get(v_m_3485_, 0);
lean_dec(v_unused_3528_);
v___x_3507_ = v_m_3485_;
v_isShared_3508_ = v_isSharedCheck_3526_;
goto v_resetjp_3506_;
}
else
{
lean_dec(v_m_3485_);
v___x_3507_ = lean_box(0);
v_isShared_3508_ = v_isSharedCheck_3526_;
goto v_resetjp_3506_;
}
v_resetjp_3506_:
{
lean_object* v___x_3509_; lean_object* v_size_x27_3510_; lean_object* v___x_3511_; lean_object* v_buckets_x27_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; uint8_t v___x_3518_; 
v___x_3509_ = lean_unsigned_to_nat(1u);
v_size_x27_3510_ = lean_nat_add(v_size_3488_, v___x_3509_);
lean_dec(v_size_3488_);
lean_inc(v_bkt_3504_);
v___x_3511_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3511_, 0, v_a_3486_);
lean_ctor_set(v___x_3511_, 1, v_b_3487_);
lean_ctor_set(v___x_3511_, 2, v_bkt_3504_);
v_buckets_x27_3512_ = lean_array_uset(v_buckets_3489_, v___x_3503_, v___x_3511_);
v___x_3513_ = lean_unsigned_to_nat(4u);
v___x_3514_ = lean_nat_mul(v_size_x27_3510_, v___x_3513_);
v___x_3515_ = lean_unsigned_to_nat(3u);
v___x_3516_ = lean_nat_div(v___x_3514_, v___x_3515_);
lean_dec(v___x_3514_);
v___x_3517_ = lean_array_get_size(v_buckets_x27_3512_);
v___x_3518_ = lean_nat_dec_le(v___x_3516_, v___x_3517_);
lean_dec(v___x_3516_);
if (v___x_3518_ == 0)
{
lean_object* v_val_3519_; lean_object* v___x_3521_; 
v_val_3519_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(v_buckets_x27_3512_);
if (v_isShared_3508_ == 0)
{
lean_ctor_set(v___x_3507_, 1, v_val_3519_);
lean_ctor_set(v___x_3507_, 0, v_size_x27_3510_);
v___x_3521_ = v___x_3507_;
goto v_reusejp_3520_;
}
else
{
lean_object* v_reuseFailAlloc_3522_; 
v_reuseFailAlloc_3522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3522_, 0, v_size_x27_3510_);
lean_ctor_set(v_reuseFailAlloc_3522_, 1, v_val_3519_);
v___x_3521_ = v_reuseFailAlloc_3522_;
goto v_reusejp_3520_;
}
v_reusejp_3520_:
{
return v___x_3521_;
}
}
else
{
lean_object* v___x_3524_; 
if (v_isShared_3508_ == 0)
{
lean_ctor_set(v___x_3507_, 1, v_buckets_x27_3512_);
lean_ctor_set(v___x_3507_, 0, v_size_x27_3510_);
v___x_3524_ = v___x_3507_;
goto v_reusejp_3523_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v_size_x27_3510_);
lean_ctor_set(v_reuseFailAlloc_3525_, 1, v_buckets_x27_3512_);
v___x_3524_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3523_;
}
v_reusejp_3523_:
{
return v___x_3524_;
}
}
}
}
else
{
lean_dec(v_b_3487_);
lean_dec(v_a_3486_);
return v_m_3485_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixOperator(lean_object* v_op_3531_, lean_object* v_stx_3532_, lean_object* v_a_3533_, lean_object* v_a_3534_){
_start:
{
uint8_t v_sparse_3535_; uint8_t v_separateFinalOperand_3536_; lean_object* v_precs_x3f_3537_; lean_object* v_extendedChainKinds_3538_; lean_object* v___x_3540_; uint8_t v_isShared_3541_; uint8_t v_isSharedCheck_3579_; 
v_sparse_3535_ = lean_ctor_get_uint8(v_op_3531_, sizeof(void*)*2);
v_separateFinalOperand_3536_ = lean_ctor_get_uint8(v_op_3531_, sizeof(void*)*2 + 1);
v_precs_x3f_3537_ = lean_ctor_get(v_op_3531_, 0);
v_extendedChainKinds_3538_ = lean_ctor_get(v_op_3531_, 1);
v_isSharedCheck_3579_ = !lean_is_exclusive(v_op_3531_);
if (v_isSharedCheck_3579_ == 0)
{
v___x_3540_ = v_op_3531_;
v_isShared_3541_ = v_isSharedCheck_3579_;
goto v_resetjp_3539_;
}
else
{
lean_inc(v_extendedChainKinds_3538_);
lean_inc(v_precs_x3f_3537_);
lean_dec(v_op_3531_);
v___x_3540_ = lean_box(0);
v_isShared_3541_ = v_isSharedCheck_3579_;
goto v_resetjp_3539_;
}
v_resetjp_3539_:
{
lean_object* v_env_3542_; lean_object* v_opts_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3548_; 
v_env_3542_ = lean_ctor_get(v_a_3533_, 0);
v_opts_3543_ = lean_ctor_get(v_a_3533_, 3);
lean_inc(v_stx_3532_);
v___x_3544_ = l_Lean_Syntax_getKind(v_stx_3532_);
v___x_3545_ = lean_box(0);
v___x_3546_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(v_extendedChainKinds_3538_, v___x_3544_, v___x_3545_);
if (v_isShared_3541_ == 0)
{
lean_ctor_set(v___x_3540_, 1, v___x_3546_);
v___x_3548_ = v___x_3540_;
goto v_reusejp_3547_;
}
else
{
lean_object* v_reuseFailAlloc_3578_; 
v_reuseFailAlloc_3578_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3578_, 0, v_precs_x3f_3537_);
lean_ctor_set(v_reuseFailAlloc_3578_, 1, v___x_3546_);
lean_ctor_set_uint8(v_reuseFailAlloc_3578_, sizeof(void*)*2, v_sparse_3535_);
lean_ctor_set_uint8(v_reuseFailAlloc_3578_, sizeof(void*)*2 + 1, v_separateFinalOperand_3536_);
v___x_3548_ = v_reuseFailAlloc_3578_;
goto v_reusejp_3547_;
}
v_reusejp_3547_:
{
lean_object* v___x_3549_; size_t v_sz_3550_; size_t v___x_3551_; lean_object* v___x_3552_; 
v___x_3549_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_3542_, v_opts_3543_, v___x_3548_, v_stx_3532_);
lean_dec_ref(v___x_3548_);
v_sz_3550_ = lean_array_size(v___x_3549_);
v___x_3551_ = ((size_t)0ULL);
v___x_3552_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_3550_, v___x_3551_, v___x_3549_, v_a_3533_, v_a_3534_);
if (lean_ptr_tag(v___x_3552_) == 0)
{
lean_object* v_a_3553_; lean_object* v_a_3554_; lean_object* v___x_3556_; uint8_t v_isShared_3557_; uint8_t v_isSharedCheck_3568_; 
v_a_3553_ = lean_ctor_get(v___x_3552_, 0);
v_a_3554_ = lean_ctor_get(v___x_3552_, 1);
v_isSharedCheck_3568_ = !lean_is_exclusive(v___x_3552_);
if (v_isSharedCheck_3568_ == 0)
{
v___x_3556_ = v___x_3552_;
v_isShared_3557_ = v_isSharedCheck_3568_;
goto v_resetjp_3555_;
}
else
{
lean_inc(v_a_3554_);
lean_inc(v_a_3553_);
lean_dec(v___x_3552_);
v___x_3556_ = lean_box(0);
v_isShared_3557_ = v_isSharedCheck_3568_;
goto v_resetjp_3555_;
}
v_resetjp_3555_:
{
lean_object* v___y_3559_; uint8_t v___x_3564_; 
v___x_3564_ = 1;
if (v_sparse_3535_ == 0)
{
lean_object* v___x_3565_; 
v___x_3565_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3565_, 0, v___x_3564_);
lean_ctor_set_uint8(v___x_3565_, 1, v_sparse_3535_);
lean_ctor_set_uint8(v___x_3565_, 2, v___x_3564_);
lean_ctor_set_uint8(v___x_3565_, 3, v___x_3564_);
v___y_3559_ = v___x_3565_;
goto v___jp_3558_;
}
else
{
uint8_t v___x_3566_; lean_object* v___x_3567_; 
v___x_3566_ = 0;
v___x_3567_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_3567_, 0, v___x_3564_);
lean_ctor_set_uint8(v___x_3567_, 1, v___x_3566_);
lean_ctor_set_uint8(v___x_3567_, 2, v___x_3564_);
lean_ctor_set_uint8(v___x_3567_, 3, v___x_3566_);
lean_ctor_set_uint8(v___x_3567_, 4, v_separateFinalOperand_3536_);
v___y_3559_ = v___x_3567_;
goto v___jp_3558_;
}
v___jp_3558_:
{
lean_object* v___x_3560_; lean_object* v___x_3562_; 
v___x_3560_ = l_Lean_Fmt_Layouts_infixOperator(v_a_3553_, v___y_3559_);
lean_dec_ref(v___y_3559_);
if (v_isShared_3557_ == 0)
{
lean_ctor_set(v___x_3556_, 0, v___x_3560_);
v___x_3562_ = v___x_3556_;
goto v_reusejp_3561_;
}
else
{
lean_object* v_reuseFailAlloc_3563_; 
v_reuseFailAlloc_3563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3563_, 0, v___x_3560_);
lean_ctor_set(v_reuseFailAlloc_3563_, 1, v_a_3554_);
v___x_3562_ = v_reuseFailAlloc_3563_;
goto v_reusejp_3561_;
}
v_reusejp_3561_:
{
return v___x_3562_;
}
}
}
}
else
{
lean_object* v_a_3569_; lean_object* v_a_3570_; lean_object* v___x_3572_; uint8_t v_isShared_3573_; uint8_t v_isSharedCheck_3577_; 
v_a_3569_ = lean_ctor_get(v___x_3552_, 0);
v_a_3570_ = lean_ctor_get(v___x_3552_, 1);
v_isSharedCheck_3577_ = !lean_is_exclusive(v___x_3552_);
if (v_isSharedCheck_3577_ == 0)
{
v___x_3572_ = v___x_3552_;
v_isShared_3573_ = v_isSharedCheck_3577_;
goto v_resetjp_3571_;
}
else
{
lean_inc(v_a_3570_);
lean_inc(v_a_3569_);
lean_dec(v___x_3552_);
v___x_3572_ = lean_box(0);
v_isShared_3573_ = v_isSharedCheck_3577_;
goto v_resetjp_3571_;
}
v_resetjp_3571_:
{
lean_object* v___x_3575_; 
if (v_isShared_3573_ == 0)
{
v___x_3575_ = v___x_3572_;
goto v_reusejp_3574_;
}
else
{
lean_object* v_reuseFailAlloc_3576_; 
v_reuseFailAlloc_3576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3576_, 0, v_a_3569_);
lean_ctor_set(v_reuseFailAlloc_3576_, 1, v_a_3570_);
v___x_3575_ = v_reuseFailAlloc_3576_;
goto v_reusejp_3574_;
}
v_reusejp_3574_:
{
return v___x_3575_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixOperator___boxed(lean_object* v_op_3580_, lean_object* v_stx_3581_, lean_object* v_a_3582_, lean_object* v_a_3583_){
_start:
{
lean_object* v_res_3584_; 
v_res_3584_ = l_Lean_Fmt_fmtInfixOperator(v_op_3580_, v_stx_3581_, v_a_3582_, v_a_3583_);
lean_dec_ref(v_a_3582_);
return v_res_3584_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0(lean_object* v_00_u03b2_3585_, lean_object* v_m_3586_, lean_object* v_a_3587_, lean_object* v_b_3588_){
_start:
{
lean_object* v___x_3589_; 
v___x_3589_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(v_m_3586_, v_a_3587_, v_b_3588_);
return v___x_3589_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0(lean_object* v_00_u03b2_3590_, lean_object* v_data_3591_){
_start:
{
lean_object* v___x_3592_; 
v___x_3592_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(v_data_3591_);
return v___x_3592_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3593_, lean_object* v_i_3594_, lean_object* v_source_3595_, lean_object* v_target_3596_){
_start:
{
lean_object* v___x_3597_; 
v___x_3597_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(v_i_3594_, v_source_3595_, v_target_3596_);
return v___x_3597_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_3598_, lean_object* v_x_3599_, lean_object* v_x_3600_){
_start:
{
lean_object* v___x_3601_; 
v___x_3601_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(v_x_3599_, v_x_3600_);
return v___x_3601_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(lean_object* v_x_3602_, lean_object* v_x_3603_){
_start:
{
if (!lean_is_scalar(v_x_3602_))
{
if (!lean_is_scalar(v_x_3603_))
{
lean_object* v_val_3607_; lean_object* v_val_3608_; uint8_t v___x_3609_; 
v_val_3607_ = lean_ctor_get(v_x_3602_, 0);
v_val_3608_ = lean_ctor_get(v_x_3603_, 0);
v___x_3609_ = lean_string_dec_eq(v_val_3607_, v_val_3608_);
return v___x_3609_;
}
else
{
uint8_t v___x_3606_; 
v___x_3606_ = 0;
return v___x_3606_;
}
}
else
{
if (!lean_is_scalar(v_x_3603_))
{
uint8_t v___x_3605_; 
v___x_3605_ = 0;
return v___x_3605_;
}
else
{
uint8_t v___x_3604_; 
v___x_3604_ = 1;
return v___x_3604_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0___boxed(lean_object* v_x_3610_, lean_object* v_x_3611_){
_start:
{
uint8_t v_res_3612_; lean_object* v_r_3613_; 
v_res_3612_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v_x_3610_, v_x_3611_);
lean_dec(v_x_3611_);
lean_dec(v_x_3610_);
v_r_3613_ = lean_box(v_res_3612_);
return v_r_3613_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(lean_object* v_msg_3614_){
_start:
{
lean_object* v___x_3615_; lean_object* v___x_3616_; 
v___x_3615_ = l_String_instInhabitedSlice;
v___x_3616_ = lean_panic_fn_borrowed(v___x_3615_, v_msg_3614_);
return v___x_3616_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(lean_object* v_s_3617_, lean_object* v_a_3618_, uint8_t v_b_3619_){
_start:
{
lean_object* v_str_3620_; lean_object* v_startInclusive_3621_; lean_object* v_endExclusive_3622_; lean_object* v___x_3623_; uint8_t v_decide_3624_; 
v_str_3620_ = lean_ctor_get(v_s_3617_, 0);
v_startInclusive_3621_ = lean_ctor_get(v_s_3617_, 1);
v_endExclusive_3622_ = lean_ctor_get(v_s_3617_, 2);
v___x_3623_ = lean_nat_sub(v_endExclusive_3622_, v_startInclusive_3621_);
v_decide_3624_ = lean_nat_dec_eq(v_a_3618_, v___x_3623_);
lean_dec(v___x_3623_);
if (v_decide_3624_ == 0)
{
lean_object* v___x_3625_; uint32_t v___x_3626_; uint32_t v___x_3627_; uint8_t v___x_3628_; 
v___x_3625_ = lean_nat_add(v_startInclusive_3621_, v_a_3618_);
lean_dec(v_a_3618_);
v___x_3626_ = lean_string_utf8_get_fast(v_str_3620_, v___x_3625_);
v___x_3627_ = l_Lean_idEndEscape;
v___x_3628_ = lean_uint32_dec_eq(v___x_3626_, v___x_3627_);
if (v___x_3628_ == 0)
{
lean_object* v___x_3629_; lean_object* v___x_3630_; 
v___x_3629_ = lean_string_utf8_next_fast(v_str_3620_, v___x_3625_);
lean_dec(v___x_3625_);
v___x_3630_ = lean_nat_sub(v___x_3629_, v_startInclusive_3621_);
v_a_3618_ = v___x_3630_;
v_b_3619_ = v___x_3628_;
goto _start;
}
else
{
lean_dec(v___x_3625_);
return v___x_3628_;
}
}
else
{
lean_dec(v_a_3618_);
return v_b_3619_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg___boxed(lean_object* v_s_3632_, lean_object* v_a_3633_, lean_object* v_b_3634_){
_start:
{
uint8_t v_b_boxed_3635_; uint8_t v_res_3636_; lean_object* v_r_3637_; 
v_b_boxed_3635_ = lean_unbox(v_b_3634_);
v_res_3636_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3632_, v_a_3633_, v_b_boxed_3635_);
lean_dec_ref(v_s_3632_);
v_r_3637_ = lean_box(v_res_3636_);
return v_r_3637_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(lean_object* v_s_3638_){
_start:
{
lean_object* v_searcher_3639_; uint8_t v___x_3640_; uint8_t v___x_3641_; 
v_searcher_3639_ = lean_unsigned_to_nat(0u);
v___x_3640_ = 0;
v___x_3641_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3638_, v_searcher_3639_, v___x_3640_);
return v___x_3641_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1___boxed(lean_object* v_s_3642_){
_start:
{
uint8_t v_res_3643_; lean_object* v_r_3644_; 
v_res_3643_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v_s_3642_);
lean_dec_ref(v_s_3642_);
v_r_3644_ = lean_box(v_res_3643_);
return v_r_3644_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(lean_object* v_s_3645_, lean_object* v_pos_3646_){
_start:
{
lean_object* v_str_3647_; lean_object* v_startInclusive_3648_; lean_object* v_endExclusive_3649_; lean_object* v___x_3650_; lean_object* v___x_3657_; lean_object* v___x_3658_; uint8_t v_decide_3659_; 
v_str_3647_ = lean_ctor_get(v_s_3645_, 0);
v_startInclusive_3648_ = lean_ctor_get(v_s_3645_, 1);
v_endExclusive_3649_ = lean_ctor_get(v_s_3645_, 2);
v___x_3650_ = lean_nat_add(v_startInclusive_3648_, v_pos_3646_);
v___x_3657_ = lean_unsigned_to_nat(0u);
v___x_3658_ = lean_nat_sub(v_endExclusive_3649_, v___x_3650_);
v_decide_3659_ = lean_nat_dec_eq(v___x_3657_, v___x_3658_);
lean_dec(v___x_3658_);
if (v_decide_3659_ == 0)
{
uint32_t v___x_3660_; uint32_t v___x_3682_; uint8_t v___x_3683_; 
v___x_3660_ = lean_string_utf8_get_fast(v_str_3647_, v___x_3650_);
v___x_3682_ = 65;
v___x_3683_ = lean_uint32_dec_le(v___x_3682_, v___x_3660_);
if (v___x_3683_ == 0)
{
goto v___jp_3677_;
}
else
{
uint32_t v___x_3684_; uint8_t v___x_3685_; 
v___x_3684_ = 90;
v___x_3685_ = lean_uint32_dec_le(v___x_3660_, v___x_3684_);
if (v___x_3685_ == 0)
{
goto v___jp_3677_;
}
else
{
goto v___jp_3651_;
}
}
v___jp_3661_:
{
uint32_t v___x_3662_; uint8_t v___x_3663_; 
v___x_3662_ = 95;
v___x_3663_ = lean_uint32_dec_eq(v___x_3660_, v___x_3662_);
if (v___x_3663_ == 0)
{
uint32_t v___x_3664_; uint8_t v___x_3665_; 
v___x_3664_ = 39;
v___x_3665_ = lean_uint32_dec_eq(v___x_3660_, v___x_3664_);
if (v___x_3665_ == 0)
{
uint32_t v___x_3666_; uint8_t v___x_3667_; 
v___x_3666_ = 33;
v___x_3667_ = lean_uint32_dec_eq(v___x_3660_, v___x_3666_);
if (v___x_3667_ == 0)
{
uint32_t v___x_3668_; uint8_t v___x_3669_; 
v___x_3668_ = 63;
v___x_3669_ = lean_uint32_dec_eq(v___x_3660_, v___x_3668_);
if (v___x_3669_ == 0)
{
uint8_t v___x_3670_; 
v___x_3670_ = l_Lean_isLetterLike(v___x_3660_);
if (v___x_3670_ == 0)
{
uint8_t v___x_3671_; 
v___x_3671_ = l_Lean_isSubScriptAlnum(v___x_3660_);
if (v___x_3671_ == 0)
{
lean_dec(v___x_3650_);
return v_pos_3646_;
}
else
{
goto v___jp_3651_;
}
}
else
{
goto v___jp_3651_;
}
}
else
{
goto v___jp_3651_;
}
}
else
{
goto v___jp_3651_;
}
}
else
{
goto v___jp_3651_;
}
}
else
{
goto v___jp_3651_;
}
}
v___jp_3672_:
{
uint32_t v___x_3673_; uint8_t v___x_3674_; 
v___x_3673_ = 48;
v___x_3674_ = lean_uint32_dec_le(v___x_3673_, v___x_3660_);
if (v___x_3674_ == 0)
{
goto v___jp_3661_;
}
else
{
uint32_t v___x_3675_; uint8_t v___x_3676_; 
v___x_3675_ = 57;
v___x_3676_ = lean_uint32_dec_le(v___x_3660_, v___x_3675_);
if (v___x_3676_ == 0)
{
goto v___jp_3661_;
}
else
{
goto v___jp_3651_;
}
}
}
v___jp_3677_:
{
uint32_t v___x_3678_; uint8_t v___x_3679_; 
v___x_3678_ = 97;
v___x_3679_ = lean_uint32_dec_le(v___x_3678_, v___x_3660_);
if (v___x_3679_ == 0)
{
goto v___jp_3672_;
}
else
{
uint32_t v___x_3680_; uint8_t v___x_3681_; 
v___x_3680_ = 122;
v___x_3681_ = lean_uint32_dec_le(v___x_3660_, v___x_3680_);
if (v___x_3681_ == 0)
{
goto v___jp_3672_;
}
else
{
goto v___jp_3651_;
}
}
}
}
else
{
lean_dec(v___x_3650_);
return v_pos_3646_;
}
v___jp_3651_:
{
lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; uint8_t v___x_3655_; 
v___x_3652_ = lean_string_utf8_next_fast(v_str_3647_, v___x_3650_);
v___x_3653_ = lean_nat_sub(v___x_3652_, v___x_3650_);
lean_dec(v___x_3650_);
v___x_3654_ = lean_nat_add(v_pos_3646_, v___x_3653_);
lean_dec(v___x_3653_);
v___x_3655_ = lean_nat_dec_lt(v_pos_3646_, v___x_3654_);
if (v___x_3655_ == 0)
{
lean_dec(v___x_3654_);
return v_pos_3646_;
}
else
{
lean_dec(v_pos_3646_);
v_pos_3646_ = v___x_3654_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2___boxed(lean_object* v_s_3686_, lean_object* v_pos_3687_){
_start:
{
lean_object* v_res_3688_; 
v_res_3688_ = l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(v_s_3686_, v_pos_3687_);
lean_dec_ref(v_s_3686_);
return v_res_3688_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPrefixOperator___closed__0(void){
_start:
{
uint32_t v___x_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; 
v___x_3689_ = l_Lean_idBeginEscape;
v___x_3690_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_3691_ = lean_string_push(v___x_3690_, v___x_3689_);
return v___x_3691_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPrefixOperator___closed__1(void){
_start:
{
uint32_t v___x_3692_; lean_object* v___x_3693_; lean_object* v___x_3694_; 
v___x_3692_ = l_Lean_idEndEscape;
v___x_3693_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_3694_ = lean_string_push(v___x_3693_, v___x_3692_);
return v___x_3694_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixOperator(lean_object* v_stx_3695_, lean_object* v_a_3696_, lean_object* v_a_3697_){
_start:
{
lean_object* v___y_3699_; lean_object* v___y_3700_; lean_object* v___y_3701_; uint8_t v___y_3702_; lean_object* v___x_3705_; lean_object* v___x_3706_; uint8_t v___x_3707_; 
v___x_3705_ = l_Lean_Syntax_getNumArgs(v_stx_3695_);
v___x_3706_ = lean_unsigned_to_nat(2u);
v___x_3707_ = lean_nat_dec_eq(v___x_3705_, v___x_3706_);
lean_dec(v___x_3705_);
if (v___x_3707_ == 0)
{
lean_object* v___x_3708_; lean_object* v___x_3709_; 
v___x_3708_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3709_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3709_, 0, v___x_3708_);
lean_ctor_set(v___x_3709_, 1, v_a_3697_);
return v___x_3709_;
}
else
{
lean_object* v___x_3710_; lean_object* v___x_3711_; 
v___x_3710_ = lean_unsigned_to_nat(0u);
v___x_3711_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3695_, v___x_3710_, v_a_3697_);
if (lean_ptr_tag(v___x_3711_) == 0)
{
lean_object* v_a_3712_; lean_object* v_a_3713_; lean_object* v___x_3714_; lean_object* v___y_3716_; lean_object* v___y_3751_; lean_object* v_startInclusive_3752_; lean_object* v_endExclusive_3753_; uint32_t v___y_3773_; uint32_t v___y_3778_; uint32_t v___y_3784_; lean_object* v___x_3798_; uint8_t v___x_3799_; 
v_a_3712_ = lean_ctor_get(v___x_3711_, 0);
lean_inc(v_a_3712_);
v_a_3713_ = lean_ctor_get(v___x_3711_, 1);
lean_inc(v_a_3713_);
lean_dec_ref_known(v___x_3711_, 2);
v___x_3714_ = l_Lean_Syntax_getAtomVal(v_a_3712_);
v___x_3798_ = lean_string_utf8_byte_size(v___x_3714_);
v___x_3799_ = lean_nat_dec_lt(v___x_3710_, v___x_3798_);
if (v___x_3799_ == 0)
{
lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; 
v___x_3800_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3801_ = lean_string_append(v___x_3800_, v___x_3714_);
v___x_3802_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3803_ = lean_string_append(v___x_3801_, v___x_3802_);
v___x_3804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3804_, 0, v___x_3803_);
v___y_3716_ = v___x_3804_;
goto v___jp_3715_;
}
else
{
uint8_t v_c_3805_; uint8_t v___x_3814_; uint8_t v___x_3815_; 
v_c_3805_ = lean_string_get_byte_fast(v___x_3714_, v___x_3710_);
v___x_3814_ = 97;
v___x_3815_ = lean_uint8_dec_le(v___x_3814_, v_c_3805_);
if (v___x_3815_ == 0)
{
goto v___jp_3809_;
}
else
{
uint8_t v___x_3816_; uint8_t v___x_3817_; 
v___x_3816_ = 122;
v___x_3817_ = lean_uint8_dec_le(v_c_3805_, v___x_3816_);
if (v___x_3817_ == 0)
{
goto v___jp_3809_;
}
else
{
goto v___jp_3794_;
}
}
v___jp_3806_:
{
uint8_t v___x_3807_; uint8_t v___x_3808_; 
v___x_3807_ = 95;
v___x_3808_ = lean_uint8_dec_eq(v_c_3805_, v___x_3807_);
if (v___x_3808_ == 0)
{
goto v___jp_3789_;
}
else
{
goto v___jp_3794_;
}
}
v___jp_3809_:
{
uint8_t v___x_3810_; uint8_t v___x_3811_; 
v___x_3810_ = 65;
v___x_3811_ = lean_uint8_dec_le(v___x_3810_, v_c_3805_);
if (v___x_3811_ == 0)
{
goto v___jp_3806_;
}
else
{
uint8_t v___x_3812_; uint8_t v___x_3813_; 
v___x_3812_ = 90;
v___x_3813_ = lean_uint8_dec_le(v_c_3805_, v___x_3812_);
if (v___x_3813_ == 0)
{
goto v___jp_3806_;
}
else
{
goto v___jp_3794_;
}
}
}
}
v___jp_3715_:
{
lean_object* v___x_3717_; 
v___x_3717_ = l_Lean_Fmt_fmt(v_a_3712_, v_a_3696_, v_a_3713_);
if (lean_ptr_tag(v___x_3717_) == 0)
{
lean_object* v_a_3718_; lean_object* v_a_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; 
v_a_3718_ = lean_ctor_get(v___x_3717_, 0);
lean_inc(v_a_3718_);
v_a_3719_ = lean_ctor_get(v___x_3717_, 1);
lean_inc(v_a_3719_);
lean_dec_ref_known(v___x_3717_, 2);
v___x_3720_ = lean_unsigned_to_nat(1u);
v___x_3721_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3695_, v___x_3720_, v_a_3719_);
if (lean_ptr_tag(v___x_3721_) == 0)
{
lean_object* v_a_3722_; lean_object* v_a_3723_; lean_object* v___x_3724_; 
v_a_3722_ = lean_ctor_get(v___x_3721_, 0);
lean_inc(v_a_3722_);
v_a_3723_ = lean_ctor_get(v___x_3721_, 1);
lean_inc(v_a_3723_);
lean_dec_ref_known(v___x_3721_, 2);
v___x_3724_ = l_Lean_Fmt_fmt(v_a_3722_, v_a_3696_, v_a_3723_);
if (lean_ptr_tag(v___x_3724_) == 0)
{
lean_object* v_a_3725_; lean_object* v_a_3726_; lean_object* v___x_3727_; uint8_t v___x_3728_; 
v_a_3725_ = lean_ctor_get(v___x_3724_, 0);
lean_inc(v_a_3725_);
v_a_3726_ = lean_ctor_get(v___x_3724_, 1);
lean_inc(v_a_3726_);
lean_dec_ref_known(v___x_3724_, 2);
v___x_3727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3727_, 0, v___x_3714_);
v___x_3728_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v___y_3716_, v___x_3727_);
lean_dec_ref_known(v___x_3727_, 1);
lean_dec(v___y_3716_);
if (v___x_3728_ == 0)
{
uint8_t v___x_3729_; 
v___x_3729_ = 1;
v___y_3699_ = v_a_3726_;
v___y_3700_ = v_a_3725_;
v___y_3701_ = v_a_3718_;
v___y_3702_ = v___x_3729_;
goto v___jp_3698_;
}
else
{
uint8_t v___x_3730_; 
v___x_3730_ = 2;
v___y_3699_ = v_a_3726_;
v___y_3700_ = v_a_3725_;
v___y_3701_ = v_a_3718_;
v___y_3702_ = v___x_3730_;
goto v___jp_3698_;
}
}
else
{
lean_dec(v_a_3718_);
lean_dec(v___y_3716_);
lean_dec_ref(v___x_3714_);
return v___x_3724_;
}
}
else
{
lean_object* v_a_3731_; lean_object* v_a_3732_; lean_object* v___x_3734_; uint8_t v_isShared_3735_; uint8_t v_isSharedCheck_3739_; 
lean_dec(v_a_3718_);
lean_dec(v___y_3716_);
lean_dec_ref(v___x_3714_);
v_a_3731_ = lean_ctor_get(v___x_3721_, 0);
v_a_3732_ = lean_ctor_get(v___x_3721_, 1);
v_isSharedCheck_3739_ = !lean_is_exclusive(v___x_3721_);
if (v_isSharedCheck_3739_ == 0)
{
v___x_3734_ = v___x_3721_;
v_isShared_3735_ = v_isSharedCheck_3739_;
goto v_resetjp_3733_;
}
else
{
lean_inc(v_a_3732_);
lean_inc(v_a_3731_);
lean_dec(v___x_3721_);
v___x_3734_ = lean_box(0);
v_isShared_3735_ = v_isSharedCheck_3739_;
goto v_resetjp_3733_;
}
v_resetjp_3733_:
{
lean_object* v___x_3737_; 
if (v_isShared_3735_ == 0)
{
v___x_3737_ = v___x_3734_;
goto v_reusejp_3736_;
}
else
{
lean_object* v_reuseFailAlloc_3738_; 
v_reuseFailAlloc_3738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3738_, 0, v_a_3731_);
lean_ctor_set(v_reuseFailAlloc_3738_, 1, v_a_3732_);
v___x_3737_ = v_reuseFailAlloc_3738_;
goto v_reusejp_3736_;
}
v_reusejp_3736_:
{
return v___x_3737_;
}
}
}
}
else
{
lean_dec(v___y_3716_);
lean_dec_ref(v___x_3714_);
return v___x_3717_;
}
}
v___jp_3740_:
{
lean_object* v___x_3741_; lean_object* v___x_3742_; uint8_t v___x_3743_; 
v___x_3741_ = lean_string_utf8_byte_size(v___x_3714_);
lean_inc_ref(v___x_3714_);
v___x_3742_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3742_, 0, v___x_3714_);
lean_ctor_set(v___x_3742_, 1, v___x_3710_);
lean_ctor_set(v___x_3742_, 2, v___x_3741_);
v___x_3743_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v___x_3742_);
lean_dec_ref_known(v___x_3742_, 3);
if (v___x_3743_ == 0)
{
lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; 
v___x_3744_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3745_ = lean_string_append(v___x_3744_, v___x_3714_);
v___x_3746_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3747_ = lean_string_append(v___x_3745_, v___x_3746_);
v___x_3748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3748_, 0, v___x_3747_);
v___y_3716_ = v___x_3748_;
goto v___jp_3715_;
}
else
{
lean_object* v___x_3749_; 
v___x_3749_ = lean_box(0);
v___y_3716_ = v___x_3749_;
goto v___jp_3715_;
}
}
v___jp_3750_:
{
lean_object* v___x_3754_; lean_object* v___x_3755_; uint8_t v_decide_3756_; 
v___x_3754_ = l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(v___y_3751_, v___x_3710_);
lean_dec_ref(v___y_3751_);
v___x_3755_ = lean_nat_sub(v_endExclusive_3753_, v_startInclusive_3752_);
lean_dec(v_startInclusive_3752_);
lean_dec(v_endExclusive_3753_);
v_decide_3756_ = lean_nat_dec_eq(v___x_3754_, v___x_3755_);
lean_dec(v___x_3755_);
lean_dec(v___x_3754_);
if (v_decide_3756_ == 0)
{
goto v___jp_3740_;
}
else
{
lean_object* v___x_3757_; 
lean_inc_ref(v___x_3714_);
v___x_3757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3757_, 0, v___x_3714_);
v___y_3716_ = v___x_3757_;
goto v___jp_3715_;
}
}
v___jp_3758_:
{
lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v_startInclusive_3761_; lean_object* v_endExclusive_3762_; 
v___x_3759_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_3760_ = l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(v___x_3759_);
v_startInclusive_3761_ = lean_ctor_get(v___x_3760_, 1);
lean_inc(v_startInclusive_3761_);
v_endExclusive_3762_ = lean_ctor_get(v___x_3760_, 2);
lean_inc(v_endExclusive_3762_);
v___y_3751_ = v___x_3760_;
v_startInclusive_3752_ = v_startInclusive_3761_;
v_endExclusive_3753_ = v_endExclusive_3762_;
goto v___jp_3750_;
}
v___jp_3763_:
{
lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; uint8_t v___x_3768_; 
v___x_3764_ = lean_string_utf8_byte_size(v___x_3714_);
lean_inc_ref(v___x_3714_);
v___x_3765_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3765_, 0, v___x_3714_);
lean_ctor_set(v___x_3765_, 1, v___x_3710_);
lean_ctor_set(v___x_3765_, 2, v___x_3764_);
v___x_3766_ = lean_unsigned_to_nat(1u);
v___x_3767_ = l_Substring_Raw_nextn(v___x_3765_, v___x_3766_, v___x_3710_);
lean_dec_ref_known(v___x_3765_, 3);
v___x_3768_ = lean_string_is_valid_pos(v___x_3714_, v___x_3767_);
if (v___x_3768_ == 0)
{
lean_dec(v___x_3767_);
goto v___jp_3758_;
}
else
{
uint8_t v___x_3769_; 
v___x_3769_ = lean_string_is_valid_pos(v___x_3714_, v___x_3764_);
if (v___x_3769_ == 0)
{
lean_dec(v___x_3767_);
goto v___jp_3758_;
}
else
{
uint8_t v___x_3770_; 
v___x_3770_ = lean_nat_dec_le(v___x_3767_, v___x_3764_);
if (v___x_3770_ == 0)
{
lean_dec(v___x_3767_);
goto v___jp_3758_;
}
else
{
lean_object* v___x_3771_; 
lean_inc(v___x_3767_);
lean_inc_ref(v___x_3714_);
v___x_3771_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3771_, 0, v___x_3714_);
lean_ctor_set(v___x_3771_, 1, v___x_3767_);
lean_ctor_set(v___x_3771_, 2, v___x_3764_);
v___y_3751_ = v___x_3771_;
v_startInclusive_3752_ = v___x_3767_;
v_endExclusive_3753_ = v___x_3764_;
goto v___jp_3750_;
}
}
}
}
v___jp_3772_:
{
uint32_t v___x_3774_; uint8_t v___x_3775_; 
v___x_3774_ = 95;
v___x_3775_ = lean_uint32_dec_eq(v___y_3773_, v___x_3774_);
if (v___x_3775_ == 0)
{
uint8_t v___x_3776_; 
v___x_3776_ = l_Lean_isLetterLike(v___y_3773_);
if (v___x_3776_ == 0)
{
goto v___jp_3740_;
}
else
{
goto v___jp_3763_;
}
}
else
{
goto v___jp_3763_;
}
}
v___jp_3777_:
{
uint32_t v___x_3779_; uint8_t v___x_3780_; 
v___x_3779_ = 97;
v___x_3780_ = lean_uint32_dec_le(v___x_3779_, v___y_3778_);
if (v___x_3780_ == 0)
{
v___y_3773_ = v___y_3778_;
goto v___jp_3772_;
}
else
{
uint32_t v___x_3781_; uint8_t v___x_3782_; 
v___x_3781_ = 122;
v___x_3782_ = lean_uint32_dec_le(v___y_3778_, v___x_3781_);
if (v___x_3782_ == 0)
{
v___y_3773_ = v___y_3778_;
goto v___jp_3772_;
}
else
{
goto v___jp_3763_;
}
}
}
v___jp_3783_:
{
uint32_t v___x_3785_; uint8_t v___x_3786_; 
v___x_3785_ = 65;
v___x_3786_ = lean_uint32_dec_le(v___x_3785_, v___y_3784_);
if (v___x_3786_ == 0)
{
v___y_3778_ = v___y_3784_;
goto v___jp_3777_;
}
else
{
uint32_t v___x_3787_; uint8_t v___x_3788_; 
v___x_3787_ = 90;
v___x_3788_ = lean_uint32_dec_le(v___y_3784_, v___x_3787_);
if (v___x_3788_ == 0)
{
v___y_3778_ = v___y_3784_;
goto v___jp_3777_;
}
else
{
goto v___jp_3763_;
}
}
}
v___jp_3789_:
{
lean_object* v___x_3790_; uint8_t v_decide_3791_; 
v___x_3790_ = lean_string_utf8_byte_size(v___x_3714_);
v_decide_3791_ = lean_nat_dec_eq(v___x_3710_, v___x_3790_);
if (v_decide_3791_ == 0)
{
uint32_t v___x_3792_; 
v___x_3792_ = lean_string_utf8_get_fast(v___x_3714_, v___x_3710_);
v___y_3784_ = v___x_3792_;
goto v___jp_3783_;
}
else
{
uint32_t v___x_3793_; 
v___x_3793_ = 65;
v___y_3784_ = v___x_3793_;
goto v___jp_3783_;
}
}
v___jp_3794_:
{
lean_object* v___x_3795_; uint8_t v___x_3796_; 
v___x_3795_ = lean_unsigned_to_nat(1u);
v___x_3796_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v___x_3714_, v___x_3795_);
if (v___x_3796_ == 0)
{
goto v___jp_3789_;
}
else
{
lean_object* v___x_3797_; 
lean_inc_ref(v___x_3714_);
v___x_3797_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3797_, 0, v___x_3714_);
v___y_3716_ = v___x_3797_;
goto v___jp_3715_;
}
}
}
else
{
lean_object* v_a_3818_; lean_object* v_a_3819_; lean_object* v___x_3821_; uint8_t v_isShared_3822_; uint8_t v_isSharedCheck_3826_; 
v_a_3818_ = lean_ctor_get(v___x_3711_, 0);
v_a_3819_ = lean_ctor_get(v___x_3711_, 1);
v_isSharedCheck_3826_ = !lean_is_exclusive(v___x_3711_);
if (v_isSharedCheck_3826_ == 0)
{
v___x_3821_ = v___x_3711_;
v_isShared_3822_ = v_isSharedCheck_3826_;
goto v_resetjp_3820_;
}
else
{
lean_inc(v_a_3819_);
lean_inc(v_a_3818_);
lean_dec(v___x_3711_);
v___x_3821_ = lean_box(0);
v_isShared_3822_ = v_isSharedCheck_3826_;
goto v_resetjp_3820_;
}
v_resetjp_3820_:
{
lean_object* v___x_3824_; 
if (v_isShared_3822_ == 0)
{
v___x_3824_ = v___x_3821_;
goto v_reusejp_3823_;
}
else
{
lean_object* v_reuseFailAlloc_3825_; 
v_reuseFailAlloc_3825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3825_, 0, v_a_3818_);
lean_ctor_set(v_reuseFailAlloc_3825_, 1, v_a_3819_);
v___x_3824_ = v_reuseFailAlloc_3825_;
goto v_reusejp_3823_;
}
v_reusejp_3823_:
{
return v___x_3824_;
}
}
}
}
v___jp_3698_:
{
lean_object* v___x_3703_; lean_object* v___x_3704_; 
v___x_3703_ = l_Lean_Fmt_Layouts_prefixOperator(v___y_3701_, v___y_3700_, v___y_3702_);
v___x_3704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3704_, 0, v___x_3703_);
lean_ctor_set(v___x_3704_, 1, v___y_3699_);
return v___x_3704_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixOperator___boxed(lean_object* v_stx_3827_, lean_object* v_a_3828_, lean_object* v_a_3829_){
_start:
{
lean_object* v_res_3830_; 
v_res_3830_ = l_Lean_Fmt_fmtPrefixOperator(v_stx_3827_, v_a_3828_, v_a_3829_);
lean_dec_ref(v_a_3828_);
lean_dec(v_stx_3827_);
return v_res_3830_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1(lean_object* v_s_3831_, lean_object* v_inst_3832_, lean_object* v_R_3833_, lean_object* v_a_3834_, uint8_t v_b_3835_, lean_object* v_c_3836_){
_start:
{
uint8_t v___x_3837_; 
v___x_3837_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3831_, v_a_3834_, v_b_3835_);
return v___x_3837_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___boxed(lean_object* v_s_3838_, lean_object* v_inst_3839_, lean_object* v_R_3840_, lean_object* v_a_3841_, lean_object* v_b_3842_, lean_object* v_c_3843_){
_start:
{
uint8_t v_b_boxed_3844_; uint8_t v_res_3845_; lean_object* v_r_3846_; 
v_b_boxed_3844_ = lean_unbox(v_b_3842_);
v_res_3845_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1(v_s_3838_, v_inst_3839_, v_R_3840_, v_a_3841_, v_b_boxed_3844_, v_c_3843_);
lean_dec_ref(v_s_3838_);
v_r_3846_ = lean_box(v_res_3845_);
return v_r_3846_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixOperator(lean_object* v_stx_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_){
_start:
{
lean_object* v___x_3850_; lean_object* v___x_3851_; uint8_t v___x_3852_; 
v___x_3850_ = l_Lean_Syntax_getNumArgs(v_stx_3847_);
v___x_3851_ = lean_unsigned_to_nat(2u);
v___x_3852_ = lean_nat_dec_eq(v___x_3850_, v___x_3851_);
lean_dec(v___x_3850_);
if (v___x_3852_ == 0)
{
lean_object* v___x_3853_; lean_object* v___x_3854_; 
v___x_3853_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3854_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3854_, 0, v___x_3853_);
lean_ctor_set(v___x_3854_, 1, v_a_3849_);
return v___x_3854_;
}
else
{
lean_object* v___x_3855_; lean_object* v___x_3856_; 
v___x_3855_ = lean_unsigned_to_nat(0u);
v___x_3856_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3847_, v___x_3855_, v_a_3849_);
if (lean_ptr_tag(v___x_3856_) == 0)
{
lean_object* v_a_3857_; lean_object* v_a_3858_; lean_object* v___x_3859_; 
v_a_3857_ = lean_ctor_get(v___x_3856_, 0);
lean_inc(v_a_3857_);
v_a_3858_ = lean_ctor_get(v___x_3856_, 1);
lean_inc(v_a_3858_);
lean_dec_ref_known(v___x_3856_, 2);
v___x_3859_ = l_Lean_Fmt_fmt(v_a_3857_, v_a_3848_, v_a_3858_);
if (lean_ptr_tag(v___x_3859_) == 0)
{
lean_object* v_a_3860_; lean_object* v_a_3861_; lean_object* v___x_3863_; uint8_t v_isShared_3864_; uint8_t v_isSharedCheck_3972_; 
v_a_3860_ = lean_ctor_get(v___x_3859_, 0);
v_a_3861_ = lean_ctor_get(v___x_3859_, 1);
v_isSharedCheck_3972_ = !lean_is_exclusive(v___x_3859_);
if (v_isSharedCheck_3972_ == 0)
{
v___x_3863_ = v___x_3859_;
v_isShared_3864_ = v_isSharedCheck_3972_;
goto v_resetjp_3862_;
}
else
{
lean_inc(v_a_3861_);
lean_inc(v_a_3860_);
lean_dec(v___x_3859_);
v___x_3863_ = lean_box(0);
v_isShared_3864_ = v_isSharedCheck_3972_;
goto v_resetjp_3862_;
}
v_resetjp_3862_:
{
lean_object* v___y_3866_; lean_object* v___y_3867_; uint8_t v___y_3868_; lean_object* v___x_3873_; lean_object* v___x_3874_; 
v___x_3873_ = lean_unsigned_to_nat(1u);
v___x_3874_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3847_, v___x_3873_, v_a_3861_);
if (lean_ptr_tag(v___x_3874_) == 0)
{
lean_object* v_a_3875_; lean_object* v_a_3876_; lean_object* v___x_3877_; lean_object* v___y_3879_; lean_object* v___y_3898_; lean_object* v_startInclusive_3899_; lean_object* v_endExclusive_3900_; uint32_t v___y_3919_; uint32_t v___y_3924_; uint32_t v___y_3930_; lean_object* v___x_3943_; uint8_t v___x_3944_; 
v_a_3875_ = lean_ctor_get(v___x_3874_, 0);
lean_inc(v_a_3875_);
v_a_3876_ = lean_ctor_get(v___x_3874_, 1);
lean_inc(v_a_3876_);
lean_dec_ref_known(v___x_3874_, 2);
v___x_3877_ = l_Lean_Syntax_getAtomVal(v_a_3875_);
v___x_3943_ = lean_string_utf8_byte_size(v___x_3877_);
v___x_3944_ = lean_nat_dec_lt(v___x_3855_, v___x_3943_);
if (v___x_3944_ == 0)
{
lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; 
v___x_3945_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3946_ = lean_string_append(v___x_3945_, v___x_3877_);
v___x_3947_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3948_ = lean_string_append(v___x_3946_, v___x_3947_);
v___x_3949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3949_, 0, v___x_3948_);
v___y_3879_ = v___x_3949_;
goto v___jp_3878_;
}
else
{
uint8_t v_c_3950_; uint8_t v___x_3959_; uint8_t v___x_3960_; 
v_c_3950_ = lean_string_get_byte_fast(v___x_3877_, v___x_3855_);
v___x_3959_ = 97;
v___x_3960_ = lean_uint8_dec_le(v___x_3959_, v_c_3950_);
if (v___x_3960_ == 0)
{
goto v___jp_3954_;
}
else
{
uint8_t v___x_3961_; uint8_t v___x_3962_; 
v___x_3961_ = 122;
v___x_3962_ = lean_uint8_dec_le(v_c_3950_, v___x_3961_);
if (v___x_3962_ == 0)
{
goto v___jp_3954_;
}
else
{
goto v___jp_3940_;
}
}
v___jp_3951_:
{
uint8_t v___x_3952_; uint8_t v___x_3953_; 
v___x_3952_ = 95;
v___x_3953_ = lean_uint8_dec_eq(v_c_3950_, v___x_3952_);
if (v___x_3953_ == 0)
{
goto v___jp_3935_;
}
else
{
goto v___jp_3940_;
}
}
v___jp_3954_:
{
uint8_t v___x_3955_; uint8_t v___x_3956_; 
v___x_3955_ = 65;
v___x_3956_ = lean_uint8_dec_le(v___x_3955_, v_c_3950_);
if (v___x_3956_ == 0)
{
goto v___jp_3951_;
}
else
{
uint8_t v___x_3957_; uint8_t v___x_3958_; 
v___x_3957_ = 90;
v___x_3958_ = lean_uint8_dec_le(v_c_3950_, v___x_3957_);
if (v___x_3958_ == 0)
{
goto v___jp_3951_;
}
else
{
goto v___jp_3940_;
}
}
}
}
v___jp_3878_:
{
lean_object* v___x_3880_; 
v___x_3880_ = l_Lean_Fmt_fmt(v_a_3875_, v_a_3848_, v_a_3876_);
if (lean_ptr_tag(v___x_3880_) == 0)
{
lean_object* v_a_3881_; lean_object* v_a_3882_; lean_object* v___x_3883_; uint8_t v___x_3884_; 
v_a_3881_ = lean_ctor_get(v___x_3880_, 0);
lean_inc(v_a_3881_);
v_a_3882_ = lean_ctor_get(v___x_3880_, 1);
lean_inc(v_a_3882_);
lean_dec_ref_known(v___x_3880_, 2);
v___x_3883_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3883_, 0, v___x_3877_);
v___x_3884_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v___y_3879_, v___x_3883_);
lean_dec_ref_known(v___x_3883_, 1);
lean_dec(v___y_3879_);
if (v___x_3884_ == 0)
{
uint8_t v___x_3885_; 
v___x_3885_ = 0;
v___y_3866_ = v_a_3882_;
v___y_3867_ = v_a_3881_;
v___y_3868_ = v___x_3885_;
goto v___jp_3865_;
}
else
{
uint8_t v___x_3886_; 
v___x_3886_ = 1;
v___y_3866_ = v_a_3882_;
v___y_3867_ = v_a_3881_;
v___y_3868_ = v___x_3886_;
goto v___jp_3865_;
}
}
else
{
lean_dec(v___y_3879_);
lean_dec_ref(v___x_3877_);
lean_del_object(v___x_3863_);
lean_dec(v_a_3860_);
return v___x_3880_;
}
}
v___jp_3887_:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; uint8_t v___x_3890_; 
v___x_3888_ = lean_string_utf8_byte_size(v___x_3877_);
lean_inc_ref(v___x_3877_);
v___x_3889_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3889_, 0, v___x_3877_);
lean_ctor_set(v___x_3889_, 1, v___x_3855_);
lean_ctor_set(v___x_3889_, 2, v___x_3888_);
v___x_3890_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v___x_3889_);
lean_dec_ref_known(v___x_3889_, 3);
if (v___x_3890_ == 0)
{
lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; lean_object* v___x_3895_; 
v___x_3891_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3892_ = lean_string_append(v___x_3891_, v___x_3877_);
v___x_3893_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3894_ = lean_string_append(v___x_3892_, v___x_3893_);
v___x_3895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3895_, 0, v___x_3894_);
v___y_3879_ = v___x_3895_;
goto v___jp_3878_;
}
else
{
lean_object* v___x_3896_; 
v___x_3896_ = lean_box(0);
v___y_3879_ = v___x_3896_;
goto v___jp_3878_;
}
}
v___jp_3897_:
{
lean_object* v___x_3901_; lean_object* v___x_3902_; uint8_t v_decide_3903_; 
v___x_3901_ = l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(v___y_3898_, v___x_3855_);
lean_dec_ref(v___y_3898_);
v___x_3902_ = lean_nat_sub(v_endExclusive_3900_, v_startInclusive_3899_);
lean_dec(v_startInclusive_3899_);
lean_dec(v_endExclusive_3900_);
v_decide_3903_ = lean_nat_dec_eq(v___x_3901_, v___x_3902_);
lean_dec(v___x_3902_);
lean_dec(v___x_3901_);
if (v_decide_3903_ == 0)
{
goto v___jp_3887_;
}
else
{
lean_object* v___x_3904_; 
lean_inc_ref(v___x_3877_);
v___x_3904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3904_, 0, v___x_3877_);
v___y_3879_ = v___x_3904_;
goto v___jp_3878_;
}
}
v___jp_3905_:
{
lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v_startInclusive_3908_; lean_object* v_endExclusive_3909_; 
v___x_3906_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_3907_ = l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(v___x_3906_);
v_startInclusive_3908_ = lean_ctor_get(v___x_3907_, 1);
lean_inc(v_startInclusive_3908_);
v_endExclusive_3909_ = lean_ctor_get(v___x_3907_, 2);
lean_inc(v_endExclusive_3909_);
v___y_3898_ = v___x_3907_;
v_startInclusive_3899_ = v_startInclusive_3908_;
v_endExclusive_3900_ = v_endExclusive_3909_;
goto v___jp_3897_;
}
v___jp_3910_:
{
lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; uint8_t v___x_3914_; 
v___x_3911_ = lean_string_utf8_byte_size(v___x_3877_);
lean_inc_ref(v___x_3877_);
v___x_3912_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3912_, 0, v___x_3877_);
lean_ctor_set(v___x_3912_, 1, v___x_3855_);
lean_ctor_set(v___x_3912_, 2, v___x_3911_);
v___x_3913_ = l_Substring_Raw_nextn(v___x_3912_, v___x_3873_, v___x_3855_);
lean_dec_ref_known(v___x_3912_, 3);
v___x_3914_ = lean_string_is_valid_pos(v___x_3877_, v___x_3913_);
if (v___x_3914_ == 0)
{
lean_dec(v___x_3913_);
goto v___jp_3905_;
}
else
{
uint8_t v___x_3915_; 
v___x_3915_ = lean_string_is_valid_pos(v___x_3877_, v___x_3911_);
if (v___x_3915_ == 0)
{
lean_dec(v___x_3913_);
goto v___jp_3905_;
}
else
{
uint8_t v___x_3916_; 
v___x_3916_ = lean_nat_dec_le(v___x_3913_, v___x_3911_);
if (v___x_3916_ == 0)
{
lean_dec(v___x_3913_);
goto v___jp_3905_;
}
else
{
lean_object* v___x_3917_; 
lean_inc(v___x_3913_);
lean_inc_ref(v___x_3877_);
v___x_3917_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3917_, 0, v___x_3877_);
lean_ctor_set(v___x_3917_, 1, v___x_3913_);
lean_ctor_set(v___x_3917_, 2, v___x_3911_);
v___y_3898_ = v___x_3917_;
v_startInclusive_3899_ = v___x_3913_;
v_endExclusive_3900_ = v___x_3911_;
goto v___jp_3897_;
}
}
}
}
v___jp_3918_:
{
uint32_t v___x_3920_; uint8_t v___x_3921_; 
v___x_3920_ = 95;
v___x_3921_ = lean_uint32_dec_eq(v___y_3919_, v___x_3920_);
if (v___x_3921_ == 0)
{
uint8_t v___x_3922_; 
v___x_3922_ = l_Lean_isLetterLike(v___y_3919_);
if (v___x_3922_ == 0)
{
goto v___jp_3887_;
}
else
{
goto v___jp_3910_;
}
}
else
{
goto v___jp_3910_;
}
}
v___jp_3923_:
{
uint32_t v___x_3925_; uint8_t v___x_3926_; 
v___x_3925_ = 97;
v___x_3926_ = lean_uint32_dec_le(v___x_3925_, v___y_3924_);
if (v___x_3926_ == 0)
{
v___y_3919_ = v___y_3924_;
goto v___jp_3918_;
}
else
{
uint32_t v___x_3927_; uint8_t v___x_3928_; 
v___x_3927_ = 122;
v___x_3928_ = lean_uint32_dec_le(v___y_3924_, v___x_3927_);
if (v___x_3928_ == 0)
{
v___y_3919_ = v___y_3924_;
goto v___jp_3918_;
}
else
{
goto v___jp_3910_;
}
}
}
v___jp_3929_:
{
uint32_t v___x_3931_; uint8_t v___x_3932_; 
v___x_3931_ = 65;
v___x_3932_ = lean_uint32_dec_le(v___x_3931_, v___y_3930_);
if (v___x_3932_ == 0)
{
v___y_3924_ = v___y_3930_;
goto v___jp_3923_;
}
else
{
uint32_t v___x_3933_; uint8_t v___x_3934_; 
v___x_3933_ = 90;
v___x_3934_ = lean_uint32_dec_le(v___y_3930_, v___x_3933_);
if (v___x_3934_ == 0)
{
v___y_3924_ = v___y_3930_;
goto v___jp_3923_;
}
else
{
goto v___jp_3910_;
}
}
}
v___jp_3935_:
{
lean_object* v___x_3936_; uint8_t v_decide_3937_; 
v___x_3936_ = lean_string_utf8_byte_size(v___x_3877_);
v_decide_3937_ = lean_nat_dec_eq(v___x_3855_, v___x_3936_);
if (v_decide_3937_ == 0)
{
uint32_t v___x_3938_; 
v___x_3938_ = lean_string_utf8_get_fast(v___x_3877_, v___x_3855_);
v___y_3930_ = v___x_3938_;
goto v___jp_3929_;
}
else
{
uint32_t v___x_3939_; 
v___x_3939_ = 65;
v___y_3930_ = v___x_3939_;
goto v___jp_3929_;
}
}
v___jp_3940_:
{
uint8_t v___x_3941_; 
v___x_3941_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v___x_3877_, v___x_3873_);
if (v___x_3941_ == 0)
{
goto v___jp_3935_;
}
else
{
lean_object* v___x_3942_; 
lean_inc_ref(v___x_3877_);
v___x_3942_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3942_, 0, v___x_3877_);
v___y_3879_ = v___x_3942_;
goto v___jp_3878_;
}
}
}
else
{
lean_object* v_a_3963_; lean_object* v_a_3964_; lean_object* v___x_3966_; uint8_t v_isShared_3967_; uint8_t v_isSharedCheck_3971_; 
lean_del_object(v___x_3863_);
lean_dec(v_a_3860_);
v_a_3963_ = lean_ctor_get(v___x_3874_, 0);
v_a_3964_ = lean_ctor_get(v___x_3874_, 1);
v_isSharedCheck_3971_ = !lean_is_exclusive(v___x_3874_);
if (v_isSharedCheck_3971_ == 0)
{
v___x_3966_ = v___x_3874_;
v_isShared_3967_ = v_isSharedCheck_3971_;
goto v_resetjp_3965_;
}
else
{
lean_inc(v_a_3964_);
lean_inc(v_a_3963_);
lean_dec(v___x_3874_);
v___x_3966_ = lean_box(0);
v_isShared_3967_ = v_isSharedCheck_3971_;
goto v_resetjp_3965_;
}
v_resetjp_3965_:
{
lean_object* v___x_3969_; 
if (v_isShared_3967_ == 0)
{
v___x_3969_ = v___x_3966_;
goto v_reusejp_3968_;
}
else
{
lean_object* v_reuseFailAlloc_3970_; 
v_reuseFailAlloc_3970_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3970_, 0, v_a_3963_);
lean_ctor_set(v_reuseFailAlloc_3970_, 1, v_a_3964_);
v___x_3969_ = v_reuseFailAlloc_3970_;
goto v_reusejp_3968_;
}
v_reusejp_3968_:
{
return v___x_3969_;
}
}
}
v___jp_3865_:
{
lean_object* v___x_3869_; lean_object* v___x_3871_; 
v___x_3869_ = l_Lean_Fmt_Layouts_postfixOperator(v_a_3860_, v___y_3867_, v___y_3868_);
if (v_isShared_3864_ == 0)
{
lean_ctor_set(v___x_3863_, 1, v___y_3866_);
lean_ctor_set(v___x_3863_, 0, v___x_3869_);
v___x_3871_ = v___x_3863_;
goto v_reusejp_3870_;
}
else
{
lean_object* v_reuseFailAlloc_3872_; 
v_reuseFailAlloc_3872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3872_, 0, v___x_3869_);
lean_ctor_set(v_reuseFailAlloc_3872_, 1, v___y_3866_);
v___x_3871_ = v_reuseFailAlloc_3872_;
goto v_reusejp_3870_;
}
v_reusejp_3870_:
{
return v___x_3871_;
}
}
}
}
else
{
return v___x_3859_;
}
}
else
{
lean_object* v_a_3973_; lean_object* v_a_3974_; lean_object* v___x_3976_; uint8_t v_isShared_3977_; uint8_t v_isSharedCheck_3981_; 
v_a_3973_ = lean_ctor_get(v___x_3856_, 0);
v_a_3974_ = lean_ctor_get(v___x_3856_, 1);
v_isSharedCheck_3981_ = !lean_is_exclusive(v___x_3856_);
if (v_isSharedCheck_3981_ == 0)
{
v___x_3976_ = v___x_3856_;
v_isShared_3977_ = v_isSharedCheck_3981_;
goto v_resetjp_3975_;
}
else
{
lean_inc(v_a_3974_);
lean_inc(v_a_3973_);
lean_dec(v___x_3856_);
v___x_3976_ = lean_box(0);
v_isShared_3977_ = v_isSharedCheck_3981_;
goto v_resetjp_3975_;
}
v_resetjp_3975_:
{
lean_object* v___x_3979_; 
if (v_isShared_3977_ == 0)
{
v___x_3979_ = v___x_3976_;
goto v_reusejp_3978_;
}
else
{
lean_object* v_reuseFailAlloc_3980_; 
v_reuseFailAlloc_3980_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3980_, 0, v_a_3973_);
lean_ctor_set(v_reuseFailAlloc_3980_, 1, v_a_3974_);
v___x_3979_ = v_reuseFailAlloc_3980_;
goto v_reusejp_3978_;
}
v_reusejp_3978_:
{
return v___x_3979_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixOperator___boxed(lean_object* v_stx_3982_, lean_object* v_a_3983_, lean_object* v_a_3984_){
_start:
{
lean_object* v_res_3985_; 
v_res_3985_ = l_Lean_Fmt_fmtPostfixOperator(v_stx_3982_, v_a_3983_, v_a_3984_);
lean_dec_ref(v_a_3983_);
lean_dec(v_stx_3982_);
return v_res_3985_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(size_t v_sz_3986_, size_t v_i_3987_, lean_object* v_bs_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_){
_start:
{
uint8_t v___x_3991_; 
v___x_3991_ = lean_usize_dec_lt(v_i_3987_, v_sz_3986_);
if (v___x_3991_ == 0)
{
lean_object* v___x_3992_; 
v___x_3992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3992_, 0, v_bs_3988_);
lean_ctor_set(v___x_3992_, 1, v___y_3990_);
return v___x_3992_;
}
else
{
lean_object* v_v_3993_; lean_object* v_elseTk_3994_; lean_object* v_ifTk_3995_; lean_object* v_cond_3996_; lean_object* v_thenTk_3997_; lean_object* v_body_3998_; lean_object* v___x_4000_; uint8_t v_isShared_4001_; uint8_t v_isSharedCheck_4059_; 
v_v_3993_ = lean_array_uget(v_bs_3988_, v_i_3987_);
v_elseTk_3994_ = lean_ctor_get(v_v_3993_, 0);
v_ifTk_3995_ = lean_ctor_get(v_v_3993_, 1);
v_cond_3996_ = lean_ctor_get(v_v_3993_, 2);
v_thenTk_3997_ = lean_ctor_get(v_v_3993_, 3);
v_body_3998_ = lean_ctor_get(v_v_3993_, 4);
v_isSharedCheck_4059_ = !lean_is_exclusive(v_v_3993_);
if (v_isSharedCheck_4059_ == 0)
{
v___x_4000_ = v_v_3993_;
v_isShared_4001_ = v_isSharedCheck_4059_;
goto v_resetjp_3999_;
}
else
{
lean_inc(v_body_3998_);
lean_inc(v_thenTk_3997_);
lean_inc(v_cond_3996_);
lean_inc(v_ifTk_3995_);
lean_inc(v_elseTk_3994_);
lean_dec(v_v_3993_);
v___x_4000_ = lean_box(0);
v_isShared_4001_ = v_isSharedCheck_4059_;
goto v_resetjp_3999_;
}
v_resetjp_3999_:
{
lean_object* v___x_4002_; 
v___x_4002_ = l_Lean_Fmt_fmt(v_elseTk_3994_, v___y_3989_, v___y_3990_);
if (lean_ptr_tag(v___x_4002_) == 0)
{
lean_object* v_a_4003_; lean_object* v_a_4004_; lean_object* v___x_4005_; 
v_a_4003_ = lean_ctor_get(v___x_4002_, 0);
lean_inc(v_a_4003_);
v_a_4004_ = lean_ctor_get(v___x_4002_, 1);
lean_inc(v_a_4004_);
lean_dec_ref_known(v___x_4002_, 2);
v___x_4005_ = l_Lean_Fmt_fmt(v_ifTk_3995_, v___y_3989_, v_a_4004_);
if (lean_ptr_tag(v___x_4005_) == 0)
{
lean_object* v_a_4006_; lean_object* v_a_4007_; lean_object* v___x_4008_; 
v_a_4006_ = lean_ctor_get(v___x_4005_, 0);
lean_inc(v_a_4006_);
v_a_4007_ = lean_ctor_get(v___x_4005_, 1);
lean_inc(v_a_4007_);
lean_dec_ref_known(v___x_4005_, 2);
v___x_4008_ = l_Lean_Fmt_fmt(v_thenTk_3997_, v___y_3989_, v_a_4007_);
if (lean_ptr_tag(v___x_4008_) == 0)
{
lean_object* v_a_4009_; lean_object* v_a_4010_; lean_object* v___x_4011_; 
v_a_4009_ = lean_ctor_get(v___x_4008_, 0);
lean_inc(v_a_4009_);
v_a_4010_ = lean_ctor_get(v___x_4008_, 1);
lean_inc(v_a_4010_);
lean_dec_ref_known(v___x_4008_, 2);
v___x_4011_ = l_Lean_Fmt_fmt(v_body_3998_, v___y_3989_, v_a_4010_);
if (lean_ptr_tag(v___x_4011_) == 0)
{
lean_object* v_a_4012_; lean_object* v_a_4013_; lean_object* v___x_4014_; lean_object* v_bs_x27_4015_; lean_object* v___x_4017_; 
v_a_4012_ = lean_ctor_get(v___x_4011_, 0);
lean_inc(v_a_4012_);
v_a_4013_ = lean_ctor_get(v___x_4011_, 1);
lean_inc(v_a_4013_);
lean_dec_ref_known(v___x_4011_, 2);
v___x_4014_ = lean_unsigned_to_nat(0u);
v_bs_x27_4015_ = lean_array_uset(v_bs_3988_, v_i_3987_, v___x_4014_);
if (v_isShared_4001_ == 0)
{
lean_ctor_set(v___x_4000_, 4, v_a_4012_);
lean_ctor_set(v___x_4000_, 3, v_a_4009_);
lean_ctor_set(v___x_4000_, 1, v_a_4006_);
lean_ctor_set(v___x_4000_, 0, v_a_4003_);
v___x_4017_ = v___x_4000_;
goto v_reusejp_4016_;
}
else
{
lean_object* v_reuseFailAlloc_4022_; 
v_reuseFailAlloc_4022_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4022_, 0, v_a_4003_);
lean_ctor_set(v_reuseFailAlloc_4022_, 1, v_a_4006_);
lean_ctor_set(v_reuseFailAlloc_4022_, 2, v_cond_3996_);
lean_ctor_set(v_reuseFailAlloc_4022_, 3, v_a_4009_);
lean_ctor_set(v_reuseFailAlloc_4022_, 4, v_a_4012_);
v___x_4017_ = v_reuseFailAlloc_4022_;
goto v_reusejp_4016_;
}
v_reusejp_4016_:
{
size_t v___x_4018_; size_t v___x_4019_; lean_object* v___x_4020_; 
v___x_4018_ = ((size_t)1ULL);
v___x_4019_ = lean_usize_add(v_i_3987_, v___x_4018_);
v___x_4020_ = lean_array_uset(v_bs_x27_4015_, v_i_3987_, v___x_4017_);
v_i_3987_ = v___x_4019_;
v_bs_3988_ = v___x_4020_;
v___y_3990_ = v_a_4013_;
goto _start;
}
}
else
{
lean_object* v_a_4023_; lean_object* v_a_4024_; lean_object* v___x_4026_; uint8_t v_isShared_4027_; uint8_t v_isSharedCheck_4031_; 
lean_dec(v_a_4009_);
lean_dec(v_a_4006_);
lean_dec(v_a_4003_);
lean_del_object(v___x_4000_);
lean_dec_ref(v_cond_3996_);
lean_dec_ref(v_bs_3988_);
v_a_4023_ = lean_ctor_get(v___x_4011_, 0);
v_a_4024_ = lean_ctor_get(v___x_4011_, 1);
v_isSharedCheck_4031_ = !lean_is_exclusive(v___x_4011_);
if (v_isSharedCheck_4031_ == 0)
{
v___x_4026_ = v___x_4011_;
v_isShared_4027_ = v_isSharedCheck_4031_;
goto v_resetjp_4025_;
}
else
{
lean_inc(v_a_4024_);
lean_inc(v_a_4023_);
lean_dec(v___x_4011_);
v___x_4026_ = lean_box(0);
v_isShared_4027_ = v_isSharedCheck_4031_;
goto v_resetjp_4025_;
}
v_resetjp_4025_:
{
lean_object* v___x_4029_; 
if (v_isShared_4027_ == 0)
{
v___x_4029_ = v___x_4026_;
goto v_reusejp_4028_;
}
else
{
lean_object* v_reuseFailAlloc_4030_; 
v_reuseFailAlloc_4030_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4030_, 0, v_a_4023_);
lean_ctor_set(v_reuseFailAlloc_4030_, 1, v_a_4024_);
v___x_4029_ = v_reuseFailAlloc_4030_;
goto v_reusejp_4028_;
}
v_reusejp_4028_:
{
return v___x_4029_;
}
}
}
}
else
{
lean_object* v_a_4032_; lean_object* v_a_4033_; lean_object* v___x_4035_; uint8_t v_isShared_4036_; uint8_t v_isSharedCheck_4040_; 
lean_dec(v_a_4006_);
lean_dec(v_a_4003_);
lean_del_object(v___x_4000_);
lean_dec(v_body_3998_);
lean_dec_ref(v_cond_3996_);
lean_dec_ref(v_bs_3988_);
v_a_4032_ = lean_ctor_get(v___x_4008_, 0);
v_a_4033_ = lean_ctor_get(v___x_4008_, 1);
v_isSharedCheck_4040_ = !lean_is_exclusive(v___x_4008_);
if (v_isSharedCheck_4040_ == 0)
{
v___x_4035_ = v___x_4008_;
v_isShared_4036_ = v_isSharedCheck_4040_;
goto v_resetjp_4034_;
}
else
{
lean_inc(v_a_4033_);
lean_inc(v_a_4032_);
lean_dec(v___x_4008_);
v___x_4035_ = lean_box(0);
v_isShared_4036_ = v_isSharedCheck_4040_;
goto v_resetjp_4034_;
}
v_resetjp_4034_:
{
lean_object* v___x_4038_; 
if (v_isShared_4036_ == 0)
{
v___x_4038_ = v___x_4035_;
goto v_reusejp_4037_;
}
else
{
lean_object* v_reuseFailAlloc_4039_; 
v_reuseFailAlloc_4039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4039_, 0, v_a_4032_);
lean_ctor_set(v_reuseFailAlloc_4039_, 1, v_a_4033_);
v___x_4038_ = v_reuseFailAlloc_4039_;
goto v_reusejp_4037_;
}
v_reusejp_4037_:
{
return v___x_4038_;
}
}
}
}
else
{
lean_object* v_a_4041_; lean_object* v_a_4042_; lean_object* v___x_4044_; uint8_t v_isShared_4045_; uint8_t v_isSharedCheck_4049_; 
lean_dec(v_a_4003_);
lean_del_object(v___x_4000_);
lean_dec(v_body_3998_);
lean_dec(v_thenTk_3997_);
lean_dec_ref(v_cond_3996_);
lean_dec_ref(v_bs_3988_);
v_a_4041_ = lean_ctor_get(v___x_4005_, 0);
v_a_4042_ = lean_ctor_get(v___x_4005_, 1);
v_isSharedCheck_4049_ = !lean_is_exclusive(v___x_4005_);
if (v_isSharedCheck_4049_ == 0)
{
v___x_4044_ = v___x_4005_;
v_isShared_4045_ = v_isSharedCheck_4049_;
goto v_resetjp_4043_;
}
else
{
lean_inc(v_a_4042_);
lean_inc(v_a_4041_);
lean_dec(v___x_4005_);
v___x_4044_ = lean_box(0);
v_isShared_4045_ = v_isSharedCheck_4049_;
goto v_resetjp_4043_;
}
v_resetjp_4043_:
{
lean_object* v___x_4047_; 
if (v_isShared_4045_ == 0)
{
v___x_4047_ = v___x_4044_;
goto v_reusejp_4046_;
}
else
{
lean_object* v_reuseFailAlloc_4048_; 
v_reuseFailAlloc_4048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4048_, 0, v_a_4041_);
lean_ctor_set(v_reuseFailAlloc_4048_, 1, v_a_4042_);
v___x_4047_ = v_reuseFailAlloc_4048_;
goto v_reusejp_4046_;
}
v_reusejp_4046_:
{
return v___x_4047_;
}
}
}
}
else
{
lean_object* v_a_4050_; lean_object* v_a_4051_; lean_object* v___x_4053_; uint8_t v_isShared_4054_; uint8_t v_isSharedCheck_4058_; 
lean_del_object(v___x_4000_);
lean_dec(v_body_3998_);
lean_dec(v_thenTk_3997_);
lean_dec_ref(v_cond_3996_);
lean_dec(v_ifTk_3995_);
lean_dec_ref(v_bs_3988_);
v_a_4050_ = lean_ctor_get(v___x_4002_, 0);
v_a_4051_ = lean_ctor_get(v___x_4002_, 1);
v_isSharedCheck_4058_ = !lean_is_exclusive(v___x_4002_);
if (v_isSharedCheck_4058_ == 0)
{
v___x_4053_ = v___x_4002_;
v_isShared_4054_ = v_isSharedCheck_4058_;
goto v_resetjp_4052_;
}
else
{
lean_inc(v_a_4051_);
lean_inc(v_a_4050_);
lean_dec(v___x_4002_);
v___x_4053_ = lean_box(0);
v_isShared_4054_ = v_isSharedCheck_4058_;
goto v_resetjp_4052_;
}
v_resetjp_4052_:
{
lean_object* v___x_4056_; 
if (v_isShared_4054_ == 0)
{
v___x_4056_ = v___x_4053_;
goto v_reusejp_4055_;
}
else
{
lean_object* v_reuseFailAlloc_4057_; 
v_reuseFailAlloc_4057_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4057_, 0, v_a_4050_);
lean_ctor_set(v_reuseFailAlloc_4057_, 1, v_a_4051_);
v___x_4056_ = v_reuseFailAlloc_4057_;
goto v_reusejp_4055_;
}
v_reusejp_4055_:
{
return v___x_4056_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1___boxed(lean_object* v_sz_4060_, lean_object* v_i_4061_, lean_object* v_bs_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_){
_start:
{
size_t v_sz_boxed_4065_; size_t v_i_boxed_4066_; lean_object* v_res_4067_; 
v_sz_boxed_4065_ = lean_unbox_usize(v_sz_4060_);
lean_dec(v_sz_4060_);
v_i_boxed_4066_ = lean_unbox_usize(v_i_4061_);
lean_dec(v_i_4061_);
v_res_4067_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(v_sz_boxed_4065_, v_i_boxed_4066_, v_bs_4062_, v___y_4063_, v___y_4064_);
lean_dec_ref(v___y_4063_);
return v_res_4067_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(lean_object* v_a_4068_, lean_object* v_x_4069_, lean_object* v___y_4070_, lean_object* v___y_4071_){
_start:
{
lean_object* v___x_4072_; lean_object* v___x_4073_; 
v___x_4072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4072_, 0, v_a_4068_);
v___x_4073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4073_, 0, v___x_4072_);
lean_ctor_set(v___x_4073_, 1, v___y_4071_);
return v___x_4073_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0___boxed(lean_object* v_a_4074_, lean_object* v_x_4075_, lean_object* v___y_4076_, lean_object* v___y_4077_){
_start:
{
lean_object* v_res_4078_; 
v_res_4078_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4074_, v_x_4075_, v___y_4076_, v___y_4077_);
lean_dec_ref(v___y_4076_);
lean_dec_ref(v_x_4075_);
return v_res_4078_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(lean_object* v___x_4079_, lean_object* v_val_4080_, lean_object* v_elseIfs_4081_, lean_object* v_ifTk_4082_, lean_object* v_cond_4083_, lean_object* v_thenTk_4084_, lean_object* v_thenBody_4085_, lean_object* v_a_4086_, lean_object* v_____r_4087_, lean_object* v_elseBody_4088_, lean_object* v___y_4089_, lean_object* v___y_4090_){
_start:
{
lean_object* v___x_4091_; lean_object* v___x_4092_; 
lean_inc(v_elseBody_4088_);
v___x_4091_ = l_Lean_Syntax_getKind(v_elseBody_4088_);
v___x_4092_ = l_Lean_Fmt_getConditionalFormatter_x3f(v___x_4079_, v___x_4091_);
lean_dec(v___x_4091_);
if (lean_obj_tag(v___x_4092_) == 1)
{
lean_object* v_val_4093_; lean_object* v___x_4095_; uint8_t v_isShared_4096_; uint8_t v_isSharedCheck_4153_; 
v_val_4093_ = lean_ctor_get(v___x_4092_, 0);
v_isSharedCheck_4153_ = !lean_is_exclusive(v___x_4092_);
if (v_isSharedCheck_4153_ == 0)
{
v___x_4095_ = v___x_4092_;
v_isShared_4096_ = v_isSharedCheck_4153_;
goto v_resetjp_4094_;
}
else
{
lean_inc(v_val_4093_);
lean_dec(v___x_4092_);
v___x_4095_ = lean_box(0);
v_isShared_4096_ = v_isSharedCheck_4153_;
goto v_resetjp_4094_;
}
v_resetjp_4094_:
{
lean_object* v___x_4097_; 
lean_inc_ref(v___y_4089_);
v___x_4097_ = lean_apply_3(v_val_4093_, v_elseBody_4088_, v___y_4089_, v___y_4090_);
if (lean_ptr_tag(v___x_4097_) == 0)
{
lean_object* v_a_4098_; 
v_a_4098_ = lean_ctor_get(v___x_4097_, 0);
lean_inc(v_a_4098_);
if (lean_obj_tag(v_a_4098_) == 1)
{
lean_object* v_val_4099_; lean_object* v___x_4101_; uint8_t v_isShared_4102_; uint8_t v_isSharedCheck_4131_; 
lean_del_object(v___x_4095_);
lean_dec_ref(v_a_4086_);
v_val_4099_ = lean_ctor_get(v_a_4098_, 0);
v_isSharedCheck_4131_ = !lean_is_exclusive(v_a_4098_);
if (v_isSharedCheck_4131_ == 0)
{
v___x_4101_ = v_a_4098_;
v_isShared_4102_ = v_isSharedCheck_4131_;
goto v_resetjp_4100_;
}
else
{
lean_inc(v_val_4099_);
lean_dec(v_a_4098_);
v___x_4101_ = lean_box(0);
v_isShared_4102_ = v_isSharedCheck_4131_;
goto v_resetjp_4100_;
}
v_resetjp_4100_:
{
lean_object* v_a_4103_; lean_object* v___x_4105_; uint8_t v_isShared_4106_; uint8_t v_isSharedCheck_4129_; 
v_a_4103_ = lean_ctor_get(v___x_4097_, 1);
v_isSharedCheck_4129_ = !lean_is_exclusive(v___x_4097_);
if (v_isSharedCheck_4129_ == 0)
{
lean_object* v_unused_4130_; 
v_unused_4130_ = lean_ctor_get(v___x_4097_, 0);
lean_dec(v_unused_4130_);
v___x_4105_ = v___x_4097_;
v_isShared_4106_ = v_isSharedCheck_4129_;
goto v_resetjp_4104_;
}
else
{
lean_inc(v_a_4103_);
lean_dec(v___x_4097_);
v___x_4105_ = lean_box(0);
v_isShared_4106_ = v_isSharedCheck_4129_;
goto v_resetjp_4104_;
}
v_resetjp_4104_:
{
lean_object* v_ifTk_4107_; lean_object* v_cond_4108_; lean_object* v_thenTk_4109_; lean_object* v_thenBody_4110_; lean_object* v_elseTk_x3f_4111_; lean_object* v_elseBody_x3f_4112_; lean_object* v___x_4114_; uint8_t v_isShared_4115_; uint8_t v_isSharedCheck_4127_; 
v_ifTk_4107_ = lean_ctor_get(v_val_4099_, 0);
v_cond_4108_ = lean_ctor_get(v_val_4099_, 1);
v_thenTk_4109_ = lean_ctor_get(v_val_4099_, 2);
v_thenBody_4110_ = lean_ctor_get(v_val_4099_, 3);
v_elseTk_x3f_4111_ = lean_ctor_get(v_val_4099_, 5);
v_elseBody_x3f_4112_ = lean_ctor_get(v_val_4099_, 6);
v_isSharedCheck_4127_ = !lean_is_exclusive(v_val_4099_);
if (v_isSharedCheck_4127_ == 0)
{
lean_object* v_unused_4128_; 
v_unused_4128_ = lean_ctor_get(v_val_4099_, 4);
lean_dec(v_unused_4128_);
v___x_4114_ = v_val_4099_;
v_isShared_4115_ = v_isSharedCheck_4127_;
goto v_resetjp_4113_;
}
else
{
lean_inc(v_elseBody_x3f_4112_);
lean_inc(v_elseTk_x3f_4111_);
lean_inc(v_thenBody_4110_);
lean_inc(v_thenTk_4109_);
lean_inc(v_cond_4108_);
lean_inc(v_ifTk_4107_);
lean_dec(v_val_4099_);
v___x_4114_ = lean_box(0);
v_isShared_4115_ = v_isSharedCheck_4127_;
goto v_resetjp_4113_;
}
v_resetjp_4113_:
{
lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4119_; 
v___x_4116_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4116_, 0, v_val_4080_);
lean_ctor_set(v___x_4116_, 1, v_ifTk_4107_);
lean_ctor_set(v___x_4116_, 2, v_cond_4108_);
lean_ctor_set(v___x_4116_, 3, v_thenTk_4109_);
lean_ctor_set(v___x_4116_, 4, v_thenBody_4110_);
v___x_4117_ = lean_array_push(v_elseIfs_4081_, v___x_4116_);
if (v_isShared_4115_ == 0)
{
lean_ctor_set(v___x_4114_, 4, v___x_4117_);
lean_ctor_set(v___x_4114_, 3, v_thenBody_4085_);
lean_ctor_set(v___x_4114_, 2, v_thenTk_4084_);
lean_ctor_set(v___x_4114_, 1, v_cond_4083_);
lean_ctor_set(v___x_4114_, 0, v_ifTk_4082_);
v___x_4119_ = v___x_4114_;
goto v_reusejp_4118_;
}
else
{
lean_object* v_reuseFailAlloc_4126_; 
v_reuseFailAlloc_4126_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4126_, 0, v_ifTk_4082_);
lean_ctor_set(v_reuseFailAlloc_4126_, 1, v_cond_4083_);
lean_ctor_set(v_reuseFailAlloc_4126_, 2, v_thenTk_4084_);
lean_ctor_set(v_reuseFailAlloc_4126_, 3, v_thenBody_4085_);
lean_ctor_set(v_reuseFailAlloc_4126_, 4, v___x_4117_);
lean_ctor_set(v_reuseFailAlloc_4126_, 5, v_elseTk_x3f_4111_);
lean_ctor_set(v_reuseFailAlloc_4126_, 6, v_elseBody_x3f_4112_);
v___x_4119_ = v_reuseFailAlloc_4126_;
goto v_reusejp_4118_;
}
v_reusejp_4118_:
{
lean_object* v___x_4121_; 
if (v_isShared_4102_ == 0)
{
lean_ctor_set(v___x_4101_, 0, v___x_4119_);
v___x_4121_ = v___x_4101_;
goto v_reusejp_4120_;
}
else
{
lean_object* v_reuseFailAlloc_4125_; 
v_reuseFailAlloc_4125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4125_, 0, v___x_4119_);
v___x_4121_ = v_reuseFailAlloc_4125_;
goto v_reusejp_4120_;
}
v_reusejp_4120_:
{
lean_object* v___x_4123_; 
if (v_isShared_4106_ == 0)
{
lean_ctor_set(v___x_4105_, 0, v___x_4121_);
v___x_4123_ = v___x_4105_;
goto v_reusejp_4122_;
}
else
{
lean_object* v_reuseFailAlloc_4124_; 
v_reuseFailAlloc_4124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4124_, 0, v___x_4121_);
lean_ctor_set(v_reuseFailAlloc_4124_, 1, v_a_4103_);
v___x_4123_ = v_reuseFailAlloc_4124_;
goto v_reusejp_4122_;
}
v_reusejp_4122_:
{
return v___x_4123_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4132_; lean_object* v___x_4134_; uint8_t v_isShared_4135_; uint8_t v_isSharedCheck_4142_; 
lean_dec(v_a_4098_);
lean_dec(v_thenBody_4085_);
lean_dec(v_thenTk_4084_);
lean_dec_ref(v_cond_4083_);
lean_dec(v_ifTk_4082_);
lean_dec_ref(v_elseIfs_4081_);
lean_dec(v_val_4080_);
v_a_4132_ = lean_ctor_get(v___x_4097_, 1);
v_isSharedCheck_4142_ = !lean_is_exclusive(v___x_4097_);
if (v_isSharedCheck_4142_ == 0)
{
lean_object* v_unused_4143_; 
v_unused_4143_ = lean_ctor_get(v___x_4097_, 0);
lean_dec(v_unused_4143_);
v___x_4134_ = v___x_4097_;
v_isShared_4135_ = v_isSharedCheck_4142_;
goto v_resetjp_4133_;
}
else
{
lean_inc(v_a_4132_);
lean_dec(v___x_4097_);
v___x_4134_ = lean_box(0);
v_isShared_4135_ = v_isSharedCheck_4142_;
goto v_resetjp_4133_;
}
v_resetjp_4133_:
{
lean_object* v___x_4137_; 
if (v_isShared_4096_ == 0)
{
lean_ctor_set_tag(v___x_4095_, 0);
lean_ctor_set(v___x_4095_, 0, v_a_4086_);
v___x_4137_ = v___x_4095_;
goto v_reusejp_4136_;
}
else
{
lean_object* v_reuseFailAlloc_4141_; 
v_reuseFailAlloc_4141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4141_, 0, v_a_4086_);
v___x_4137_ = v_reuseFailAlloc_4141_;
goto v_reusejp_4136_;
}
v_reusejp_4136_:
{
lean_object* v___x_4139_; 
if (v_isShared_4135_ == 0)
{
lean_ctor_set(v___x_4134_, 0, v___x_4137_);
v___x_4139_ = v___x_4134_;
goto v_reusejp_4138_;
}
else
{
lean_object* v_reuseFailAlloc_4140_; 
v_reuseFailAlloc_4140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4140_, 0, v___x_4137_);
lean_ctor_set(v_reuseFailAlloc_4140_, 1, v_a_4132_);
v___x_4139_ = v_reuseFailAlloc_4140_;
goto v_reusejp_4138_;
}
v_reusejp_4138_:
{
return v___x_4139_;
}
}
}
}
}
else
{
lean_object* v_a_4144_; lean_object* v_a_4145_; lean_object* v___x_4147_; uint8_t v_isShared_4148_; uint8_t v_isSharedCheck_4152_; 
lean_del_object(v___x_4095_);
lean_dec_ref(v_a_4086_);
lean_dec(v_thenBody_4085_);
lean_dec(v_thenTk_4084_);
lean_dec_ref(v_cond_4083_);
lean_dec(v_ifTk_4082_);
lean_dec_ref(v_elseIfs_4081_);
lean_dec(v_val_4080_);
v_a_4144_ = lean_ctor_get(v___x_4097_, 0);
v_a_4145_ = lean_ctor_get(v___x_4097_, 1);
v_isSharedCheck_4152_ = !lean_is_exclusive(v___x_4097_);
if (v_isSharedCheck_4152_ == 0)
{
v___x_4147_ = v___x_4097_;
v_isShared_4148_ = v_isSharedCheck_4152_;
goto v_resetjp_4146_;
}
else
{
lean_inc(v_a_4145_);
lean_inc(v_a_4144_);
lean_dec(v___x_4097_);
v___x_4147_ = lean_box(0);
v_isShared_4148_ = v_isSharedCheck_4152_;
goto v_resetjp_4146_;
}
v_resetjp_4146_:
{
lean_object* v___x_4150_; 
if (v_isShared_4148_ == 0)
{
v___x_4150_ = v___x_4147_;
goto v_reusejp_4149_;
}
else
{
lean_object* v_reuseFailAlloc_4151_; 
v_reuseFailAlloc_4151_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4151_, 0, v_a_4144_);
lean_ctor_set(v_reuseFailAlloc_4151_, 1, v_a_4145_);
v___x_4150_ = v_reuseFailAlloc_4151_;
goto v_reusejp_4149_;
}
v_reusejp_4149_:
{
return v___x_4150_;
}
}
}
}
}
else
{
lean_object* v___x_4154_; lean_object* v___x_4155_; 
lean_dec(v___x_4092_);
lean_dec(v_elseBody_4088_);
lean_dec(v_thenBody_4085_);
lean_dec(v_thenTk_4084_);
lean_dec_ref(v_cond_4083_);
lean_dec(v_ifTk_4082_);
lean_dec_ref(v_elseIfs_4081_);
lean_dec(v_val_4080_);
v___x_4154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4154_, 0, v_a_4086_);
v___x_4155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4155_, 0, v___x_4154_);
lean_ctor_set(v___x_4155_, 1, v___y_4090_);
return v___x_4155_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1___boxed(lean_object* v___x_4156_, lean_object* v_val_4157_, lean_object* v_elseIfs_4158_, lean_object* v_ifTk_4159_, lean_object* v_cond_4160_, lean_object* v_thenTk_4161_, lean_object* v_thenBody_4162_, lean_object* v_a_4163_, lean_object* v_____r_4164_, lean_object* v_elseBody_4165_, lean_object* v___y_4166_, lean_object* v___y_4167_){
_start:
{
lean_object* v_res_4168_; 
v_res_4168_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4156_, v_val_4157_, v_elseIfs_4158_, v_ifTk_4159_, v_cond_4160_, v_thenTk_4161_, v_thenBody_4162_, v_a_4163_, v_____r_4164_, v_elseBody_4165_, v___y_4166_, v___y_4167_);
lean_dec_ref(v___y_4166_);
lean_dec_ref(v___x_4156_);
return v_res_4168_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(lean_object* v___x_4183_, lean_object* v_a_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_){
_start:
{
lean_object* v___y_4188_; lean_object* v_elseTk_x3f_4212_; 
v_elseTk_x3f_4212_ = lean_ctor_get(v_a_4184_, 5);
if (lean_obj_tag(v_elseTk_x3f_4212_) == 1)
{
lean_object* v_elseBody_x3f_4213_; 
v_elseBody_x3f_4213_ = lean_ctor_get(v_a_4184_, 6);
if (lean_obj_tag(v_elseBody_x3f_4213_) == 1)
{
lean_object* v_ifTk_4214_; lean_object* v_cond_4215_; lean_object* v_thenTk_4216_; lean_object* v_thenBody_4217_; lean_object* v_elseIfs_4218_; lean_object* v_val_4219_; lean_object* v_val_4220_; lean_object* v___x_4221_; uint8_t v___x_4222_; 
v_ifTk_4214_ = lean_ctor_get(v_a_4184_, 0);
lean_inc(v_ifTk_4214_);
v_cond_4215_ = lean_ctor_get(v_a_4184_, 1);
lean_inc_ref(v_cond_4215_);
v_thenTk_4216_ = lean_ctor_get(v_a_4184_, 2);
lean_inc(v_thenTk_4216_);
v_thenBody_4217_ = lean_ctor_get(v_a_4184_, 3);
lean_inc(v_thenBody_4217_);
v_elseIfs_4218_ = lean_ctor_get(v_a_4184_, 4);
lean_inc_ref(v_elseIfs_4218_);
v_val_4219_ = lean_ctor_get(v_elseTk_x3f_4212_, 0);
lean_inc(v_val_4219_);
v_val_4220_ = lean_ctor_get(v_elseBody_x3f_4213_, 0);
v___x_4221_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3));
lean_inc(v_val_4220_);
v___x_4222_ = l_Lean_Syntax_isOfKind(v_val_4220_, v___x_4221_);
if (v___x_4222_ == 0)
{
lean_object* v___x_4223_; lean_object* v___x_4224_; 
lean_inc(v_val_4220_);
v___x_4223_ = lean_box(0);
v___x_4224_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4183_, v_val_4219_, v_elseIfs_4218_, v_ifTk_4214_, v_cond_4215_, v_thenTk_4216_, v_thenBody_4217_, v_a_4184_, v___x_4223_, v_val_4220_, v___y_4185_, v___y_4186_);
v___y_4188_ = v___x_4224_;
goto v___jp_4187_;
}
else
{
lean_object* v___x_4225_; lean_object* v___x_4226_; lean_object* v___x_4227_; uint8_t v___x_4228_; 
v___x_4225_ = lean_unsigned_to_nat(0u);
v___x_4226_ = l_Lean_Syntax_getArg(v_val_4220_, v___x_4225_);
v___x_4227_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5));
lean_inc(v___x_4226_);
v___x_4228_ = l_Lean_Syntax_isOfKind(v___x_4226_, v___x_4227_);
if (v___x_4228_ == 0)
{
lean_object* v___x_4229_; lean_object* v___x_4230_; 
lean_inc(v_val_4220_);
lean_dec(v___x_4226_);
v___x_4229_ = lean_box(0);
v___x_4230_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4183_, v_val_4219_, v_elseIfs_4218_, v_ifTk_4214_, v_cond_4215_, v_thenTk_4216_, v_thenBody_4217_, v_a_4184_, v___x_4229_, v_val_4220_, v___y_4185_, v___y_4186_);
v___y_4188_ = v___x_4230_;
goto v___jp_4187_;
}
else
{
lean_object* v___x_4231_; lean_object* v___x_4232_; uint8_t v___x_4233_; 
v___x_4231_ = l_Lean_Syntax_getArg(v___x_4226_, v___x_4225_);
lean_dec(v___x_4226_);
v___x_4232_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_4231_);
v___x_4233_ = l_Lean_Syntax_matchesNull(v___x_4231_, v___x_4232_);
if (v___x_4233_ == 0)
{
lean_object* v___x_4234_; lean_object* v___x_4235_; 
lean_inc(v_val_4220_);
lean_dec(v___x_4231_);
v___x_4234_ = lean_box(0);
v___x_4235_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4183_, v_val_4219_, v_elseIfs_4218_, v_ifTk_4214_, v_cond_4215_, v_thenTk_4216_, v_thenBody_4217_, v_a_4184_, v___x_4234_, v_val_4220_, v___y_4185_, v___y_4186_);
v___y_4188_ = v___x_4235_;
goto v___jp_4187_;
}
else
{
lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; 
v___x_4236_ = l_Lean_Syntax_getArg(v___x_4231_, v___x_4225_);
lean_dec(v___x_4231_);
v___x_4237_ = lean_box(0);
v___x_4238_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4183_, v_val_4219_, v_elseIfs_4218_, v_ifTk_4214_, v_cond_4215_, v_thenTk_4216_, v_thenBody_4217_, v_a_4184_, v___x_4237_, v___x_4236_, v___y_4185_, v___y_4186_);
v___y_4188_ = v___x_4238_;
goto v___jp_4187_;
}
}
}
}
else
{
lean_object* v___x_4239_; lean_object* v___x_4240_; 
lean_inc(v_elseBody_x3f_4213_);
lean_inc_ref(v_elseTk_x3f_4212_);
v___x_4239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4239_, 0, v_elseTk_x3f_4212_);
lean_ctor_set(v___x_4239_, 1, v_elseBody_x3f_4213_);
v___x_4240_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4184_, v___x_4239_, v___y_4185_, v___y_4186_);
lean_dec_ref_known(v___x_4239_, 2);
v___y_4188_ = v___x_4240_;
goto v___jp_4187_;
}
}
else
{
lean_object* v_elseBody_x3f_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; 
v_elseBody_x3f_4241_ = lean_ctor_get(v_a_4184_, 6);
lean_inc(v_elseBody_x3f_4241_);
lean_inc(v_elseTk_x3f_4212_);
v___x_4242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4242_, 0, v_elseTk_x3f_4212_);
lean_ctor_set(v___x_4242_, 1, v_elseBody_x3f_4241_);
v___x_4243_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4184_, v___x_4242_, v___y_4185_, v___y_4186_);
lean_dec_ref_known(v___x_4242_, 2);
v___y_4188_ = v___x_4243_;
goto v___jp_4187_;
}
v___jp_4187_:
{
if (lean_ptr_tag(v___y_4188_) == 0)
{
lean_object* v_a_4189_; 
v_a_4189_ = lean_ctor_get(v___y_4188_, 0);
lean_inc(v_a_4189_);
if (lean_obj_tag(v_a_4189_) == 0)
{
lean_object* v_a_4190_; lean_object* v___x_4192_; uint8_t v_isShared_4193_; uint8_t v_isSharedCheck_4198_; 
v_a_4190_ = lean_ctor_get(v___y_4188_, 1);
v_isSharedCheck_4198_ = !lean_is_exclusive(v___y_4188_);
if (v_isSharedCheck_4198_ == 0)
{
lean_object* v_unused_4199_; 
v_unused_4199_ = lean_ctor_get(v___y_4188_, 0);
lean_dec(v_unused_4199_);
v___x_4192_ = v___y_4188_;
v_isShared_4193_ = v_isSharedCheck_4198_;
goto v_resetjp_4191_;
}
else
{
lean_inc(v_a_4190_);
lean_dec(v___y_4188_);
v___x_4192_ = lean_box(0);
v_isShared_4193_ = v_isSharedCheck_4198_;
goto v_resetjp_4191_;
}
v_resetjp_4191_:
{
lean_object* v_a_4194_; lean_object* v___x_4196_; 
v_a_4194_ = lean_ctor_get(v_a_4189_, 0);
lean_inc(v_a_4194_);
lean_dec_ref_known(v_a_4189_, 1);
if (v_isShared_4193_ == 0)
{
lean_ctor_set(v___x_4192_, 0, v_a_4194_);
v___x_4196_ = v___x_4192_;
goto v_reusejp_4195_;
}
else
{
lean_object* v_reuseFailAlloc_4197_; 
v_reuseFailAlloc_4197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4197_, 0, v_a_4194_);
lean_ctor_set(v_reuseFailAlloc_4197_, 1, v_a_4190_);
v___x_4196_ = v_reuseFailAlloc_4197_;
goto v_reusejp_4195_;
}
v_reusejp_4195_:
{
return v___x_4196_;
}
}
}
else
{
lean_object* v_a_4200_; lean_object* v_a_4201_; 
v_a_4200_ = lean_ctor_get(v___y_4188_, 1);
lean_inc(v_a_4200_);
lean_dec_ref_known(v___y_4188_, 2);
v_a_4201_ = lean_ctor_get(v_a_4189_, 0);
lean_inc(v_a_4201_);
lean_dec_ref_known(v_a_4189_, 1);
v_a_4184_ = v_a_4201_;
v___y_4186_ = v_a_4200_;
goto _start;
}
}
else
{
lean_object* v_a_4203_; lean_object* v_a_4204_; lean_object* v___x_4206_; uint8_t v_isShared_4207_; uint8_t v_isSharedCheck_4211_; 
v_a_4203_ = lean_ctor_get(v___y_4188_, 0);
v_a_4204_ = lean_ctor_get(v___y_4188_, 1);
v_isSharedCheck_4211_ = !lean_is_exclusive(v___y_4188_);
if (v_isSharedCheck_4211_ == 0)
{
v___x_4206_ = v___y_4188_;
v_isShared_4207_ = v_isSharedCheck_4211_;
goto v_resetjp_4205_;
}
else
{
lean_inc(v_a_4204_);
lean_inc(v_a_4203_);
lean_dec(v___y_4188_);
v___x_4206_ = lean_box(0);
v_isShared_4207_ = v_isSharedCheck_4211_;
goto v_resetjp_4205_;
}
v_resetjp_4205_:
{
lean_object* v___x_4209_; 
if (v_isShared_4207_ == 0)
{
v___x_4209_ = v___x_4206_;
goto v_reusejp_4208_;
}
else
{
lean_object* v_reuseFailAlloc_4210_; 
v_reuseFailAlloc_4210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4210_, 0, v_a_4203_);
lean_ctor_set(v_reuseFailAlloc_4210_, 1, v_a_4204_);
v___x_4209_ = v_reuseFailAlloc_4210_;
goto v_reusejp_4208_;
}
v_reusejp_4208_:
{
return v___x_4209_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___boxed(lean_object* v___x_4244_, lean_object* v_a_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_){
_start:
{
lean_object* v_res_4248_; 
v_res_4248_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v___x_4244_, v_a_4245_, v___y_4246_, v___y_4247_);
lean_dec_ref(v___y_4246_);
lean_dec_ref(v___x_4244_);
return v_res_4248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConditional(lean_object* v_initialFmt_4249_, lean_object* v_stx_4250_, lean_object* v_a_4251_, lean_object* v_a_4252_){
_start:
{
lean_object* v___y_4254_; uint8_t v___y_4255_; lean_object* v___y_4256_; lean_object* v___y_4257_; lean_object* v___y_4258_; lean_object* v___y_4259_; lean_object* v___y_4260_; lean_object* v___y_4261_; lean_object* v___y_4262_; uint8_t v___y_4266_; lean_object* v___y_4267_; lean_object* v___y_4268_; lean_object* v___y_4269_; lean_object* v___y_4270_; lean_object* v___y_4271_; lean_object* v___y_4272_; lean_object* v___y_4273_; lean_object* v___y_4274_; lean_object* v_env_4280_; lean_object* v___x_4281_; 
v_env_4280_ = lean_ctor_get(v_a_4251_, 0);
lean_inc_ref(v_a_4251_);
lean_inc(v_stx_4250_);
v___x_4281_ = lean_apply_3(v_initialFmt_4249_, v_stx_4250_, v_a_4251_, v_a_4252_);
if (lean_ptr_tag(v___x_4281_) == 0)
{
lean_object* v_a_4282_; 
v_a_4282_ = lean_ctor_get(v___x_4281_, 0);
lean_inc(v_a_4282_);
if (lean_obj_tag(v_a_4282_) == 1)
{
lean_object* v_a_4283_; lean_object* v_val_4284_; lean_object* v___x_4285_; 
v_a_4283_ = lean_ctor_get(v___x_4281_, 1);
lean_inc(v_a_4283_);
lean_dec_ref_known(v___x_4281_, 2);
v_val_4284_ = lean_ctor_get(v_a_4282_, 0);
lean_inc(v_val_4284_);
lean_dec_ref_known(v_a_4282_, 1);
v___x_4285_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(v_stx_4250_, v_a_4251_, v_a_4283_);
lean_dec(v_stx_4250_);
if (lean_ptr_tag(v___x_4285_) == 0)
{
lean_object* v_a_4286_; lean_object* v_a_4287_; uint8_t v___y_4289_; uint8_t v___x_4339_; 
v_a_4286_ = lean_ctor_get(v___x_4285_, 0);
lean_inc(v_a_4286_);
v_a_4287_ = lean_ctor_get(v___x_4285_, 1);
lean_inc(v_a_4287_);
lean_dec_ref_known(v___x_4285_, 2);
v___x_4339_ = lean_unbox(v_a_4286_);
lean_dec(v_a_4286_);
if (v___x_4339_ == 0)
{
uint8_t v___x_4340_; 
v___x_4340_ = 1;
v___y_4289_ = v___x_4340_;
goto v___jp_4288_;
}
else
{
uint8_t v___x_4341_; 
v___x_4341_ = 0;
v___y_4289_ = v___x_4341_;
goto v___jp_4288_;
}
v___jp_4288_:
{
lean_object* v___x_4290_; 
v___x_4290_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v_env_4280_, v_val_4284_, v_a_4251_, v_a_4287_);
if (lean_ptr_tag(v___x_4290_) == 0)
{
lean_object* v_a_4291_; lean_object* v_a_4292_; lean_object* v_ifTk_4293_; lean_object* v_cond_4294_; lean_object* v_thenTk_4295_; lean_object* v_thenBody_4296_; lean_object* v_elseIfs_4297_; lean_object* v_elseTk_x3f_4298_; lean_object* v_elseBody_x3f_4299_; lean_object* v___x_4300_; 
v_a_4291_ = lean_ctor_get(v___x_4290_, 0);
lean_inc(v_a_4291_);
v_a_4292_ = lean_ctor_get(v___x_4290_, 1);
lean_inc(v_a_4292_);
lean_dec_ref_known(v___x_4290_, 2);
v_ifTk_4293_ = lean_ctor_get(v_a_4291_, 0);
lean_inc(v_ifTk_4293_);
v_cond_4294_ = lean_ctor_get(v_a_4291_, 1);
lean_inc_ref(v_cond_4294_);
v_thenTk_4295_ = lean_ctor_get(v_a_4291_, 2);
lean_inc(v_thenTk_4295_);
v_thenBody_4296_ = lean_ctor_get(v_a_4291_, 3);
lean_inc(v_thenBody_4296_);
v_elseIfs_4297_ = lean_ctor_get(v_a_4291_, 4);
lean_inc_ref(v_elseIfs_4297_);
v_elseTk_x3f_4298_ = lean_ctor_get(v_a_4291_, 5);
lean_inc(v_elseTk_x3f_4298_);
v_elseBody_x3f_4299_ = lean_ctor_get(v_a_4291_, 6);
lean_inc(v_elseBody_x3f_4299_);
lean_dec(v_a_4291_);
v___x_4300_ = l_Lean_Fmt_fmt(v_ifTk_4293_, v_a_4251_, v_a_4292_);
if (lean_ptr_tag(v___x_4300_) == 0)
{
lean_object* v_a_4301_; lean_object* v_a_4302_; lean_object* v___x_4303_; 
v_a_4301_ = lean_ctor_get(v___x_4300_, 0);
lean_inc(v_a_4301_);
v_a_4302_ = lean_ctor_get(v___x_4300_, 1);
lean_inc(v_a_4302_);
lean_dec_ref_known(v___x_4300_, 2);
v___x_4303_ = l_Lean_Fmt_fmt(v_thenTk_4295_, v_a_4251_, v_a_4302_);
if (lean_ptr_tag(v___x_4303_) == 0)
{
lean_object* v_a_4304_; lean_object* v_a_4305_; lean_object* v___x_4306_; 
v_a_4304_ = lean_ctor_get(v___x_4303_, 0);
lean_inc(v_a_4304_);
v_a_4305_ = lean_ctor_get(v___x_4303_, 1);
lean_inc(v_a_4305_);
lean_dec_ref_known(v___x_4303_, 2);
v___x_4306_ = l_Lean_Fmt_fmt(v_thenBody_4296_, v_a_4251_, v_a_4305_);
if (lean_ptr_tag(v___x_4306_) == 0)
{
lean_object* v_a_4307_; lean_object* v_a_4308_; size_t v_sz_4309_; size_t v___x_4310_; lean_object* v___x_4311_; 
v_a_4307_ = lean_ctor_get(v___x_4306_, 0);
lean_inc(v_a_4307_);
v_a_4308_ = lean_ctor_get(v___x_4306_, 1);
lean_inc(v_a_4308_);
lean_dec_ref_known(v___x_4306_, 2);
v_sz_4309_ = lean_array_size(v_elseIfs_4297_);
v___x_4310_ = ((size_t)0ULL);
v___x_4311_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(v_sz_4309_, v___x_4310_, v_elseIfs_4297_, v_a_4251_, v_a_4308_);
if (lean_ptr_tag(v___x_4311_) == 0)
{
if (!lean_is_scalar(v_elseTk_x3f_4298_))
{
lean_object* v_a_4315_; lean_object* v_a_4316_; lean_object* v_val_4317_; lean_object* v___x_4318_; 
v_a_4315_ = lean_ctor_get(v___x_4311_, 0);
lean_inc(v_a_4315_);
v_a_4316_ = lean_ctor_get(v___x_4311_, 1);
lean_inc(v_a_4316_);
lean_dec_ref_known(v___x_4311_, 2);
v_val_4317_ = lean_ctor_get(v_elseTk_x3f_4298_, 0);
lean_inc(v_val_4317_);
lean_dec_ref_known(v_elseTk_x3f_4298_, 1);
v___x_4318_ = l_Lean_Fmt_fmt(v_val_4317_, v_a_4251_, v_a_4316_);
if (lean_ptr_tag(v___x_4318_) == 0)
{
lean_object* v_a_4319_; lean_object* v_a_4320_; 
v_a_4319_ = lean_ctor_get(v___x_4318_, 0);
lean_inc(v_a_4319_);
v_a_4320_ = lean_ctor_get(v___x_4318_, 1);
lean_inc(v_a_4320_);
lean_dec_ref_known(v___x_4318_, 2);
v___y_4266_ = v___y_4289_;
v___y_4267_ = v_a_4320_;
v___y_4268_ = v_a_4307_;
v___y_4269_ = v_elseBody_x3f_4299_;
v___y_4270_ = v_a_4304_;
v___y_4271_ = v_a_4315_;
v___y_4272_ = v_cond_4294_;
v___y_4273_ = v_a_4301_;
v___y_4274_ = v_a_4319_;
goto v___jp_4265_;
}
else
{
lean_dec(v_a_4315_);
lean_dec(v_a_4307_);
lean_dec(v_a_4304_);
lean_dec(v_a_4301_);
lean_dec(v_elseBody_x3f_4299_);
lean_dec_ref(v_cond_4294_);
return v___x_4318_;
}
}
else
{
lean_object* v_a_4312_; lean_object* v_a_4313_; lean_object* v___x_4314_; 
v_a_4312_ = lean_ctor_get(v___x_4311_, 0);
lean_inc(v_a_4312_);
v_a_4313_ = lean_ctor_get(v___x_4311_, 1);
lean_inc(v_a_4313_);
lean_dec_ref_known(v___x_4311_, 2);
v___x_4314_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4266_ = v___y_4289_;
v___y_4267_ = v_a_4313_;
v___y_4268_ = v_a_4307_;
v___y_4269_ = v_elseBody_x3f_4299_;
v___y_4270_ = v_a_4304_;
v___y_4271_ = v_a_4312_;
v___y_4272_ = v_cond_4294_;
v___y_4273_ = v_a_4301_;
v___y_4274_ = v___x_4314_;
goto v___jp_4265_;
}
}
else
{
lean_object* v_a_4321_; lean_object* v_a_4322_; lean_object* v___x_4324_; uint8_t v_isShared_4325_; uint8_t v_isSharedCheck_4329_; 
lean_dec(v_a_4307_);
lean_dec(v_a_4304_);
lean_dec(v_a_4301_);
lean_dec(v_elseBody_x3f_4299_);
lean_dec(v_elseTk_x3f_4298_);
lean_dec_ref(v_cond_4294_);
v_a_4321_ = lean_ctor_get(v___x_4311_, 0);
v_a_4322_ = lean_ctor_get(v___x_4311_, 1);
v_isSharedCheck_4329_ = !lean_is_exclusive(v___x_4311_);
if (v_isSharedCheck_4329_ == 0)
{
v___x_4324_ = v___x_4311_;
v_isShared_4325_ = v_isSharedCheck_4329_;
goto v_resetjp_4323_;
}
else
{
lean_inc(v_a_4322_);
lean_inc(v_a_4321_);
lean_dec(v___x_4311_);
v___x_4324_ = lean_box(0);
v_isShared_4325_ = v_isSharedCheck_4329_;
goto v_resetjp_4323_;
}
v_resetjp_4323_:
{
lean_object* v___x_4327_; 
if (v_isShared_4325_ == 0)
{
v___x_4327_ = v___x_4324_;
goto v_reusejp_4326_;
}
else
{
lean_object* v_reuseFailAlloc_4328_; 
v_reuseFailAlloc_4328_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4328_, 0, v_a_4321_);
lean_ctor_set(v_reuseFailAlloc_4328_, 1, v_a_4322_);
v___x_4327_ = v_reuseFailAlloc_4328_;
goto v_reusejp_4326_;
}
v_reusejp_4326_:
{
return v___x_4327_;
}
}
}
}
else
{
lean_dec(v_a_4304_);
lean_dec(v_a_4301_);
lean_dec(v_elseBody_x3f_4299_);
lean_dec(v_elseTk_x3f_4298_);
lean_dec_ref(v_elseIfs_4297_);
lean_dec_ref(v_cond_4294_);
return v___x_4306_;
}
}
else
{
lean_dec(v_a_4301_);
lean_dec(v_elseBody_x3f_4299_);
lean_dec(v_elseTk_x3f_4298_);
lean_dec_ref(v_elseIfs_4297_);
lean_dec(v_thenBody_4296_);
lean_dec_ref(v_cond_4294_);
return v___x_4303_;
}
}
else
{
lean_dec(v_elseBody_x3f_4299_);
lean_dec(v_elseTk_x3f_4298_);
lean_dec_ref(v_elseIfs_4297_);
lean_dec(v_thenBody_4296_);
lean_dec(v_thenTk_4295_);
lean_dec_ref(v_cond_4294_);
return v___x_4300_;
}
}
else
{
lean_object* v_a_4330_; lean_object* v_a_4331_; lean_object* v___x_4333_; uint8_t v_isShared_4334_; uint8_t v_isSharedCheck_4338_; 
v_a_4330_ = lean_ctor_get(v___x_4290_, 0);
v_a_4331_ = lean_ctor_get(v___x_4290_, 1);
v_isSharedCheck_4338_ = !lean_is_exclusive(v___x_4290_);
if (v_isSharedCheck_4338_ == 0)
{
v___x_4333_ = v___x_4290_;
v_isShared_4334_ = v_isSharedCheck_4338_;
goto v_resetjp_4332_;
}
else
{
lean_inc(v_a_4331_);
lean_inc(v_a_4330_);
lean_dec(v___x_4290_);
v___x_4333_ = lean_box(0);
v_isShared_4334_ = v_isSharedCheck_4338_;
goto v_resetjp_4332_;
}
v_resetjp_4332_:
{
lean_object* v___x_4336_; 
if (v_isShared_4334_ == 0)
{
v___x_4336_ = v___x_4333_;
goto v_reusejp_4335_;
}
else
{
lean_object* v_reuseFailAlloc_4337_; 
v_reuseFailAlloc_4337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4337_, 0, v_a_4330_);
lean_ctor_set(v_reuseFailAlloc_4337_, 1, v_a_4331_);
v___x_4336_ = v_reuseFailAlloc_4337_;
goto v_reusejp_4335_;
}
v_reusejp_4335_:
{
return v___x_4336_;
}
}
}
}
}
else
{
lean_object* v_a_4342_; lean_object* v_a_4343_; lean_object* v___x_4345_; uint8_t v_isShared_4346_; uint8_t v_isSharedCheck_4350_; 
lean_dec(v_val_4284_);
v_a_4342_ = lean_ctor_get(v___x_4285_, 0);
v_a_4343_ = lean_ctor_get(v___x_4285_, 1);
v_isSharedCheck_4350_ = !lean_is_exclusive(v___x_4285_);
if (v_isSharedCheck_4350_ == 0)
{
v___x_4345_ = v___x_4285_;
v_isShared_4346_ = v_isSharedCheck_4350_;
goto v_resetjp_4344_;
}
else
{
lean_inc(v_a_4343_);
lean_inc(v_a_4342_);
lean_dec(v___x_4285_);
v___x_4345_ = lean_box(0);
v_isShared_4346_ = v_isSharedCheck_4350_;
goto v_resetjp_4344_;
}
v_resetjp_4344_:
{
lean_object* v___x_4348_; 
if (v_isShared_4346_ == 0)
{
v___x_4348_ = v___x_4345_;
goto v_reusejp_4347_;
}
else
{
lean_object* v_reuseFailAlloc_4349_; 
v_reuseFailAlloc_4349_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4349_, 0, v_a_4342_);
lean_ctor_set(v_reuseFailAlloc_4349_, 1, v_a_4343_);
v___x_4348_ = v_reuseFailAlloc_4349_;
goto v_reusejp_4347_;
}
v_reusejp_4347_:
{
return v___x_4348_;
}
}
}
}
else
{
lean_object* v_a_4351_; lean_object* v___x_4353_; uint8_t v_isShared_4354_; uint8_t v_isSharedCheck_4359_; 
lean_dec(v_a_4282_);
lean_dec(v_stx_4250_);
v_a_4351_ = lean_ctor_get(v___x_4281_, 1);
v_isSharedCheck_4359_ = !lean_is_exclusive(v___x_4281_);
if (v_isSharedCheck_4359_ == 0)
{
lean_object* v_unused_4360_; 
v_unused_4360_ = lean_ctor_get(v___x_4281_, 0);
lean_dec(v_unused_4360_);
v___x_4353_ = v___x_4281_;
v_isShared_4354_ = v_isSharedCheck_4359_;
goto v_resetjp_4352_;
}
else
{
lean_inc(v_a_4351_);
lean_dec(v___x_4281_);
v___x_4353_ = lean_box(0);
v_isShared_4354_ = v_isSharedCheck_4359_;
goto v_resetjp_4352_;
}
v_resetjp_4352_:
{
lean_object* v___x_4355_; lean_object* v___x_4357_; 
v___x_4355_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_4354_ == 0)
{
lean_ctor_set_tag(v___x_4353_, 1);
lean_ctor_set(v___x_4353_, 0, v___x_4355_);
v___x_4357_ = v___x_4353_;
goto v_reusejp_4356_;
}
else
{
lean_object* v_reuseFailAlloc_4358_; 
v_reuseFailAlloc_4358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4358_, 0, v___x_4355_);
lean_ctor_set(v_reuseFailAlloc_4358_, 1, v_a_4351_);
v___x_4357_ = v_reuseFailAlloc_4358_;
goto v_reusejp_4356_;
}
v_reusejp_4356_:
{
return v___x_4357_;
}
}
}
}
else
{
lean_object* v_a_4361_; lean_object* v_a_4362_; lean_object* v___x_4364_; uint8_t v_isShared_4365_; uint8_t v_isSharedCheck_4369_; 
lean_dec(v_stx_4250_);
v_a_4361_ = lean_ctor_get(v___x_4281_, 0);
v_a_4362_ = lean_ctor_get(v___x_4281_, 1);
v_isSharedCheck_4369_ = !lean_is_exclusive(v___x_4281_);
if (v_isSharedCheck_4369_ == 0)
{
v___x_4364_ = v___x_4281_;
v_isShared_4365_ = v_isSharedCheck_4369_;
goto v_resetjp_4363_;
}
else
{
lean_inc(v_a_4362_);
lean_inc(v_a_4361_);
lean_dec(v___x_4281_);
v___x_4364_ = lean_box(0);
v_isShared_4365_ = v_isSharedCheck_4369_;
goto v_resetjp_4363_;
}
v_resetjp_4363_:
{
lean_object* v___x_4367_; 
if (v_isShared_4365_ == 0)
{
v___x_4367_ = v___x_4364_;
goto v_reusejp_4366_;
}
else
{
lean_object* v_reuseFailAlloc_4368_; 
v_reuseFailAlloc_4368_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4368_, 0, v_a_4361_);
lean_ctor_set(v_reuseFailAlloc_4368_, 1, v_a_4362_);
v___x_4367_ = v_reuseFailAlloc_4368_;
goto v_reusejp_4366_;
}
v_reusejp_4366_:
{
return v___x_4367_;
}
}
}
v___jp_4253_:
{
lean_object* v___x_4263_; lean_object* v___x_4264_; 
v___x_4263_ = l_Lean_Fmt_Layouts_conditional(v___y_4261_, v___y_4260_, v___y_4258_, v___y_4257_, v___y_4259_, v___y_4256_, v___y_4262_, v___y_4255_);
lean_dec_ref(v___y_4259_);
v___x_4264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4264_, 0, v___x_4263_);
lean_ctor_set(v___x_4264_, 1, v___y_4254_);
return v___x_4264_;
}
v___jp_4265_:
{
if (!lean_is_scalar(v___y_4269_))
{
lean_object* v_val_4276_; lean_object* v___x_4277_; 
v_val_4276_ = lean_ctor_get(v___y_4269_, 0);
lean_inc(v_val_4276_);
lean_dec_ref_known(v___y_4269_, 1);
v___x_4277_ = l_Lean_Fmt_fmt(v_val_4276_, v_a_4251_, v___y_4267_);
if (lean_ptr_tag(v___x_4277_) == 0)
{
lean_object* v_a_4278_; lean_object* v_a_4279_; 
v_a_4278_ = lean_ctor_get(v___x_4277_, 0);
lean_inc(v_a_4278_);
v_a_4279_ = lean_ctor_get(v___x_4277_, 1);
lean_inc(v_a_4279_);
lean_dec_ref_known(v___x_4277_, 2);
v___y_4254_ = v_a_4279_;
v___y_4255_ = v___y_4266_;
v___y_4256_ = v___y_4274_;
v___y_4257_ = v___y_4268_;
v___y_4258_ = v___y_4270_;
v___y_4259_ = v___y_4271_;
v___y_4260_ = v___y_4272_;
v___y_4261_ = v___y_4273_;
v___y_4262_ = v_a_4278_;
goto v___jp_4253_;
}
else
{
lean_dec_ref(v___y_4274_);
lean_dec_ref(v___y_4273_);
lean_dec_ref(v___y_4272_);
lean_dec_ref(v___y_4271_);
lean_dec_ref(v___y_4270_);
lean_dec_ref(v___y_4268_);
return v___x_4277_;
}
}
else
{
lean_object* v___x_4275_; 
v___x_4275_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4254_ = v___y_4267_;
v___y_4255_ = v___y_4266_;
v___y_4256_ = v___y_4274_;
v___y_4257_ = v___y_4268_;
v___y_4258_ = v___y_4270_;
v___y_4259_ = v___y_4271_;
v___y_4260_ = v___y_4272_;
v___y_4261_ = v___y_4273_;
v___y_4262_ = v___x_4275_;
goto v___jp_4253_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConditional___boxed(lean_object* v_initialFmt_4370_, lean_object* v_stx_4371_, lean_object* v_a_4372_, lean_object* v_a_4373_){
_start:
{
lean_object* v_res_4374_; 
v_res_4374_ = l_Lean_Fmt_fmtConditional(v_initialFmt_4370_, v_stx_4371_, v_a_4372_, v_a_4373_);
lean_dec_ref(v_a_4372_);
return v_res_4374_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0(lean_object* v___x_4375_, lean_object* v_inst_4376_, lean_object* v_a_4377_, lean_object* v___y_4378_, lean_object* v___y_4379_){
_start:
{
lean_object* v___x_4380_; 
v___x_4380_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v___x_4375_, v_a_4377_, v___y_4378_, v___y_4379_);
return v___x_4380_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___boxed(lean_object* v___x_4381_, lean_object* v_inst_4382_, lean_object* v_a_4383_, lean_object* v___y_4384_, lean_object* v___y_4385_){
_start:
{
lean_object* v_res_4386_; 
v_res_4386_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0(v___x_4381_, v_inst_4382_, v_a_4383_, v___y_4384_, v___y_4385_);
lean_dec_ref(v___y_4384_);
lean_dec_ref(v___x_4381_);
return v_res_4386_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(size_t v_sz_4387_, size_t v_i_4388_, lean_object* v_bs_4389_, lean_object* v___y_4390_, lean_object* v___y_4391_){
_start:
{
uint8_t v___x_4392_; 
v___x_4392_ = lean_usize_dec_lt(v_i_4388_, v_sz_4387_);
if (v___x_4392_ == 0)
{
lean_object* v___x_4393_; 
v___x_4393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4393_, 0, v_bs_4389_);
lean_ctor_set(v___x_4393_, 1, v___y_4391_);
return v___x_4393_;
}
else
{
lean_object* v_v_4394_; size_t v_sz_4395_; size_t v___x_4396_; lean_object* v___x_4397_; 
v_v_4394_ = lean_array_uget_borrowed(v_bs_4389_, v_i_4388_);
v_sz_4395_ = lean_array_size(v_v_4394_);
v___x_4396_ = ((size_t)0ULL);
lean_inc(v_v_4394_);
v___x_4397_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_4395_, v___x_4396_, v_v_4394_, v___y_4390_, v___y_4391_);
if (lean_ptr_tag(v___x_4397_) == 0)
{
lean_object* v_a_4398_; lean_object* v_a_4399_; lean_object* v___x_4400_; lean_object* v_bs_x27_4401_; size_t v___x_4402_; size_t v___x_4403_; lean_object* v___x_4404_; 
v_a_4398_ = lean_ctor_get(v___x_4397_, 0);
lean_inc(v_a_4398_);
v_a_4399_ = lean_ctor_get(v___x_4397_, 1);
lean_inc(v_a_4399_);
lean_dec_ref_known(v___x_4397_, 2);
v___x_4400_ = lean_unsigned_to_nat(0u);
v_bs_x27_4401_ = lean_array_uset(v_bs_4389_, v_i_4388_, v___x_4400_);
v___x_4402_ = ((size_t)1ULL);
v___x_4403_ = lean_usize_add(v_i_4388_, v___x_4402_);
v___x_4404_ = lean_array_uset(v_bs_x27_4401_, v_i_4388_, v_a_4398_);
v_i_4388_ = v___x_4403_;
v_bs_4389_ = v___x_4404_;
v___y_4391_ = v_a_4399_;
goto _start;
}
else
{
lean_dec_ref(v_bs_4389_);
return v___x_4397_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0___boxed(lean_object* v_sz_4406_, lean_object* v_i_4407_, lean_object* v_bs_4408_, lean_object* v___y_4409_, lean_object* v___y_4410_){
_start:
{
size_t v_sz_boxed_4411_; size_t v_i_boxed_4412_; lean_object* v_res_4413_; 
v_sz_boxed_4411_ = lean_unbox_usize(v_sz_4406_);
lean_dec(v_sz_4406_);
v_i_boxed_4412_ = lean_unbox_usize(v_i_4407_);
lean_dec(v_i_4407_);
v_res_4413_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(v_sz_boxed_4411_, v_i_boxed_4412_, v_bs_4408_, v___y_4409_, v___y_4410_);
lean_dec_ref(v___y_4409_);
return v_res_4413_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(size_t v_sz_4414_, size_t v_i_4415_, lean_object* v_bs_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_){
_start:
{
uint8_t v___x_4419_; 
v___x_4419_ = lean_usize_dec_lt(v_i_4415_, v_sz_4414_);
if (v___x_4419_ == 0)
{
lean_object* v___x_4420_; 
v___x_4420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4420_, 0, v_bs_4416_);
lean_ctor_set(v___x_4420_, 1, v___y_4418_);
return v___x_4420_;
}
else
{
lean_object* v_v_4421_; size_t v_sz_4422_; size_t v___x_4423_; lean_object* v___x_4424_; 
v_v_4421_ = lean_array_uget_borrowed(v_bs_4416_, v_i_4415_);
v_sz_4422_ = lean_array_size(v_v_4421_);
v___x_4423_ = ((size_t)0ULL);
lean_inc(v_v_4421_);
v___x_4424_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(v_sz_4422_, v___x_4423_, v_v_4421_, v___y_4417_, v___y_4418_);
if (lean_ptr_tag(v___x_4424_) == 0)
{
lean_object* v_a_4425_; lean_object* v_a_4426_; lean_object* v___x_4427_; lean_object* v_bs_x27_4428_; size_t v___x_4429_; size_t v___x_4430_; lean_object* v___x_4431_; 
v_a_4425_ = lean_ctor_get(v___x_4424_, 0);
lean_inc(v_a_4425_);
v_a_4426_ = lean_ctor_get(v___x_4424_, 1);
lean_inc(v_a_4426_);
lean_dec_ref_known(v___x_4424_, 2);
v___x_4427_ = lean_unsigned_to_nat(0u);
v_bs_x27_4428_ = lean_array_uset(v_bs_4416_, v_i_4415_, v___x_4427_);
v___x_4429_ = ((size_t)1ULL);
v___x_4430_ = lean_usize_add(v_i_4415_, v___x_4429_);
v___x_4431_ = lean_array_uset(v_bs_x27_4428_, v_i_4415_, v_a_4425_);
v_i_4415_ = v___x_4430_;
v_bs_4416_ = v___x_4431_;
v___y_4418_ = v_a_4426_;
goto _start;
}
else
{
lean_dec_ref(v_bs_4416_);
return v___x_4424_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1___boxed(lean_object* v_sz_4433_, lean_object* v_i_4434_, lean_object* v_bs_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_){
_start:
{
size_t v_sz_boxed_4438_; size_t v_i_boxed_4439_; lean_object* v_res_4440_; 
v_sz_boxed_4438_ = lean_unbox_usize(v_sz_4433_);
lean_dec(v_sz_4433_);
v_i_boxed_4439_ = lean_unbox_usize(v_i_4434_);
lean_dec(v_i_4434_);
v_res_4440_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(v_sz_boxed_4438_, v_i_boxed_4439_, v_bs_4435_, v___y_4436_, v___y_4437_);
lean_dec_ref(v___y_4436_);
return v_res_4440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderGroups(lean_object* v_bgs_4441_, lean_object* v_a_4442_, lean_object* v_a_4443_){
_start:
{
size_t v_sz_4444_; size_t v___x_4445_; lean_object* v___x_4446_; 
v_sz_4444_ = lean_array_size(v_bgs_4441_);
v___x_4445_ = ((size_t)0ULL);
v___x_4446_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(v_sz_4444_, v___x_4445_, v_bgs_4441_, v_a_4442_, v_a_4443_);
return v___x_4446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderGroups___boxed(lean_object* v_bgs_4447_, lean_object* v_a_4448_, lean_object* v_a_4449_){
_start:
{
lean_object* v_res_4450_; 
v_res_4450_ = l_Lean_Fmt_fmtBinderGroups(v_bgs_4447_, v_a_4448_, v_a_4449_);
lean_dec_ref(v_a_4448_);
return v_res_4450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithBinderPred(lean_object* v_lhs_4451_, lean_object* v_rhs_4452_, lean_object* v_a_4453_, lean_object* v_a_4454_){
_start:
{
lean_object* v___x_4455_; 
v___x_4455_ = l_Lean_Fmt_fmt(v_lhs_4451_, v_a_4453_, v_a_4454_);
if (lean_ptr_tag(v___x_4455_) == 0)
{
lean_object* v_a_4456_; lean_object* v_a_4457_; lean_object* v___x_4458_; 
v_a_4456_ = lean_ctor_get(v___x_4455_, 0);
lean_inc(v_a_4456_);
v_a_4457_ = lean_ctor_get(v___x_4455_, 1);
lean_inc(v_a_4457_);
lean_dec_ref_known(v___x_4455_, 2);
v___x_4458_ = l_Lean_Fmt_fmt(v_rhs_4452_, v_a_4453_, v_a_4457_);
if (lean_ptr_tag(v___x_4458_) == 0)
{
lean_object* v_a_4459_; lean_object* v_a_4460_; lean_object* v___x_4462_; uint8_t v_isShared_4463_; uint8_t v_isSharedCheck_4474_; 
v_a_4459_ = lean_ctor_get(v___x_4458_, 0);
v_a_4460_ = lean_ctor_get(v___x_4458_, 1);
v_isSharedCheck_4474_ = !lean_is_exclusive(v___x_4458_);
if (v_isSharedCheck_4474_ == 0)
{
v___x_4462_ = v___x_4458_;
v_isShared_4463_ = v_isSharedCheck_4474_;
goto v_resetjp_4461_;
}
else
{
lean_inc(v_a_4460_);
lean_inc(v_a_4459_);
lean_dec(v___x_4458_);
v___x_4462_ = lean_box(0);
v_isShared_4463_ = v_isSharedCheck_4474_;
goto v_resetjp_4461_;
}
v_resetjp_4461_:
{
lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; uint8_t v___x_4468_; lean_object* v___x_4469_; lean_object* v___x_4470_; lean_object* v___x_4472_; 
v___x_4464_ = lean_unsigned_to_nat(2u);
v___x_4465_ = lean_mk_empty_array_with_capacity(v___x_4464_);
v___x_4466_ = lean_array_push(v___x_4465_, v_a_4456_);
v___x_4467_ = lean_array_push(v___x_4466_, v_a_4459_);
v___x_4468_ = 1;
v___x_4469_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_4467_, v___x_4468_);
lean_dec_ref(v___x_4467_);
v___x_4470_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4469_);
if (v_isShared_4463_ == 0)
{
lean_ctor_set(v___x_4462_, 0, v___x_4470_);
v___x_4472_ = v___x_4462_;
goto v_reusejp_4471_;
}
else
{
lean_object* v_reuseFailAlloc_4473_; 
v_reuseFailAlloc_4473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4473_, 0, v___x_4470_);
lean_ctor_set(v_reuseFailAlloc_4473_, 1, v_a_4460_);
v___x_4472_ = v_reuseFailAlloc_4473_;
goto v_reusejp_4471_;
}
v_reusejp_4471_:
{
return v___x_4472_;
}
}
}
else
{
lean_dec(v_a_4456_);
return v___x_4458_;
}
}
else
{
lean_dec(v_rhs_4452_);
return v___x_4455_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithBinderPred___boxed(lean_object* v_lhs_4475_, lean_object* v_rhs_4476_, lean_object* v_a_4477_, lean_object* v_a_4478_){
_start:
{
lean_object* v_res_4479_; 
v_res_4479_ = l_Lean_Fmt_fmtWithBinderPred(v_lhs_4475_, v_rhs_4476_, v_a_4477_, v_a_4478_);
lean_dec_ref(v_a_4477_);
return v_res_4479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifierHead(lean_object* v_head_4480_, lean_object* v_a_4481_, lean_object* v_a_4482_){
_start:
{
lean_object* v_quantifier_4483_; lean_object* v_binders_4484_; lean_object* v_typeAscriptionTk_x3f_4485_; lean_object* v_type_x3f_4486_; lean_object* v_commaTk_4487_; lean_object* v___x_4489_; uint8_t v_isShared_4490_; uint8_t v_isSharedCheck_4600_; 
v_quantifier_4483_ = lean_ctor_get(v_head_4480_, 0);
v_binders_4484_ = lean_ctor_get(v_head_4480_, 1);
v_typeAscriptionTk_x3f_4485_ = lean_ctor_get(v_head_4480_, 2);
v_type_x3f_4486_ = lean_ctor_get(v_head_4480_, 3);
v_commaTk_4487_ = lean_ctor_get(v_head_4480_, 4);
v_isSharedCheck_4600_ = !lean_is_exclusive(v_head_4480_);
if (v_isSharedCheck_4600_ == 0)
{
v___x_4489_ = v_head_4480_;
v_isShared_4490_ = v_isSharedCheck_4600_;
goto v_resetjp_4488_;
}
else
{
lean_inc(v_commaTk_4487_);
lean_inc(v_type_x3f_4486_);
lean_inc(v_typeAscriptionTk_x3f_4485_);
lean_inc(v_binders_4484_);
lean_inc(v_quantifier_4483_);
lean_dec(v_head_4480_);
v___x_4489_ = lean_box(0);
v_isShared_4490_ = v_isSharedCheck_4600_;
goto v_resetjp_4488_;
}
v_resetjp_4488_:
{
lean_object* v___x_4491_; 
v___x_4491_ = l_Lean_Fmt_fmt(v_quantifier_4483_, v_a_4481_, v_a_4482_);
if (lean_ptr_tag(v___x_4491_) == 0)
{
lean_object* v_a_4492_; lean_object* v_a_4493_; lean_object* v___y_4495_; lean_object* v___y_4496_; lean_object* v___y_4497_; lean_object* v___y_4498_; lean_object* v___y_4499_; lean_object* v___y_4523_; lean_object* v___y_4524_; lean_object* v___y_4525_; lean_object* v___y_4526_; lean_object* v_binderGroups_4542_; lean_object* v___y_4543_; lean_object* v___y_4544_; 
v_a_4492_ = lean_ctor_get(v___x_4491_, 0);
lean_inc(v_a_4492_);
v_a_4493_ = lean_ctor_get(v___x_4491_, 1);
lean_inc(v_a_4493_);
lean_dec_ref_known(v___x_4491_, 2);
if (lean_ptr_tag(v_binders_4484_) == 0)
{
lean_object* v_group_4559_; lean_object* v___x_4560_; 
v_group_4559_ = lean_ctor_get(v_binders_4484_, 0);
lean_inc_ref(v_group_4559_);
lean_dec_ref_known(v_binders_4484_, 1);
v___x_4560_ = l_Lean_Fmt_fmtBinderGroups(v_group_4559_, v_a_4481_, v_a_4493_);
if (lean_ptr_tag(v___x_4560_) == 0)
{
lean_object* v_a_4561_; lean_object* v_a_4562_; 
v_a_4561_ = lean_ctor_get(v___x_4560_, 0);
lean_inc(v_a_4561_);
v_a_4562_ = lean_ctor_get(v___x_4560_, 1);
lean_inc(v_a_4562_);
lean_dec_ref_known(v___x_4560_, 2);
v_binderGroups_4542_ = v_a_4561_;
v___y_4543_ = v_a_4481_;
v___y_4544_ = v_a_4562_;
goto v___jp_4541_;
}
else
{
lean_object* v_a_4563_; lean_object* v_a_4564_; lean_object* v___x_4566_; uint8_t v_isShared_4567_; uint8_t v_isSharedCheck_4571_; 
lean_dec(v_a_4492_);
lean_del_object(v___x_4489_);
lean_dec(v_commaTk_4487_);
lean_dec(v_type_x3f_4486_);
lean_dec(v_typeAscriptionTk_x3f_4485_);
v_a_4563_ = lean_ctor_get(v___x_4560_, 0);
v_a_4564_ = lean_ctor_get(v___x_4560_, 1);
v_isSharedCheck_4571_ = !lean_is_exclusive(v___x_4560_);
if (v_isSharedCheck_4571_ == 0)
{
v___x_4566_ = v___x_4560_;
v_isShared_4567_ = v_isSharedCheck_4571_;
goto v_resetjp_4565_;
}
else
{
lean_inc(v_a_4564_);
lean_inc(v_a_4563_);
lean_dec(v___x_4560_);
v___x_4566_ = lean_box(0);
v_isShared_4567_ = v_isSharedCheck_4571_;
goto v_resetjp_4565_;
}
v_resetjp_4565_:
{
lean_object* v___x_4569_; 
if (v_isShared_4567_ == 0)
{
v___x_4569_ = v___x_4566_;
goto v_reusejp_4568_;
}
else
{
lean_object* v_reuseFailAlloc_4570_; 
v_reuseFailAlloc_4570_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4570_, 0, v_a_4563_);
lean_ctor_set(v_reuseFailAlloc_4570_, 1, v_a_4564_);
v___x_4569_ = v_reuseFailAlloc_4570_;
goto v_reusejp_4568_;
}
v_reusejp_4568_:
{
return v___x_4569_;
}
}
}
}
else
{
lean_object* v_lhs_4572_; lean_object* v_rhs_4573_; lean_object* v___x_4574_; 
v_lhs_4572_ = lean_ctor_get(v_binders_4484_, 0);
lean_inc(v_lhs_4572_);
v_rhs_4573_ = lean_ctor_get(v_binders_4484_, 1);
lean_inc(v_rhs_4573_);
lean_dec_ref_known(v_binders_4484_, 2);
v___x_4574_ = l_Lean_Fmt_fmtWithBinderPred(v_lhs_4572_, v_rhs_4573_, v_a_4481_, v_a_4493_);
if (lean_ptr_tag(v___x_4574_) == 0)
{
lean_object* v_a_4575_; lean_object* v_a_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; 
v_a_4575_ = lean_ctor_get(v___x_4574_, 0);
lean_inc(v_a_4575_);
v_a_4576_ = lean_ctor_get(v___x_4574_, 1);
lean_inc(v_a_4576_);
lean_dec_ref_known(v___x_4574_, 2);
v___x_4577_ = lean_unsigned_to_nat(1u);
v___x_4578_ = lean_mk_empty_array_with_capacity(v___x_4577_);
lean_inc_ref_n(v___x_4578_, 2);
v___x_4579_ = lean_array_push(v___x_4578_, v_a_4575_);
v___x_4580_ = lean_array_push(v___x_4578_, v___x_4579_);
v___x_4581_ = lean_array_push(v___x_4578_, v___x_4580_);
v_binderGroups_4542_ = v___x_4581_;
v___y_4543_ = v_a_4481_;
v___y_4544_ = v_a_4576_;
goto v___jp_4541_;
}
else
{
lean_object* v_a_4582_; lean_object* v_a_4583_; lean_object* v___x_4585_; uint8_t v_isShared_4586_; uint8_t v_isSharedCheck_4590_; 
lean_dec(v_a_4492_);
lean_del_object(v___x_4489_);
lean_dec(v_commaTk_4487_);
lean_dec(v_type_x3f_4486_);
lean_dec(v_typeAscriptionTk_x3f_4485_);
v_a_4582_ = lean_ctor_get(v___x_4574_, 0);
v_a_4583_ = lean_ctor_get(v___x_4574_, 1);
v_isSharedCheck_4590_ = !lean_is_exclusive(v___x_4574_);
if (v_isSharedCheck_4590_ == 0)
{
v___x_4585_ = v___x_4574_;
v_isShared_4586_ = v_isSharedCheck_4590_;
goto v_resetjp_4584_;
}
else
{
lean_inc(v_a_4583_);
lean_inc(v_a_4582_);
lean_dec(v___x_4574_);
v___x_4585_ = lean_box(0);
v_isShared_4586_ = v_isSharedCheck_4590_;
goto v_resetjp_4584_;
}
v_resetjp_4584_:
{
lean_object* v___x_4588_; 
if (v_isShared_4586_ == 0)
{
v___x_4588_ = v___x_4585_;
goto v_reusejp_4587_;
}
else
{
lean_object* v_reuseFailAlloc_4589_; 
v_reuseFailAlloc_4589_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4589_, 0, v_a_4582_);
lean_ctor_set(v_reuseFailAlloc_4589_, 1, v_a_4583_);
v___x_4588_ = v_reuseFailAlloc_4589_;
goto v_reusejp_4587_;
}
v_reusejp_4587_:
{
return v___x_4588_;
}
}
}
}
v___jp_4494_:
{
lean_object* v___x_4500_; 
v___x_4500_ = l_Lean_Fmt_fmt(v_commaTk_4487_, v___y_4495_, v___y_4498_);
if (lean_ptr_tag(v___x_4500_) == 0)
{
lean_object* v_a_4501_; lean_object* v_a_4502_; lean_object* v___x_4504_; uint8_t v_isShared_4505_; uint8_t v_isSharedCheck_4512_; 
v_a_4501_ = lean_ctor_get(v___x_4500_, 0);
v_a_4502_ = lean_ctor_get(v___x_4500_, 1);
v_isSharedCheck_4512_ = !lean_is_exclusive(v___x_4500_);
if (v_isSharedCheck_4512_ == 0)
{
v___x_4504_ = v___x_4500_;
v_isShared_4505_ = v_isSharedCheck_4512_;
goto v_resetjp_4503_;
}
else
{
lean_inc(v_a_4502_);
lean_inc(v_a_4501_);
lean_dec(v___x_4500_);
v___x_4504_ = lean_box(0);
v_isShared_4505_ = v_isSharedCheck_4512_;
goto v_resetjp_4503_;
}
v_resetjp_4503_:
{
lean_object* v___x_4507_; 
if (v_isShared_4490_ == 0)
{
lean_ctor_set(v___x_4489_, 4, v_a_4501_);
lean_ctor_set(v___x_4489_, 3, v___y_4499_);
lean_ctor_set(v___x_4489_, 2, v___y_4497_);
lean_ctor_set(v___x_4489_, 1, v___y_4496_);
lean_ctor_set(v___x_4489_, 0, v_a_4492_);
v___x_4507_ = v___x_4489_;
goto v_reusejp_4506_;
}
else
{
lean_object* v_reuseFailAlloc_4511_; 
v_reuseFailAlloc_4511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4511_, 0, v_a_4492_);
lean_ctor_set(v_reuseFailAlloc_4511_, 1, v___y_4496_);
lean_ctor_set(v_reuseFailAlloc_4511_, 2, v___y_4497_);
lean_ctor_set(v_reuseFailAlloc_4511_, 3, v___y_4499_);
lean_ctor_set(v_reuseFailAlloc_4511_, 4, v_a_4501_);
v___x_4507_ = v_reuseFailAlloc_4511_;
goto v_reusejp_4506_;
}
v_reusejp_4506_:
{
lean_object* v___x_4509_; 
if (v_isShared_4505_ == 0)
{
lean_ctor_set(v___x_4504_, 0, v___x_4507_);
v___x_4509_ = v___x_4504_;
goto v_reusejp_4508_;
}
else
{
lean_object* v_reuseFailAlloc_4510_; 
v_reuseFailAlloc_4510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4510_, 0, v___x_4507_);
lean_ctor_set(v_reuseFailAlloc_4510_, 1, v_a_4502_);
v___x_4509_ = v_reuseFailAlloc_4510_;
goto v_reusejp_4508_;
}
v_reusejp_4508_:
{
return v___x_4509_;
}
}
}
}
else
{
lean_object* v_a_4513_; lean_object* v_a_4514_; lean_object* v___x_4516_; uint8_t v_isShared_4517_; uint8_t v_isSharedCheck_4521_; 
lean_dec_ref(v___y_4499_);
lean_dec_ref(v___y_4497_);
lean_dec_ref(v___y_4496_);
lean_dec(v_a_4492_);
lean_del_object(v___x_4489_);
v_a_4513_ = lean_ctor_get(v___x_4500_, 0);
v_a_4514_ = lean_ctor_get(v___x_4500_, 1);
v_isSharedCheck_4521_ = !lean_is_exclusive(v___x_4500_);
if (v_isSharedCheck_4521_ == 0)
{
v___x_4516_ = v___x_4500_;
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
else
{
lean_inc(v_a_4514_);
lean_inc(v_a_4513_);
lean_dec(v___x_4500_);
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
v_reuseFailAlloc_4520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4520_, 0, v_a_4513_);
lean_ctor_set(v_reuseFailAlloc_4520_, 1, v_a_4514_);
v___x_4519_ = v_reuseFailAlloc_4520_;
goto v_reusejp_4518_;
}
v_reusejp_4518_:
{
return v___x_4519_;
}
}
}
}
v___jp_4522_:
{
if (!lean_is_scalar(v_type_x3f_4486_))
{
lean_object* v_val_4528_; lean_object* v___x_4529_; 
v_val_4528_ = lean_ctor_get(v_type_x3f_4486_, 0);
lean_inc(v_val_4528_);
lean_dec_ref_known(v_type_x3f_4486_, 1);
v___x_4529_ = l_Lean_Fmt_fmt(v_val_4528_, v___y_4524_, v___y_4523_);
if (lean_ptr_tag(v___x_4529_) == 0)
{
lean_object* v_a_4530_; lean_object* v_a_4531_; 
v_a_4530_ = lean_ctor_get(v___x_4529_, 0);
lean_inc(v_a_4530_);
v_a_4531_ = lean_ctor_get(v___x_4529_, 1);
lean_inc(v_a_4531_);
lean_dec_ref_known(v___x_4529_, 2);
v___y_4495_ = v___y_4524_;
v___y_4496_ = v___y_4525_;
v___y_4497_ = v___y_4526_;
v___y_4498_ = v_a_4531_;
v___y_4499_ = v_a_4530_;
goto v___jp_4494_;
}
else
{
lean_object* v_a_4532_; lean_object* v_a_4533_; lean_object* v___x_4535_; uint8_t v_isShared_4536_; uint8_t v_isSharedCheck_4540_; 
lean_dec_ref(v___y_4526_);
lean_dec_ref(v___y_4525_);
lean_dec(v_a_4492_);
lean_del_object(v___x_4489_);
lean_dec(v_commaTk_4487_);
v_a_4532_ = lean_ctor_get(v___x_4529_, 0);
v_a_4533_ = lean_ctor_get(v___x_4529_, 1);
v_isSharedCheck_4540_ = !lean_is_exclusive(v___x_4529_);
if (v_isSharedCheck_4540_ == 0)
{
v___x_4535_ = v___x_4529_;
v_isShared_4536_ = v_isSharedCheck_4540_;
goto v_resetjp_4534_;
}
else
{
lean_inc(v_a_4533_);
lean_inc(v_a_4532_);
lean_dec(v___x_4529_);
v___x_4535_ = lean_box(0);
v_isShared_4536_ = v_isSharedCheck_4540_;
goto v_resetjp_4534_;
}
v_resetjp_4534_:
{
lean_object* v___x_4538_; 
if (v_isShared_4536_ == 0)
{
v___x_4538_ = v___x_4535_;
goto v_reusejp_4537_;
}
else
{
lean_object* v_reuseFailAlloc_4539_; 
v_reuseFailAlloc_4539_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4539_, 0, v_a_4532_);
lean_ctor_set(v_reuseFailAlloc_4539_, 1, v_a_4533_);
v___x_4538_ = v_reuseFailAlloc_4539_;
goto v_reusejp_4537_;
}
v_reusejp_4537_:
{
return v___x_4538_;
}
}
}
}
else
{
lean_object* v___x_4527_; 
v___x_4527_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4495_ = v___y_4524_;
v___y_4496_ = v___y_4525_;
v___y_4497_ = v___y_4526_;
v___y_4498_ = v___y_4523_;
v___y_4499_ = v___x_4527_;
goto v___jp_4494_;
}
}
v___jp_4541_:
{
if (!lean_is_scalar(v_typeAscriptionTk_x3f_4485_))
{
lean_object* v_val_4546_; lean_object* v___x_4547_; 
v_val_4546_ = lean_ctor_get(v_typeAscriptionTk_x3f_4485_, 0);
lean_inc(v_val_4546_);
lean_dec_ref_known(v_typeAscriptionTk_x3f_4485_, 1);
v___x_4547_ = l_Lean_Fmt_fmt(v_val_4546_, v___y_4543_, v___y_4544_);
if (lean_ptr_tag(v___x_4547_) == 0)
{
lean_object* v_a_4548_; lean_object* v_a_4549_; 
v_a_4548_ = lean_ctor_get(v___x_4547_, 0);
lean_inc(v_a_4548_);
v_a_4549_ = lean_ctor_get(v___x_4547_, 1);
lean_inc(v_a_4549_);
lean_dec_ref_known(v___x_4547_, 2);
v___y_4523_ = v_a_4549_;
v___y_4524_ = v___y_4543_;
v___y_4525_ = v_binderGroups_4542_;
v___y_4526_ = v_a_4548_;
goto v___jp_4522_;
}
else
{
lean_object* v_a_4550_; lean_object* v_a_4551_; lean_object* v___x_4553_; uint8_t v_isShared_4554_; uint8_t v_isSharedCheck_4558_; 
lean_dec_ref(v_binderGroups_4542_);
lean_dec(v_a_4492_);
lean_del_object(v___x_4489_);
lean_dec(v_commaTk_4487_);
lean_dec(v_type_x3f_4486_);
v_a_4550_ = lean_ctor_get(v___x_4547_, 0);
v_a_4551_ = lean_ctor_get(v___x_4547_, 1);
v_isSharedCheck_4558_ = !lean_is_exclusive(v___x_4547_);
if (v_isSharedCheck_4558_ == 0)
{
v___x_4553_ = v___x_4547_;
v_isShared_4554_ = v_isSharedCheck_4558_;
goto v_resetjp_4552_;
}
else
{
lean_inc(v_a_4551_);
lean_inc(v_a_4550_);
lean_dec(v___x_4547_);
v___x_4553_ = lean_box(0);
v_isShared_4554_ = v_isSharedCheck_4558_;
goto v_resetjp_4552_;
}
v_resetjp_4552_:
{
lean_object* v___x_4556_; 
if (v_isShared_4554_ == 0)
{
v___x_4556_ = v___x_4553_;
goto v_reusejp_4555_;
}
else
{
lean_object* v_reuseFailAlloc_4557_; 
v_reuseFailAlloc_4557_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4557_, 0, v_a_4550_);
lean_ctor_set(v_reuseFailAlloc_4557_, 1, v_a_4551_);
v___x_4556_ = v_reuseFailAlloc_4557_;
goto v_reusejp_4555_;
}
v_reusejp_4555_:
{
return v___x_4556_;
}
}
}
}
else
{
lean_object* v___x_4545_; 
v___x_4545_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4523_ = v___y_4544_;
v___y_4524_ = v___y_4543_;
v___y_4525_ = v_binderGroups_4542_;
v___y_4526_ = v___x_4545_;
goto v___jp_4522_;
}
}
}
else
{
lean_object* v_a_4591_; lean_object* v_a_4592_; lean_object* v___x_4594_; uint8_t v_isShared_4595_; uint8_t v_isSharedCheck_4599_; 
lean_del_object(v___x_4489_);
lean_dec(v_commaTk_4487_);
lean_dec(v_type_x3f_4486_);
lean_dec(v_typeAscriptionTk_x3f_4485_);
lean_dec_ref(v_binders_4484_);
v_a_4591_ = lean_ctor_get(v___x_4491_, 0);
v_a_4592_ = lean_ctor_get(v___x_4491_, 1);
v_isSharedCheck_4599_ = !lean_is_exclusive(v___x_4491_);
if (v_isSharedCheck_4599_ == 0)
{
v___x_4594_ = v___x_4491_;
v_isShared_4595_ = v_isSharedCheck_4599_;
goto v_resetjp_4593_;
}
else
{
lean_inc(v_a_4592_);
lean_inc(v_a_4591_);
lean_dec(v___x_4491_);
v___x_4594_ = lean_box(0);
v_isShared_4595_ = v_isSharedCheck_4599_;
goto v_resetjp_4593_;
}
v_resetjp_4593_:
{
lean_object* v___x_4597_; 
if (v_isShared_4595_ == 0)
{
v___x_4597_ = v___x_4594_;
goto v_reusejp_4596_;
}
else
{
lean_object* v_reuseFailAlloc_4598_; 
v_reuseFailAlloc_4598_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4598_, 0, v_a_4591_);
lean_ctor_set(v_reuseFailAlloc_4598_, 1, v_a_4592_);
v___x_4597_ = v_reuseFailAlloc_4598_;
goto v_reusejp_4596_;
}
v_reusejp_4596_:
{
return v___x_4597_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifierHead___boxed(lean_object* v_head_4601_, lean_object* v_a_4602_, lean_object* v_a_4603_){
_start:
{
lean_object* v_res_4604_; 
v_res_4604_ = l_Lean_Fmt_fmtQuantifierHead(v_head_4601_, v_a_4602_, v_a_4603_);
lean_dec_ref(v_a_4602_);
return v_res_4604_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(size_t v_sz_4605_, size_t v_i_4606_, lean_object* v_bs_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_){
_start:
{
uint8_t v___x_4610_; 
v___x_4610_ = lean_usize_dec_lt(v_i_4606_, v_sz_4605_);
if (v___x_4610_ == 0)
{
lean_object* v___x_4611_; 
v___x_4611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4611_, 0, v_bs_4607_);
lean_ctor_set(v___x_4611_, 1, v___y_4609_);
return v___x_4611_;
}
else
{
lean_object* v_v_4612_; lean_object* v___x_4613_; 
v_v_4612_ = lean_array_uget_borrowed(v_bs_4607_, v_i_4606_);
lean_inc(v_v_4612_);
v___x_4613_ = l_Lean_Fmt_fmtQuantifierHead(v_v_4612_, v___y_4608_, v___y_4609_);
if (lean_ptr_tag(v___x_4613_) == 0)
{
lean_object* v_a_4614_; lean_object* v_a_4615_; lean_object* v___x_4616_; lean_object* v_bs_x27_4617_; size_t v___x_4618_; size_t v___x_4619_; lean_object* v___x_4620_; 
v_a_4614_ = lean_ctor_get(v___x_4613_, 0);
lean_inc(v_a_4614_);
v_a_4615_ = lean_ctor_get(v___x_4613_, 1);
lean_inc(v_a_4615_);
lean_dec_ref_known(v___x_4613_, 2);
v___x_4616_ = lean_unsigned_to_nat(0u);
v_bs_x27_4617_ = lean_array_uset(v_bs_4607_, v_i_4606_, v___x_4616_);
v___x_4618_ = ((size_t)1ULL);
v___x_4619_ = lean_usize_add(v_i_4606_, v___x_4618_);
v___x_4620_ = lean_array_uset(v_bs_x27_4617_, v_i_4606_, v_a_4614_);
v_i_4606_ = v___x_4619_;
v_bs_4607_ = v___x_4620_;
v___y_4609_ = v_a_4615_;
goto _start;
}
else
{
lean_object* v_a_4622_; lean_object* v_a_4623_; lean_object* v___x_4625_; uint8_t v_isShared_4626_; uint8_t v_isSharedCheck_4630_; 
lean_dec_ref(v_bs_4607_);
v_a_4622_ = lean_ctor_get(v___x_4613_, 0);
v_a_4623_ = lean_ctor_get(v___x_4613_, 1);
v_isSharedCheck_4630_ = !lean_is_exclusive(v___x_4613_);
if (v_isSharedCheck_4630_ == 0)
{
v___x_4625_ = v___x_4613_;
v_isShared_4626_ = v_isSharedCheck_4630_;
goto v_resetjp_4624_;
}
else
{
lean_inc(v_a_4623_);
lean_inc(v_a_4622_);
lean_dec(v___x_4613_);
v___x_4625_ = lean_box(0);
v_isShared_4626_ = v_isSharedCheck_4630_;
goto v_resetjp_4624_;
}
v_resetjp_4624_:
{
lean_object* v___x_4628_; 
if (v_isShared_4626_ == 0)
{
v___x_4628_ = v___x_4625_;
goto v_reusejp_4627_;
}
else
{
lean_object* v_reuseFailAlloc_4629_; 
v_reuseFailAlloc_4629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4629_, 0, v_a_4622_);
lean_ctor_set(v_reuseFailAlloc_4629_, 1, v_a_4623_);
v___x_4628_ = v_reuseFailAlloc_4629_;
goto v_reusejp_4627_;
}
v_reusejp_4627_:
{
return v___x_4628_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0___boxed(lean_object* v_sz_4631_, lean_object* v_i_4632_, lean_object* v_bs_4633_, lean_object* v___y_4634_, lean_object* v___y_4635_){
_start:
{
size_t v_sz_boxed_4636_; size_t v_i_boxed_4637_; lean_object* v_res_4638_; 
v_sz_boxed_4636_ = lean_unbox_usize(v_sz_4631_);
lean_dec(v_sz_4631_);
v_i_boxed_4637_ = lean_unbox_usize(v_i_4632_);
lean_dec(v_i_4632_);
v_res_4638_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(v_sz_boxed_4636_, v_i_boxed_4637_, v_bs_4633_, v___y_4634_, v___y_4635_);
lean_dec_ref(v___y_4634_);
return v_res_4638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifier(lean_object* v_deconstructQuantifier_x3f_4639_, lean_object* v_stx_4640_, lean_object* v_a_4641_, lean_object* v_a_4642_){
_start:
{
lean_object* v_env_4643_; lean_object* v___x_4644_; lean_object* v_quantifiers_4645_; lean_object* v_body_4646_; lean_object* v___x_4648_; uint8_t v_isShared_4649_; uint8_t v_isSharedCheck_4682_; 
v_env_4643_ = lean_ctor_get(v_a_4641_, 0);
v___x_4644_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(v_env_4643_, v_deconstructQuantifier_x3f_4639_, v_stx_4640_);
v_quantifiers_4645_ = lean_ctor_get(v___x_4644_, 0);
v_body_4646_ = lean_ctor_get(v___x_4644_, 1);
v_isSharedCheck_4682_ = !lean_is_exclusive(v___x_4644_);
if (v_isSharedCheck_4682_ == 0)
{
v___x_4648_ = v___x_4644_;
v_isShared_4649_ = v_isSharedCheck_4682_;
goto v_resetjp_4647_;
}
else
{
lean_inc(v_body_4646_);
lean_inc(v_quantifiers_4645_);
lean_dec(v___x_4644_);
v___x_4648_ = lean_box(0);
v_isShared_4649_ = v_isSharedCheck_4682_;
goto v_resetjp_4647_;
}
v_resetjp_4647_:
{
lean_object* v___x_4650_; lean_object* v___x_4651_; uint8_t v___x_4652_; 
v___x_4650_ = lean_array_get_size(v_quantifiers_4645_);
v___x_4651_ = lean_unsigned_to_nat(0u);
v___x_4652_ = lean_nat_dec_eq(v___x_4650_, v___x_4651_);
if (v___x_4652_ == 0)
{
size_t v_sz_4653_; size_t v___x_4654_; lean_object* v___x_4655_; 
lean_del_object(v___x_4648_);
v_sz_4653_ = lean_array_size(v_quantifiers_4645_);
v___x_4654_ = ((size_t)0ULL);
v___x_4655_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(v_sz_4653_, v___x_4654_, v_quantifiers_4645_, v_a_4641_, v_a_4642_);
if (lean_ptr_tag(v___x_4655_) == 0)
{
lean_object* v_a_4656_; lean_object* v_a_4657_; lean_object* v___x_4658_; 
v_a_4656_ = lean_ctor_get(v___x_4655_, 0);
lean_inc(v_a_4656_);
v_a_4657_ = lean_ctor_get(v___x_4655_, 1);
lean_inc(v_a_4657_);
lean_dec_ref_known(v___x_4655_, 2);
v___x_4658_ = l_Lean_Fmt_fmt(v_body_4646_, v_a_4641_, v_a_4657_);
if (lean_ptr_tag(v___x_4658_) == 0)
{
lean_object* v_a_4659_; lean_object* v_a_4660_; lean_object* v___x_4662_; uint8_t v_isShared_4663_; uint8_t v_isSharedCheck_4668_; 
v_a_4659_ = lean_ctor_get(v___x_4658_, 0);
v_a_4660_ = lean_ctor_get(v___x_4658_, 1);
v_isSharedCheck_4668_ = !lean_is_exclusive(v___x_4658_);
if (v_isSharedCheck_4668_ == 0)
{
v___x_4662_ = v___x_4658_;
v_isShared_4663_ = v_isSharedCheck_4668_;
goto v_resetjp_4661_;
}
else
{
lean_inc(v_a_4660_);
lean_inc(v_a_4659_);
lean_dec(v___x_4658_);
v___x_4662_ = lean_box(0);
v_isShared_4663_ = v_isSharedCheck_4668_;
goto v_resetjp_4661_;
}
v_resetjp_4661_:
{
lean_object* v___x_4664_; lean_object* v___x_4666_; 
v___x_4664_ = l_Lean_Fmt_Layouts_quantified(v_a_4656_, v_a_4659_);
if (v_isShared_4663_ == 0)
{
lean_ctor_set(v___x_4662_, 0, v___x_4664_);
v___x_4666_ = v___x_4662_;
goto v_reusejp_4665_;
}
else
{
lean_object* v_reuseFailAlloc_4667_; 
v_reuseFailAlloc_4667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4667_, 0, v___x_4664_);
lean_ctor_set(v_reuseFailAlloc_4667_, 1, v_a_4660_);
v___x_4666_ = v_reuseFailAlloc_4667_;
goto v_reusejp_4665_;
}
v_reusejp_4665_:
{
return v___x_4666_;
}
}
}
else
{
lean_dec(v_a_4656_);
return v___x_4658_;
}
}
else
{
lean_object* v_a_4669_; lean_object* v_a_4670_; lean_object* v___x_4672_; uint8_t v_isShared_4673_; uint8_t v_isSharedCheck_4677_; 
lean_dec(v_body_4646_);
v_a_4669_ = lean_ctor_get(v___x_4655_, 0);
v_a_4670_ = lean_ctor_get(v___x_4655_, 1);
v_isSharedCheck_4677_ = !lean_is_exclusive(v___x_4655_);
if (v_isSharedCheck_4677_ == 0)
{
v___x_4672_ = v___x_4655_;
v_isShared_4673_ = v_isSharedCheck_4677_;
goto v_resetjp_4671_;
}
else
{
lean_inc(v_a_4670_);
lean_inc(v_a_4669_);
lean_dec(v___x_4655_);
v___x_4672_ = lean_box(0);
v_isShared_4673_ = v_isSharedCheck_4677_;
goto v_resetjp_4671_;
}
v_resetjp_4671_:
{
lean_object* v___x_4675_; 
if (v_isShared_4673_ == 0)
{
v___x_4675_ = v___x_4672_;
goto v_reusejp_4674_;
}
else
{
lean_object* v_reuseFailAlloc_4676_; 
v_reuseFailAlloc_4676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4676_, 0, v_a_4669_);
lean_ctor_set(v_reuseFailAlloc_4676_, 1, v_a_4670_);
v___x_4675_ = v_reuseFailAlloc_4676_;
goto v_reusejp_4674_;
}
v_reusejp_4674_:
{
return v___x_4675_;
}
}
}
}
else
{
lean_object* v___x_4678_; lean_object* v___x_4680_; 
lean_dec(v_body_4646_);
lean_dec_ref(v_quantifiers_4645_);
v___x_4678_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_4649_ == 0)
{
lean_ctor_set_tag(v___x_4648_, 1);
lean_ctor_set(v___x_4648_, 1, v_a_4642_);
lean_ctor_set(v___x_4648_, 0, v___x_4678_);
v___x_4680_ = v___x_4648_;
goto v_reusejp_4679_;
}
else
{
lean_object* v_reuseFailAlloc_4681_; 
v_reuseFailAlloc_4681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4681_, 0, v___x_4678_);
lean_ctor_set(v_reuseFailAlloc_4681_, 1, v_a_4642_);
v___x_4680_ = v_reuseFailAlloc_4681_;
goto v_reusejp_4679_;
}
v_reusejp_4679_:
{
return v___x_4680_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifier___boxed(lean_object* v_deconstructQuantifier_x3f_4683_, lean_object* v_stx_4684_, lean_object* v_a_4685_, lean_object* v_a_4686_){
_start:
{
lean_object* v_res_4687_; 
v_res_4687_ = l_Lean_Fmt_fmtQuantifier(v_deconstructQuantifier_x3f_4683_, v_stx_4684_, v_a_4685_, v_a_4686_);
lean_dec_ref(v_a_4685_);
return v_res_4687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAtomic(lean_object* v_a_4688_, lean_object* v_a_4689_, lean_object* v_a_4690_){
_start:
{
uint8_t v___x_4691_; lean_object* v___x_4692_; 
v___x_4691_ = 0;
v___x_4692_ = l_Lean_Fmt_fmtRaw(v___x_4691_, v_a_4688_, v_a_4689_, v_a_4690_);
return v___x_4692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object* v_a_4693_, lean_object* v_a_4694_, lean_object* v_a_4695_){
_start:
{
lean_object* v_res_4696_; 
v_res_4696_ = l_Lean_Fmt_fmtAtomic(v_a_4693_, v_a_4694_, v_a_4695_);
lean_dec_ref(v_a_4694_);
return v_res_4696_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(lean_object* v_ctx_4697_, lean_object* v_choiceStx_4698_){
_start:
{
uint8_t v___x_4699_; lean_object* v___x_4700_; 
v___x_4699_ = 0;
v___x_4700_ = l_Lean_Syntax_getRange_x3f(v_choiceStx_4698_, v___x_4699_);
if (!lean_is_scalar(v___x_4700_))
{
lean_object* v_val_4702_; lean_object* v_resolveChoiceNode_4703_; lean_object* v___x_4704_; 
v_val_4702_ = lean_ctor_get(v___x_4700_, 0);
lean_inc(v_val_4702_);
lean_dec_ref_known(v___x_4700_, 1);
v_resolveChoiceNode_4703_ = lean_ctor_get(v_ctx_4697_, 2);
lean_inc_ref(v_resolveChoiceNode_4703_);
lean_dec_ref(v_ctx_4697_);
v___x_4704_ = lean_apply_1(v_resolveChoiceNode_4703_, v_val_4702_);
if (!lean_is_scalar(v___x_4704_))
{
lean_object* v_val_4706_; lean_object* v___x_4708_; uint8_t v_isShared_4709_; uint8_t v_isSharedCheck_4724_; 
v_val_4706_ = lean_ctor_get(v___x_4704_, 0);
v_isSharedCheck_4724_ = !lean_is_exclusive(v___x_4704_);
if (v_isSharedCheck_4724_ == 0)
{
v___x_4708_ = v___x_4704_;
v_isShared_4709_ = v_isSharedCheck_4724_;
goto v_resetjp_4707_;
}
else
{
lean_inc(v_val_4706_);
lean_dec(v___x_4704_);
v___x_4708_ = lean_box(0);
v_isShared_4709_ = v_isSharedCheck_4724_;
goto v_resetjp_4707_;
}
v_resetjp_4707_:
{
lean_object* v_stx_4710_; lean_object* v_chosenAltIdx_4711_; lean_object* v___x_4712_; lean_object* v___x_4713_; uint8_t v___x_4714_; 
v_stx_4710_ = lean_ctor_get(v_val_4706_, 0);
lean_inc(v_stx_4710_);
v_chosenAltIdx_4711_ = lean_ctor_get(v_val_4706_, 1);
lean_inc(v_chosenAltIdx_4711_);
lean_dec(v_val_4706_);
v___x_4712_ = l_Lean_Syntax_getNumArgs(v_stx_4710_);
lean_dec(v_stx_4710_);
v___x_4713_ = l_Lean_Syntax_getNumArgs(v_choiceStx_4698_);
v___x_4714_ = lean_nat_dec_eq(v___x_4712_, v___x_4713_);
lean_dec(v___x_4713_);
lean_dec(v___x_4712_);
if (v___x_4714_ == 0)
{
lean_object* v___x_4715_; 
lean_dec(v_chosenAltIdx_4711_);
lean_del_object(v___x_4708_);
v___x_4715_ = lean_box(0);
return v___x_4715_;
}
else
{
lean_object* v___x_4716_; lean_object* v___x_4717_; uint8_t v___x_4718_; 
v___x_4716_ = l_Lean_Syntax_getArgs(v_choiceStx_4698_);
v___x_4717_ = lean_array_get_size(v___x_4716_);
v___x_4718_ = lean_nat_dec_lt(v_chosenAltIdx_4711_, v___x_4717_);
if (v___x_4718_ == 0)
{
lean_object* v___x_4719_; 
lean_dec_ref(v___x_4716_);
lean_dec(v_chosenAltIdx_4711_);
lean_del_object(v___x_4708_);
v___x_4719_ = lean_box(0);
return v___x_4719_;
}
else
{
lean_object* v___x_4720_; lean_object* v___x_4722_; 
v___x_4720_ = lean_array_fget(v___x_4716_, v_chosenAltIdx_4711_);
lean_dec(v_chosenAltIdx_4711_);
lean_dec_ref(v___x_4716_);
if (v_isShared_4709_ == 0)
{
lean_ctor_set(v___x_4708_, 0, v___x_4720_);
v___x_4722_ = v___x_4708_;
goto v_reusejp_4721_;
}
else
{
lean_object* v_reuseFailAlloc_4723_; 
v_reuseFailAlloc_4723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4723_, 0, v___x_4720_);
v___x_4722_ = v_reuseFailAlloc_4723_;
goto v_reusejp_4721_;
}
v_reusejp_4721_:
{
return v___x_4722_;
}
}
}
}
}
else
{
lean_object* v___x_4705_; 
v___x_4705_ = lean_box(0);
return v___x_4705_;
}
}
else
{
lean_object* v___x_4701_; 
lean_dec_ref(v_ctx_4697_);
v___x_4701_ = lean_box(0);
return v___x_4701_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f___boxed(lean_object* v_ctx_4725_, lean_object* v_choiceStx_4726_){
_start:
{
lean_object* v_res_4727_; 
v_res_4727_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(v_ctx_4725_, v_choiceStx_4726_);
lean_dec(v_choiceStx_4726_);
return v_res_4727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_resolveChoiceNodes(lean_object* v_ctx_4728_, lean_object* v_x_4729_){
_start:
{
if (lean_obj_tag(v_x_4729_) == 1)
{
lean_object* v_info_4730_; lean_object* v_kind_4731_; lean_object* v_args_4732_; lean_object* v___x_4733_; uint8_t v___x_4734_; 
v_info_4730_ = lean_ctor_get(v_x_4729_, 0);
lean_inc(v_info_4730_);
v_kind_4731_ = lean_ctor_get(v_x_4729_, 1);
lean_inc(v_kind_4731_);
v_args_4732_ = lean_ctor_get(v_x_4729_, 2);
lean_inc_ref(v_args_4732_);
v___x_4733_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_4734_ = lean_name_eq(v_kind_4731_, v___x_4733_);
if (v___x_4734_ == 0)
{
lean_object* v___x_4736_; uint8_t v_isShared_4737_; uint8_t v_isSharedCheck_4744_; 
v_isSharedCheck_4744_ = !lean_is_exclusive(v_x_4729_);
if (v_isSharedCheck_4744_ == 0)
{
lean_object* v_unused_4745_; lean_object* v_unused_4746_; lean_object* v_unused_4747_; 
v_unused_4745_ = lean_ctor_get(v_x_4729_, 2);
lean_dec(v_unused_4745_);
v_unused_4746_ = lean_ctor_get(v_x_4729_, 1);
lean_dec(v_unused_4746_);
v_unused_4747_ = lean_ctor_get(v_x_4729_, 0);
lean_dec(v_unused_4747_);
v___x_4736_ = v_x_4729_;
v_isShared_4737_ = v_isSharedCheck_4744_;
goto v_resetjp_4735_;
}
else
{
lean_dec(v_x_4729_);
v___x_4736_ = lean_box(0);
v_isShared_4737_ = v_isSharedCheck_4744_;
goto v_resetjp_4735_;
}
v_resetjp_4735_:
{
size_t v_sz_4738_; size_t v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4742_; 
v_sz_4738_ = lean_array_size(v_args_4732_);
v___x_4739_ = ((size_t)0ULL);
v___x_4740_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4728_, v_sz_4738_, v___x_4739_, v_args_4732_);
if (v_isShared_4737_ == 0)
{
lean_ctor_set(v___x_4736_, 2, v___x_4740_);
v___x_4742_ = v___x_4736_;
goto v_reusejp_4741_;
}
else
{
lean_object* v_reuseFailAlloc_4743_; 
v_reuseFailAlloc_4743_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4743_, 0, v_info_4730_);
lean_ctor_set(v_reuseFailAlloc_4743_, 1, v_kind_4731_);
lean_ctor_set(v_reuseFailAlloc_4743_, 2, v___x_4740_);
v___x_4742_ = v_reuseFailAlloc_4743_;
goto v_reusejp_4741_;
}
v_reusejp_4741_:
{
return v___x_4742_;
}
}
}
else
{
lean_object* v___x_4748_; lean_object* v___x_4750_; uint8_t v_isShared_4751_; uint8_t v_isSharedCheck_4760_; 
lean_inc_ref(v_ctx_4728_);
v___x_4748_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(v_ctx_4728_, v_x_4729_);
v_isSharedCheck_4760_ = !lean_is_exclusive(v_x_4729_);
if (v_isSharedCheck_4760_ == 0)
{
lean_object* v_unused_4761_; lean_object* v_unused_4762_; lean_object* v_unused_4763_; 
v_unused_4761_ = lean_ctor_get(v_x_4729_, 2);
lean_dec(v_unused_4761_);
v_unused_4762_ = lean_ctor_get(v_x_4729_, 1);
lean_dec(v_unused_4762_);
v_unused_4763_ = lean_ctor_get(v_x_4729_, 0);
lean_dec(v_unused_4763_);
v___x_4750_ = v_x_4729_;
v_isShared_4751_ = v_isSharedCheck_4760_;
goto v_resetjp_4749_;
}
else
{
lean_dec(v_x_4729_);
v___x_4750_ = lean_box(0);
v_isShared_4751_ = v_isSharedCheck_4760_;
goto v_resetjp_4749_;
}
v_resetjp_4749_:
{
if (!lean_is_scalar(v___x_4748_))
{
lean_object* v_val_4758_; 
lean_del_object(v___x_4750_);
lean_dec_ref(v_args_4732_);
lean_dec(v_kind_4731_);
lean_dec(v_info_4730_);
v_val_4758_ = lean_ctor_get(v___x_4748_, 0);
lean_inc(v_val_4758_);
lean_dec_ref_known(v___x_4748_, 1);
v_x_4729_ = v_val_4758_;
goto _start;
}
else
{
size_t v_sz_4752_; size_t v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4756_; 
v_sz_4752_ = lean_array_size(v_args_4732_);
v___x_4753_ = ((size_t)0ULL);
v___x_4754_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4728_, v_sz_4752_, v___x_4753_, v_args_4732_);
if (v_isShared_4751_ == 0)
{
lean_ctor_set(v___x_4750_, 2, v___x_4754_);
v___x_4756_ = v___x_4750_;
goto v_reusejp_4755_;
}
else
{
lean_object* v_reuseFailAlloc_4757_; 
v_reuseFailAlloc_4757_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4757_, 0, v_info_4730_);
lean_ctor_set(v_reuseFailAlloc_4757_, 1, v_kind_4731_);
lean_ctor_set(v_reuseFailAlloc_4757_, 2, v___x_4754_);
v___x_4756_ = v_reuseFailAlloc_4757_;
goto v_reusejp_4755_;
}
v_reusejp_4755_:
{
return v___x_4756_;
}
}
}
}
}
else
{
lean_dec_ref(v_ctx_4728_);
return v_x_4729_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(lean_object* v_ctx_4764_, size_t v_sz_4765_, size_t v_i_4766_, lean_object* v_bs_4767_){
_start:
{
uint8_t v___x_4768_; 
v___x_4768_ = lean_usize_dec_lt(v_i_4766_, v_sz_4765_);
if (v___x_4768_ == 0)
{
lean_dec_ref(v_ctx_4764_);
return v_bs_4767_;
}
else
{
lean_object* v_v_4769_; lean_object* v___x_4770_; lean_object* v_bs_x27_4771_; lean_object* v___x_4772_; size_t v___x_4773_; size_t v___x_4774_; lean_object* v___x_4775_; 
v_v_4769_ = lean_array_uget(v_bs_4767_, v_i_4766_);
v___x_4770_ = lean_unsigned_to_nat(0u);
v_bs_x27_4771_ = lean_array_uset(v_bs_4767_, v_i_4766_, v___x_4770_);
lean_inc_ref(v_ctx_4764_);
v___x_4772_ = l_Lean_Fmt_resolveChoiceNodes(v_ctx_4764_, v_v_4769_);
v___x_4773_ = ((size_t)1ULL);
v___x_4774_ = lean_usize_add(v_i_4766_, v___x_4773_);
v___x_4775_ = lean_array_uset(v_bs_x27_4771_, v_i_4766_, v___x_4772_);
v_i_4766_ = v___x_4774_;
v_bs_4767_ = v___x_4775_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0___boxed(lean_object* v_ctx_4777_, lean_object* v_sz_4778_, lean_object* v_i_4779_, lean_object* v_bs_4780_){
_start:
{
size_t v_sz_boxed_4781_; size_t v_i_boxed_4782_; lean_object* v_res_4783_; 
v_sz_boxed_4781_ = lean_unbox_usize(v_sz_4778_);
lean_dec(v_sz_4778_);
v_i_boxed_4782_ = lean_unbox_usize(v_i_4779_);
lean_dec(v_i_4779_);
v_res_4783_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4777_, v_sz_boxed_4781_, v_i_boxed_4782_, v_bs_4780_);
return v_res_4783_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3(void){
_start:
{
lean_object* v___x_4790_; lean_object* v___x_4791_; lean_object* v___x_4792_; 
v___x_4790_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode___boxed), 3, 0);
v___x_4791_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2));
v___x_4792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4792_, 0, v___x_4791_);
lean_ctor_set(v___x_4792_, 1, v___x_4790_);
return v___x_4792_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4(void){
_start:
{
lean_object* v___x_4793_; lean_object* v___x_4794_; 
v___x_4793_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3);
v___x_4794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4794_, 0, v___x_4793_);
return v___x_4794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(lean_object* v_kind_4795_){
_start:
{
lean_object* v___x_4796_; uint8_t v___x_4797_; 
v___x_4796_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_4797_ = lean_name_eq(v_kind_4795_, v___x_4796_);
if (v___x_4797_ == 0)
{
lean_object* v___x_4798_; 
v___x_4798_ = lean_box(0);
return v___x_4798_;
}
else
{
lean_object* v___x_4799_; 
v___x_4799_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4);
return v___x_4799_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___boxed(lean_object* v_kind_4800_){
_start:
{
lean_object* v_res_4801_; 
v_res_4801_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(v_kind_4800_);
lean_dec(v_kind_4800_);
return v_res_4801_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider(lean_object* v_x_4802_, lean_object* v_x_4803_, lean_object* v_kind_4804_){
_start:
{
lean_object* v___x_4805_; 
v___x_4805_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(v_kind_4804_);
return v___x_4805_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___boxed(lean_object* v_x_4806_, lean_object* v_x_4807_, lean_object* v_kind_4808_){
_start:
{
lean_object* v_res_4809_; 
v_res_4809_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider(v_x_4806_, v_x_4807_, v_kind_4808_);
lean_dec(v_kind_4808_);
lean_dec_ref(v_x_4807_);
lean_dec_ref(v_x_4806_);
return v_res_4809_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(lean_object* v_x_4815_){
_start:
{
if (lean_obj_tag(v_x_4815_) == 1)
{
lean_object* v_pre_4816_; lean_object* v_str_4817_; lean_object* v___x_4818_; uint8_t v___x_4819_; 
v_pre_4816_ = lean_ctor_get(v_x_4815_, 0);
v_str_4817_ = lean_ctor_get(v_x_4815_, 1);
v___x_4818_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__0));
v___x_4819_ = lean_string_dec_eq(v_str_4817_, v___x_4818_);
if (v___x_4819_ == 0)
{
lean_object* v___x_4820_; uint8_t v___x_4821_; 
v___x_4820_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__1));
v___x_4821_ = lean_string_dec_eq(v_str_4817_, v___x_4820_);
if (v___x_4821_ == 0)
{
lean_object* v___x_4822_; uint8_t v___x_4823_; 
v___x_4822_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__2));
v___x_4823_ = lean_string_dec_eq(v_str_4817_, v___x_4822_);
if (v___x_4823_ == 0)
{
lean_object* v___x_4824_; uint8_t v___x_4825_; 
v___x_4824_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__3));
v___x_4825_ = lean_string_dec_eq(v_str_4817_, v___x_4824_);
if (v___x_4825_ == 0)
{
lean_object* v___x_4826_; uint8_t v___x_4827_; 
v___x_4826_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__4));
v___x_4827_ = lean_string_dec_eq(v_str_4817_, v___x_4826_);
if (v___x_4827_ == 0)
{
return v___x_4827_;
}
else
{
if (lean_obj_tag(v_pre_4816_) == 0)
{
return v___x_4827_;
}
else
{
return v___x_4825_;
}
}
}
else
{
return v___x_4825_;
}
}
else
{
return v___x_4823_;
}
}
else
{
return v___x_4821_;
}
}
else
{
return v___x_4819_;
}
}
else
{
uint8_t v___x_4828_; 
v___x_4828_ = 0;
return v___x_4828_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___boxed(lean_object* v_x_4829_){
_start:
{
uint8_t v_res_4830_; lean_object* v_r_4831_; 
v_res_4830_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(v_x_4829_);
lean_dec(v_x_4829_);
v_r_4831_ = lean_box(v_res_4830_);
return v_r_4831_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2(void){
_start:
{
lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; 
v___x_4837_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtAtomic___boxed), 3, 0);
v___x_4838_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1));
v___x_4839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4839_, 0, v___x_4838_);
lean_ctor_set(v___x_4839_, 1, v___x_4837_);
return v___x_4839_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3(void){
_start:
{
lean_object* v___x_4840_; lean_object* v___x_4841_; 
v___x_4840_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2);
v___x_4841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4841_, 0, v___x_4840_);
return v___x_4841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(lean_object* v_kind_4842_){
_start:
{
uint8_t v___x_4843_; 
v___x_4843_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(v_kind_4842_);
if (v___x_4843_ == 0)
{
lean_object* v___x_4844_; 
v___x_4844_ = lean_box(0);
return v___x_4844_;
}
else
{
lean_object* v___x_4845_; 
v___x_4845_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3);
return v___x_4845_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___boxed(lean_object* v_kind_4846_){
_start:
{
lean_object* v_res_4847_; 
v_res_4847_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(v_kind_4846_);
lean_dec(v_kind_4846_);
return v_res_4847_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider(lean_object* v_x_4848_, lean_object* v_x_4849_, lean_object* v_kind_4850_){
_start:
{
lean_object* v___x_4851_; 
v___x_4851_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(v_kind_4850_);
return v___x_4851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___boxed(lean_object* v_x_4852_, lean_object* v_x_4853_, lean_object* v_kind_4854_){
_start:
{
lean_object* v_res_4855_; 
v_res_4855_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider(v_x_4852_, v_x_4853_, v_kind_4854_);
lean_dec(v_kind_4854_);
lean_dec_ref(v_x_4853_);
lean_dec_ref(v_x_4852_);
return v_res_4855_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4(void){
_start:
{
lean_object* v___x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; 
v___x_4866_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPostfixOperator___boxed), 3, 0);
v___x_4867_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3));
v___x_4868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4868_, 0, v___x_4867_);
lean_ctor_set(v___x_4868_, 1, v___x_4866_);
return v___x_4868_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5(void){
_start:
{
lean_object* v___x_4869_; lean_object* v___x_4870_; 
v___x_4869_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4);
v___x_4870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4870_, 0, v___x_4869_);
return v___x_4870_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8(void){
_start:
{
lean_object* v___x_4876_; lean_object* v___x_4877_; lean_object* v___x_4878_; 
v___x_4876_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPrefixOperator___boxed), 3, 0);
v___x_4877_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7));
v___x_4878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4878_, 0, v___x_4877_);
lean_ctor_set(v___x_4878_, 1, v___x_4876_);
return v___x_4878_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9(void){
_start:
{
lean_object* v___x_4879_; lean_object* v___x_4880_; 
v___x_4879_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8);
v___x_4880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4880_, 0, v___x_4879_);
return v___x_4880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider(lean_object* v_env_4881_, lean_object* v_opts_4882_, lean_object* v_kind_4883_){
_start:
{
lean_object* v___x_4884_; 
v___x_4884_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_4881_, v_opts_4882_, v_kind_4883_);
if (lean_obj_tag(v___x_4884_) == 1)
{
lean_object* v_val_4885_; lean_object* v___x_4887_; uint8_t v_isShared_4888_; uint8_t v_isSharedCheck_4895_; 
v_val_4885_ = lean_ctor_get(v___x_4884_, 0);
v_isSharedCheck_4895_ = !lean_is_exclusive(v___x_4884_);
if (v_isSharedCheck_4895_ == 0)
{
v___x_4887_ = v___x_4884_;
v_isShared_4888_ = v_isSharedCheck_4895_;
goto v_resetjp_4886_;
}
else
{
lean_inc(v_val_4885_);
lean_dec(v___x_4884_);
v___x_4887_ = lean_box(0);
v_isShared_4888_ = v_isSharedCheck_4895_;
goto v_resetjp_4886_;
}
v_resetjp_4886_:
{
lean_object* v___x_4889_; lean_object* v___x_4890_; lean_object* v___x_4891_; lean_object* v___x_4893_; 
v___x_4889_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1));
v___x_4890_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtInfixOperator___boxed), 4, 1);
lean_closure_set(v___x_4890_, 0, v_val_4885_);
v___x_4891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4891_, 0, v___x_4889_);
lean_ctor_set(v___x_4891_, 1, v___x_4890_);
if (v_isShared_4888_ == 0)
{
lean_ctor_set(v___x_4887_, 0, v___x_4891_);
v___x_4893_ = v___x_4887_;
goto v_reusejp_4892_;
}
else
{
lean_object* v_reuseFailAlloc_4894_; 
v_reuseFailAlloc_4894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4894_, 0, v___x_4891_);
v___x_4893_ = v_reuseFailAlloc_4894_;
goto v_reusejp_4892_;
}
v_reusejp_4892_:
{
return v___x_4893_;
}
}
}
else
{
uint8_t v___x_4896_; 
lean_dec(v___x_4884_);
v___x_4896_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(v_env_4881_, v_opts_4882_, v_kind_4883_);
if (v___x_4896_ == 0)
{
uint8_t v___x_4897_; 
v___x_4897_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(v_env_4881_, v_opts_4882_, v_kind_4883_);
if (v___x_4897_ == 0)
{
lean_object* v___x_4898_; 
v___x_4898_ = lean_box(0);
return v___x_4898_;
}
else
{
lean_object* v___x_4899_; 
v___x_4899_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5);
return v___x_4899_;
}
}
else
{
lean_object* v___x_4900_; 
v___x_4900_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9);
return v___x_4900_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___boxed(lean_object* v_env_4901_, lean_object* v_opts_4902_, lean_object* v_kind_4903_){
_start:
{
lean_object* v_res_4904_; 
v_res_4904_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider(v_env_4901_, v_opts_4902_, v_kind_4903_);
lean_dec(v_kind_4903_);
lean_dec_ref(v_opts_4902_);
lean_dec_ref(v_env_4901_);
return v_res_4904_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider(lean_object* v_env_4905_, lean_object* v_opts_4906_, lean_object* v_kind_4907_){
_start:
{
uint8_t v___x_4908_; 
v___x_4908_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(v_env_4905_, v_opts_4906_, v_kind_4907_);
if (v___x_4908_ == 0)
{
lean_object* v___x_4909_; 
v___x_4909_ = lean_box(0);
return v___x_4909_;
}
else
{
lean_object* v___x_4910_; 
v___x_4910_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3);
return v___x_4910_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider___boxed(lean_object* v_env_4911_, lean_object* v_opts_4912_, lean_object* v_kind_4913_){
_start:
{
lean_object* v_res_4914_; 
v_res_4914_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider(v_env_4911_, v_opts_4912_, v_kind_4913_);
lean_dec(v_kind_4913_);
lean_dec_ref(v_opts_4912_);
lean_dec_ref(v_env_4911_);
return v_res_4914_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(lean_object* v_x_4915_, lean_object* v_x_4916_){
_start:
{
if (!lean_is_scalar(v_x_4915_))
{
if (!lean_is_scalar(v_x_4916_))
{
lean_object* v_val_4920_; lean_object* v_val_4921_; uint8_t v___x_4922_; 
v_val_4920_ = lean_ctor_get(v_x_4915_, 0);
v_val_4921_ = lean_ctor_get(v_x_4916_, 0);
v___x_4922_ = lean_nat_dec_eq(v_val_4920_, v_val_4921_);
return v___x_4922_;
}
else
{
uint8_t v___x_4919_; 
v___x_4919_ = 0;
return v___x_4919_;
}
}
else
{
if (!lean_is_scalar(v_x_4916_))
{
uint8_t v___x_4918_; 
v___x_4918_ = 0;
return v___x_4918_;
}
else
{
uint8_t v___x_4917_; 
v___x_4917_ = 1;
return v___x_4917_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0___boxed(lean_object* v_x_4923_, lean_object* v_x_4924_){
_start:
{
uint8_t v_res_4925_; lean_object* v_r_4926_; 
v_res_4925_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(v_x_4923_, v_x_4924_);
lean_dec(v_x_4924_);
lean_dec(v_x_4923_);
v_r_4926_ = lean_box(v_res_4925_);
return v_r_4926_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1(lean_object* v_lineInfos_4927_, lean_object* v___f_4928_, lean_object* v___f_4929_, lean_object* v_pos_4930_){
_start:
{
lean_object* v___x_4931_; 
v___x_4931_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_4927_, v_pos_4930_, v___f_4928_, v___f_4929_);
if (!lean_is_scalar(v___x_4931_))
{
lean_object* v_val_4933_; lean_object* v___x_4935_; uint8_t v_isShared_4936_; uint8_t v_isSharedCheck_4941_; 
v_val_4933_ = lean_ctor_get(v___x_4931_, 0);
v_isSharedCheck_4941_ = !lean_is_exclusive(v___x_4931_);
if (v_isSharedCheck_4941_ == 0)
{
v___x_4935_ = v___x_4931_;
v_isShared_4936_ = v_isSharedCheck_4941_;
goto v_resetjp_4934_;
}
else
{
lean_inc(v_val_4933_);
lean_dec(v___x_4931_);
v___x_4935_ = lean_box(0);
v_isShared_4936_ = v_isSharedCheck_4941_;
goto v_resetjp_4934_;
}
v_resetjp_4934_:
{
lean_object* v_fst_4937_; lean_object* v___x_4939_; 
v_fst_4937_ = lean_ctor_get(v_val_4933_, 0);
lean_inc(v_fst_4937_);
lean_dec(v_val_4933_);
if (v_isShared_4936_ == 0)
{
lean_ctor_set(v___x_4935_, 0, v_fst_4937_);
v___x_4939_ = v___x_4935_;
goto v_reusejp_4938_;
}
else
{
lean_object* v_reuseFailAlloc_4940_; 
v_reuseFailAlloc_4940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4940_, 0, v_fst_4937_);
v___x_4939_ = v_reuseFailAlloc_4940_;
goto v_reusejp_4938_;
}
v_reusejp_4938_:
{
return v___x_4939_;
}
}
}
else
{
lean_object* v___x_4932_; 
v___x_4932_ = lean_box(0);
return v___x_4932_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1___boxed(lean_object* v_lineInfos_4942_, lean_object* v___f_4943_, lean_object* v___f_4944_, lean_object* v_pos_4945_){
_start:
{
lean_object* v_res_4946_; 
v_res_4946_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1(v_lineInfos_4942_, v___f_4943_, v___f_4944_, v_pos_4945_);
lean_dec_ref(v_lineInfos_4942_);
return v_res_4946_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(lean_object* v_lineInfos_4947_, lean_object* v_a_4948_, lean_object* v_b_4949_){
_start:
{
lean_object* v___f_4950_; lean_object* v___f_4951_; lean_object* v___x_4952_; lean_object* v___x_4953_; uint8_t v___x_4954_; 
v___f_4950_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_4951_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_4952_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1(v_lineInfos_4947_, v___f_4950_, v___f_4951_, v_a_4948_);
v___x_4953_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1(v_lineInfos_4947_, v___f_4950_, v___f_4951_, v_b_4949_);
v___x_4954_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(v___x_4952_, v___x_4953_);
lean_dec(v___x_4953_);
lean_dec(v___x_4952_);
return v___x_4954_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___boxed(lean_object* v_lineInfos_4955_, lean_object* v_a_4956_, lean_object* v_b_4957_){
_start:
{
uint8_t v_res_4958_; lean_object* v_r_4959_; 
v_res_4958_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_4955_, v_a_4956_, v_b_4957_);
lean_dec_ref(v_lineInfos_4955_);
v_r_4959_ = lean_box(v_res_4958_);
return v_r_4959_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(lean_object* v_val_4960_, uint8_t v_opOnLhsLine_4961_, lean_object* v_val_4962_, uint8_t v_opOnRhsLine_4963_, lean_object* v___x_4964_, lean_object* v___x_4965_, lean_object* v_as_4966_, size_t v_sz_4967_, size_t v_i_4968_, lean_object* v_b_4969_){
_start:
{
lean_object* v_a_4971_; uint8_t v___x_4975_; 
v___x_4975_ = lean_usize_dec_lt(v_i_4968_, v_sz_4967_);
if (v___x_4975_ == 0)
{
lean_dec_ref(v_val_4962_);
lean_dec_ref(v_val_4960_);
return v_b_4969_;
}
else
{
lean_object* v_a_4976_; uint8_t v_kind_4977_; uint8_t v_placement_4978_; lean_object* v_originalTokenRange_4979_; lean_object* v_originalWhitespaceRange_4980_; uint8_t v_originalWhitespaceKind_4981_; lean_object* v_content_4982_; uint8_t v_emptyLineBefore_4983_; uint8_t v___y_4990_; 
v_a_4976_ = lean_array_uget_borrowed(v_as_4966_, v_i_4968_);
v_kind_4977_ = lean_ctor_get_uint8(v_a_4976_, sizeof(void*)*3);
v_placement_4978_ = lean_ctor_get_uint8(v_a_4976_, sizeof(void*)*3 + 1);
v_originalTokenRange_4979_ = lean_ctor_get(v_a_4976_, 0);
v_originalWhitespaceRange_4980_ = lean_ctor_get(v_a_4976_, 1);
v_originalWhitespaceKind_4981_ = lean_ctor_get_uint8(v_a_4976_, sizeof(void*)*3 + 2);
v_content_4982_ = lean_ctor_get(v_a_4976_, 2);
v_emptyLineBefore_4983_ = lean_ctor_get_uint8(v_a_4976_, sizeof(void*)*3 + 3);
if (v_placement_4978_ == 0)
{
lean_object* v___x_4993_; uint8_t v___x_4994_; 
v___x_4993_ = lean_unsigned_to_nat(3u);
v___x_4994_ = lean_nat_dec_eq(v___x_4964_, v___x_4993_);
v___y_4990_ = v___x_4994_;
goto v___jp_4989_;
}
else
{
lean_object* v___x_4995_; uint8_t v___x_4996_; 
v___x_4995_ = lean_unsigned_to_nat(0u);
v___x_4996_ = lean_nat_dec_eq(v___x_4965_, v___x_4995_);
v___y_4990_ = v___x_4996_;
goto v___jp_4989_;
}
v___jp_4984_:
{
uint8_t v___x_4985_; lean_object* v___x_4986_; lean_object* v___x_4987_; lean_object* v___x_4988_; 
v___x_4985_ = 1;
lean_inc_ref(v_content_4982_);
lean_inc_ref(v_originalWhitespaceRange_4980_);
lean_inc_ref(v_originalTokenRange_4979_);
v___x_4986_ = lean_alloc_ctor(0, 3, 4);
lean_ctor_set(v___x_4986_, 0, v_originalTokenRange_4979_);
lean_ctor_set(v___x_4986_, 1, v_originalWhitespaceRange_4980_);
lean_ctor_set(v___x_4986_, 2, v_content_4982_);
lean_ctor_set_uint8(v___x_4986_, sizeof(void*)*3, v_kind_4977_);
lean_ctor_set_uint8(v___x_4986_, sizeof(void*)*3 + 1, v___x_4985_);
lean_ctor_set_uint8(v___x_4986_, sizeof(void*)*3 + 2, v_originalWhitespaceKind_4981_);
lean_ctor_set_uint8(v___x_4986_, sizeof(void*)*3 + 3, v_emptyLineBefore_4983_);
lean_inc_ref(v_val_4960_);
v___x_4987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4987_, 0, v___x_4986_);
lean_ctor_set(v___x_4987_, 1, v_val_4960_);
v___x_4988_ = lean_array_push(v_b_4969_, v___x_4987_);
v_a_4971_ = v___x_4988_;
goto v___jp_4970_;
}
v___jp_4989_:
{
if (v___y_4990_ == 0)
{
goto v___jp_4984_;
}
else
{
if (v_opOnRhsLine_4963_ == 0)
{
if (v_opOnLhsLine_4961_ == 0)
{
goto v___jp_4984_;
}
else
{
lean_object* v___x_4991_; lean_object* v___x_4992_; 
lean_inc_ref(v_val_4962_);
lean_inc(v_a_4976_);
v___x_4991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4991_, 0, v_a_4976_);
lean_ctor_set(v___x_4991_, 1, v_val_4962_);
v___x_4992_ = lean_array_push(v_b_4969_, v___x_4991_);
v_a_4971_ = v___x_4992_;
goto v___jp_4970_;
}
}
else
{
v_a_4971_ = v_b_4969_;
goto v___jp_4970_;
}
}
}
}
v___jp_4970_:
{
size_t v___x_4972_; size_t v___x_4973_; 
v___x_4972_ = ((size_t)1ULL);
v___x_4973_ = lean_usize_add(v_i_4968_, v___x_4972_);
v_i_4968_ = v___x_4973_;
v_b_4969_ = v_a_4971_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0___boxed(lean_object* v_val_4997_, lean_object* v_opOnLhsLine_4998_, lean_object* v_val_4999_, lean_object* v_opOnRhsLine_5000_, lean_object* v___x_5001_, lean_object* v___x_5002_, lean_object* v_as_5003_, lean_object* v_sz_5004_, lean_object* v_i_5005_, lean_object* v_b_5006_){
_start:
{
uint8_t v_opOnLhsLine_boxed_5007_; uint8_t v_opOnRhsLine_boxed_5008_; size_t v_sz_boxed_5009_; size_t v_i_boxed_5010_; lean_object* v_res_5011_; 
v_opOnLhsLine_boxed_5007_ = lean_unbox(v_opOnLhsLine_4998_);
v_opOnRhsLine_boxed_5008_ = lean_unbox(v_opOnRhsLine_5000_);
v_sz_boxed_5009_ = lean_unbox_usize(v_sz_5004_);
lean_dec(v_sz_5004_);
v_i_boxed_5010_ = lean_unbox_usize(v_i_5005_);
lean_dec(v_i_5005_);
v_res_5011_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(v_val_4997_, v_opOnLhsLine_boxed_5007_, v_val_4999_, v_opOnRhsLine_boxed_5008_, v___x_5001_, v___x_5002_, v_as_5003_, v_sz_boxed_5009_, v_i_boxed_5010_, v_b_5006_);
lean_dec_ref(v_as_5003_);
lean_dec(v___x_5002_);
lean_dec(v___x_5001_);
return v_res_5011_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector(lean_object* v_ctx_5014_, lean_object* v_stx_5015_){
_start:
{
lean_object* v___x_5018_; lean_object* v___x_5019_; uint8_t v___x_5020_; 
v___x_5018_ = l_Lean_Syntax_getNumArgs(v_stx_5015_);
v___x_5019_ = lean_unsigned_to_nat(3u);
v___x_5020_ = lean_nat_dec_eq(v___x_5018_, v___x_5019_);
if (v___x_5020_ == 0)
{
lean_object* v___x_5021_; 
lean_dec(v___x_5018_);
lean_dec(v_stx_5015_);
v___x_5021_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5021_;
}
else
{
lean_object* v___x_5022_; lean_object* v___x_5023_; uint8_t v___x_5024_; 
v___x_5022_ = lean_unsigned_to_nat(1u);
v___x_5023_ = l_Lean_Syntax_getArg(v_stx_5015_, v___x_5022_);
v___x_5024_ = l_Lean_Syntax_isAtom(v___x_5023_);
if (v___x_5024_ == 0)
{
lean_object* v___x_5025_; 
lean_dec(v___x_5023_);
lean_dec(v___x_5018_);
lean_dec(v_stx_5015_);
v___x_5025_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5025_;
}
else
{
lean_object* v_env_5026_; lean_object* v_opts_5027_; lean_object* v_lineInfos_5028_; lean_object* v___x_5029_; lean_object* v___x_5030_; lean_object* v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; 
v_env_5026_ = lean_ctor_get(v_ctx_5014_, 0);
v_opts_5027_ = lean_ctor_get(v_ctx_5014_, 1);
v_lineInfos_5028_ = lean_ctor_get(v_ctx_5014_, 2);
v___x_5029_ = lean_unsigned_to_nat(0u);
v___x_5030_ = l_Lean_Syntax_getArg(v_stx_5015_, v___x_5029_);
v___x_5031_ = lean_unsigned_to_nat(2u);
v___x_5032_ = l_Lean_Syntax_getArg(v_stx_5015_, v___x_5031_);
v___x_5033_ = l_Lean_Syntax_getKind(v_stx_5015_);
v___x_5034_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_5026_, v_opts_5027_, v___x_5033_);
lean_dec(v___x_5033_);
if (!lean_is_scalar(v___x_5034_))
{
lean_object* v_comments_5036_; lean_object* v___x_5037_; uint8_t v___x_5038_; 
lean_dec_ref_known(v___x_5034_, 1);
v_comments_5036_ = l_Lean_Fmt_CommentCollector_Context_trailingComments(v_ctx_5014_, v___x_5023_);
v___x_5037_ = lean_array_get_size(v_comments_5036_);
v___x_5038_ = lean_nat_dec_eq(v___x_5037_, v___x_5029_);
if (v___x_5038_ == 0)
{
lean_object* v___x_5039_; lean_object* v___x_5040_; 
v___x_5039_ = l_Lean_Syntax_getTailInfo(v___x_5030_);
lean_dec(v___x_5030_);
v___x_5040_ = l_Lean_SourceInfo_getRange_x3f(v___x_5038_, v___x_5039_);
lean_dec(v___x_5039_);
if (lean_obj_tag(v___x_5040_) == 1)
{
lean_object* v_val_5041_; lean_object* v___x_5042_; 
v_val_5041_ = lean_ctor_get(v___x_5040_, 0);
lean_inc(v_val_5041_);
lean_dec_ref_known(v___x_5040_, 1);
v___x_5042_ = l_Lean_Syntax_getRange_x3f(v___x_5023_, v___x_5038_);
lean_dec(v___x_5023_);
if (lean_obj_tag(v___x_5042_) == 1)
{
lean_object* v_val_5043_; lean_object* v___x_5044_; 
v_val_5043_ = lean_ctor_get(v___x_5042_, 0);
lean_inc(v_val_5043_);
lean_dec_ref_known(v___x_5042_, 1);
v___x_5044_ = l_Lean_Syntax_getPos_x3f(v___x_5032_, v___x_5038_);
lean_dec(v___x_5032_);
if (lean_obj_tag(v___x_5044_) == 1)
{
lean_object* v_val_5045_; lean_object* v_stop_5046_; lean_object* v_start_5047_; lean_object* v_stop_5048_; uint8_t v_opOnLhsLine_5049_; uint8_t v_opOnRhsLine_5050_; lean_object* v_r_5051_; size_t v_sz_5052_; size_t v___x_5053_; lean_object* v___x_5054_; 
v_val_5045_ = lean_ctor_get(v___x_5044_, 0);
lean_inc(v_val_5045_);
lean_dec_ref_known(v___x_5044_, 1);
v_stop_5046_ = lean_ctor_get(v_val_5041_, 1);
v_start_5047_ = lean_ctor_get(v_val_5043_, 0);
v_stop_5048_ = lean_ctor_get(v_val_5043_, 1);
lean_inc(v_start_5047_);
lean_inc(v_stop_5046_);
v_opOnLhsLine_5049_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_5028_, v_stop_5046_, v_start_5047_);
lean_inc(v_stop_5048_);
v_opOnRhsLine_5050_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_5028_, v_stop_5048_, v_val_5045_);
v_r_5051_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
v_sz_5052_ = lean_array_size(v_comments_5036_);
v___x_5053_ = ((size_t)0ULL);
v___x_5054_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(v_val_5043_, v_opOnLhsLine_5049_, v_val_5041_, v_opOnRhsLine_5050_, v___x_5018_, v___x_5037_, v_comments_5036_, v_sz_5052_, v___x_5053_, v_r_5051_);
lean_dec_ref(v_comments_5036_);
lean_dec(v___x_5018_);
return v___x_5054_;
}
else
{
lean_dec(v___x_5044_);
lean_dec(v_val_5043_);
lean_dec(v_val_5041_);
lean_dec_ref(v_comments_5036_);
lean_dec(v___x_5018_);
goto v___jp_5016_;
}
}
else
{
lean_dec(v___x_5042_);
lean_dec(v_val_5041_);
lean_dec_ref(v_comments_5036_);
lean_dec(v___x_5032_);
lean_dec(v___x_5018_);
goto v___jp_5016_;
}
}
else
{
lean_dec(v___x_5040_);
lean_dec_ref(v_comments_5036_);
lean_dec(v___x_5032_);
lean_dec(v___x_5023_);
lean_dec(v___x_5018_);
goto v___jp_5016_;
}
}
else
{
lean_object* v___x_5055_; 
lean_dec_ref(v_comments_5036_);
lean_dec(v___x_5032_);
lean_dec(v___x_5030_);
lean_dec(v___x_5023_);
lean_dec(v___x_5018_);
v___x_5055_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5055_;
}
}
else
{
lean_object* v___x_5035_; 
lean_dec(v___x_5032_);
lean_dec(v___x_5030_);
lean_dec(v___x_5023_);
lean_dec(v___x_5018_);
v___x_5035_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5035_;
}
}
}
v___jp_5016_:
{
lean_object* v___x_5017_; 
v___x_5017_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5017_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___boxed(lean_object* v_ctx_5056_, lean_object* v_stx_5057_){
_start:
{
lean_object* v_res_5058_; 
v_res_5058_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector(v_ctx_5056_, v_stx_5057_);
lean_dec_ref(v_ctx_5056_);
return v_res_5058_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(lean_object* v___y_5059_, lean_object* v___y_5060_, lean_object* v___y_5061_, lean_object* v___y_5062_){
_start:
{
lean_object* v___x_5063_; 
lean_inc_ref(v___y_5061_);
v___x_5063_ = lean_apply_3(v___y_5059_, v___y_5060_, v___y_5061_, v___y_5062_);
return v___x_5063_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object* v___y_5064_, lean_object* v___y_5065_, lean_object* v___y_5066_, lean_object* v___y_5067_){
_start:
{
lean_object* v_res_5068_; 
v_res_5068_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(v___y_5064_, v___y_5065_, v___y_5066_, v___y_5067_);
lean_dec_ref(v___y_5066_);
return v_res_5068_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_5071_; lean_object* v___x_5072_; lean_object* v___x_5073_; 
v___f_5071_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__1_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5072_ = l_Lean_Fmt_fmtAttribute;
v___x_5073_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5073_, 0, lean_box(0));
lean_closure_set(v___x_5073_, 1, v___x_5072_);
lean_closure_set(v___x_5073_, 2, v___f_5071_);
return v___x_5073_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_5074_; lean_object* v___x_5075_; lean_object* v___x_5076_; 
v___f_5074_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5075_ = l_Lean_Fmt_infixFmtAttribute;
v___x_5076_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5076_, 0, lean_box(0));
lean_closure_set(v___x_5076_, 1, v___x_5075_);
lean_closure_set(v___x_5076_, 2, v___f_5074_);
return v___x_5076_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5078_; lean_object* v___x_5079_; lean_object* v___x_5080_; 
v___x_5078_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__4_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5079_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_5080_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5080_, 0, lean_box(0));
lean_closure_set(v___x_5080_, 1, v___x_5079_);
lean_closure_set(v___x_5080_, 2, v___x_5078_);
return v___x_5080_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5082_; lean_object* v___x_5083_; lean_object* v___x_5084_; 
v___x_5082_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__6_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5083_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_5084_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5084_, 0, lean_box(0));
lean_closure_set(v___x_5084_, 1, v___x_5083_);
lean_closure_set(v___x_5084_, 2, v___x_5082_);
return v___x_5084_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5086_; lean_object* v___x_5087_; lean_object* v___y_5088_; uint8_t v___y_5089_; 
v___x_5086_ = lean_unsigned_to_nat(1100u);
v___x_5087_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___boxed), 3, 0);
{
struct lean_results_1 _res = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5086_, v___x_5087_);
v___y_5088_ = _res.v0;
v___y_5089_ = _res.v1;
}
if (v___y_5089_ == 0)
{
lean_object* v___x_5090_; lean_object* v___x_5091_; lean_object* v___y_5092_; uint8_t v___y_5093_; 
lean_dec(v___y_5088_);
v___x_5090_ = lean_unsigned_to_nat(1000u);
v___x_5091_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
{
struct lean_results_1 _res = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5090_, v___x_5091_);
v___y_5092_ = _res.v0;
v___y_5093_ = _res.v1;
}
if (v___y_5093_ == 0)
{
lean_object* v___x_5094_; lean_object* v___x_5095_; lean_object* v___y_5096_; uint8_t v___y_5097_; 
lean_dec(v___y_5092_);
v___x_5094_ = lean_unsigned_to_nat(900u);
v___x_5095_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___boxed), 3, 0);
{
struct lean_results_1 _res = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5094_, v___x_5095_);
v___y_5096_ = _res.v0;
v___y_5097_ = _res.v1;
}
if (v___y_5097_ == 0)
{
lean_object* v___x_5098_; lean_object* v___x_5099_; lean_object* v___y_5100_; uint8_t v___y_5101_; 
lean_dec(v___y_5096_);
v___x_5098_ = lean_unsigned_to_nat(800u);
v___x_5099_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
{
struct lean_results_1 _res = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5098_, v___x_5099_);
v___y_5100_ = _res.v0;
v___y_5101_ = _res.v1;
}
if (v___y_5101_ == 0)
{
lean_object* v___x_5102_; lean_object* v___y_5103_; uint8_t v___y_5104_; 
lean_dec(v___y_5100_);
v___x_5102_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
{
struct lean_results_1 _res = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5098_, v___x_5102_);
v___y_5103_ = _res.v0;
v___y_5104_ = _res.v1;
}
if (v___y_5104_ == 0)
{
lean_object* v___x_5105_; lean_object* v___y_5106_; uint8_t v___y_5107_; 
lean_dec(v___y_5103_);
v___x_5105_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
{
struct lean_results_1 _res = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5098_, v___x_5105_);
v___y_5106_ = _res.v0;
v___y_5107_ = _res.v1;
}
if (v___y_5107_ == 0)
{
lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___y_5110_; uint8_t v___y_5111_; 
lean_dec(v___y_5106_);
v___x_5108_ = lean_unsigned_to_nat(600u);
v___x_5109_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___boxed), 3, 0);
{
struct lean_results_1 _res = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5108_, v___x_5109_);
v___y_5110_ = _res.v0;
v___y_5111_ = _res.v1;
}
if (v___y_5111_ == 0)
{
lean_object* v___x_5112_; lean_object* v___x_5113_; 
lean_dec(v___y_5110_);
v___x_5112_ = lean_unsigned_to_nat(400u);
v___x_5113_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider___boxed), 3, 0);
return l_Lean_Fmt_addBuiltinFmtProvider(v___x_5112_, v___x_5113_);
}
else
{
struct lean_results_1 _res = {v___y_5110_, v___y_5111_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_5106_, v___y_5107_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_5103_, v___y_5104_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_5100_, v___y_5101_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_5096_, v___y_5097_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_5092_, v___y_5093_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_5088_, v___y_5089_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object* v_a_5116_){
_start:
{
lean_object* v_res_5117_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_();
v_res_5117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5117_, 0, _res.v0);
}
return v_res_5117_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5119_; lean_object* v___x_5120_; 
v___x_5119_ = lean_unsigned_to_nat(500u);
v___x_5120_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___boxed), 2, 0);
return l_Lean_Fmt_addBuiltinCommentCollector(v___x_5119_, v___x_5120_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2____boxed(lean_object* v_a_5123_){
_start:
{
lean_object* v_res_5124_; 
{
struct lean_results_1 _res = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_();
v_res_5124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5124_, 0, _res.v0);
}
return v_res_5124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt_x3f(lean_object* v_stx_x3f_5125_, lean_object* v_a_5126_, lean_object* v_a_5127_){
_start:
{
if (lean_obj_tag(v_stx_x3f_5125_) == 1)
{
lean_object* v_val_5128_; lean_object* v___x_5129_; 
v_val_5128_ = lean_ctor_get(v_stx_x3f_5125_, 0);
lean_inc(v_val_5128_);
lean_dec_ref_known(v_stx_x3f_5125_, 1);
v___x_5129_ = l_Lean_Fmt_fmt(v_val_5128_, v_a_5126_, v_a_5127_);
return v___x_5129_;
}
else
{
lean_object* v___x_5130_; lean_object* v___x_5131_; 
lean_dec(v_stx_x3f_5125_);
v___x_5130_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5131_, 0, v___x_5130_);
lean_ctor_set(v___x_5131_, 1, v_a_5127_);
return v___x_5131_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt_x3f___boxed(lean_object* v_stx_x3f_5132_, lean_object* v_a_5133_, lean_object* v_a_5134_){
_start:
{
lean_object* v_res_5135_; 
v_res_5135_ = l_Lean_Fmt_fmt_x3f(v_stx_x3f_5132_, v_a_5133_, v_a_5134_);
lean_dec_ref(v_a_5133_);
return v_res_5135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith_x3f(lean_object* v_f_5136_, lean_object* v_formatterName_5137_, lean_object* v_stx_x3f_5138_, lean_object* v_a_5139_, lean_object* v_a_5140_){
_start:
{
if (lean_obj_tag(v_stx_x3f_5138_) == 1)
{
lean_object* v_val_5141_; lean_object* v___x_5142_; 
v_val_5141_ = lean_ctor_get(v_stx_x3f_5138_, 0);
lean_inc(v_val_5141_);
lean_dec_ref_known(v_stx_x3f_5138_, 1);
v___x_5142_ = l_Lean_Fmt_fmtWith(v_f_5136_, v_formatterName_5137_, v_val_5141_, v_a_5139_, v_a_5140_);
return v___x_5142_;
}
else
{
lean_object* v___x_5143_; lean_object* v___x_5144_; 
lean_dec(v_stx_x3f_5138_);
lean_dec(v_formatterName_5137_);
lean_dec_ref(v_f_5136_);
v___x_5143_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5144_, 0, v___x_5143_);
lean_ctor_set(v___x_5144_, 1, v_a_5140_);
return v___x_5144_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith_x3f___boxed(lean_object* v_f_5145_, lean_object* v_formatterName_5146_, lean_object* v_stx_x3f_5147_, lean_object* v_a_5148_, lean_object* v_a_5149_){
_start:
{
lean_object* v_res_5150_; 
v_res_5150_ = l_Lean_Fmt_fmtWith_x3f(v_f_5145_, v_formatterName_5146_, v_stx_x3f_5147_, v_a_5148_, v_a_5149_);
lean_dec_ref(v_a_5148_);
return v_res_5150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object* v_array_5151_, lean_object* v_a_5152_, lean_object* v_a_5153_){
_start:
{
size_t v_sz_5154_; size_t v___x_5155_; lean_object* v___x_5156_; 
v_sz_5154_ = lean_array_size(v_array_5151_);
v___x_5155_ = ((size_t)0ULL);
v___x_5156_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5154_, v___x_5155_, v_array_5151_, v_a_5152_, v_a_5153_);
return v___x_5156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___redArg___boxed(lean_object* v_array_5157_, lean_object* v_a_5158_, lean_object* v_a_5159_){
_start:
{
lean_object* v_res_5160_; 
v_res_5160_ = l_Lean_Fmt_fmtArray___redArg(v_array_5157_, v_a_5158_, v_a_5159_);
lean_dec_ref(v_a_5158_);
return v_res_5160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray(lean_object* v_ks_5161_, lean_object* v_array_5162_, lean_object* v_a_5163_, lean_object* v_a_5164_){
_start:
{
lean_object* v___x_5165_; 
v___x_5165_ = l_Lean_Fmt_fmtArray___redArg(v_array_5162_, v_a_5163_, v_a_5164_);
return v___x_5165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___boxed(lean_object* v_ks_5166_, lean_object* v_array_5167_, lean_object* v_a_5168_, lean_object* v_a_5169_){
_start:
{
lean_object* v_res_5170_; 
v_res_5170_ = l_Lean_Fmt_fmtArray(v_ks_5166_, v_array_5167_, v_a_5168_, v_a_5169_);
lean_dec_ref(v_a_5168_);
lean_dec(v_ks_5166_);
return v_res_5170_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(lean_object* v_f_5171_, lean_object* v_formatterName_5172_, size_t v_sz_5173_, size_t v_i_5174_, lean_object* v_bs_5175_, lean_object* v___y_5176_, lean_object* v___y_5177_){
_start:
{
uint8_t v___x_5178_; 
v___x_5178_ = lean_usize_dec_lt(v_i_5174_, v_sz_5173_);
if (v___x_5178_ == 0)
{
lean_object* v___x_5179_; 
lean_dec(v_formatterName_5172_);
lean_dec_ref(v_f_5171_);
v___x_5179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5179_, 0, v_bs_5175_);
lean_ctor_set(v___x_5179_, 1, v___y_5177_);
return v___x_5179_;
}
else
{
lean_object* v_v_5180_; lean_object* v___x_5181_; 
v_v_5180_ = lean_array_uget_borrowed(v_bs_5175_, v_i_5174_);
lean_inc(v_v_5180_);
lean_inc(v_formatterName_5172_);
lean_inc_ref(v_f_5171_);
v___x_5181_ = l_Lean_Fmt_fmtWith(v_f_5171_, v_formatterName_5172_, v_v_5180_, v___y_5176_, v___y_5177_);
if (lean_ptr_tag(v___x_5181_) == 0)
{
lean_object* v_a_5182_; lean_object* v_a_5183_; lean_object* v___x_5184_; lean_object* v_bs_x27_5185_; size_t v___x_5186_; size_t v___x_5187_; lean_object* v___x_5188_; 
v_a_5182_ = lean_ctor_get(v___x_5181_, 0);
lean_inc(v_a_5182_);
v_a_5183_ = lean_ctor_get(v___x_5181_, 1);
lean_inc(v_a_5183_);
lean_dec_ref_known(v___x_5181_, 2);
v___x_5184_ = lean_unsigned_to_nat(0u);
v_bs_x27_5185_ = lean_array_uset(v_bs_5175_, v_i_5174_, v___x_5184_);
v___x_5186_ = ((size_t)1ULL);
v___x_5187_ = lean_usize_add(v_i_5174_, v___x_5186_);
v___x_5188_ = lean_array_uset(v_bs_x27_5185_, v_i_5174_, v_a_5182_);
v_i_5174_ = v___x_5187_;
v_bs_5175_ = v___x_5188_;
v___y_5177_ = v_a_5183_;
goto _start;
}
else
{
lean_object* v_a_5190_; lean_object* v_a_5191_; lean_object* v___x_5193_; uint8_t v_isShared_5194_; uint8_t v_isSharedCheck_5198_; 
lean_dec_ref(v_bs_5175_);
lean_dec(v_formatterName_5172_);
lean_dec_ref(v_f_5171_);
v_a_5190_ = lean_ctor_get(v___x_5181_, 0);
v_a_5191_ = lean_ctor_get(v___x_5181_, 1);
v_isSharedCheck_5198_ = !lean_is_exclusive(v___x_5181_);
if (v_isSharedCheck_5198_ == 0)
{
v___x_5193_ = v___x_5181_;
v_isShared_5194_ = v_isSharedCheck_5198_;
goto v_resetjp_5192_;
}
else
{
lean_inc(v_a_5191_);
lean_inc(v_a_5190_);
lean_dec(v___x_5181_);
v___x_5193_ = lean_box(0);
v_isShared_5194_ = v_isSharedCheck_5198_;
goto v_resetjp_5192_;
}
v_resetjp_5192_:
{
lean_object* v___x_5196_; 
if (v_isShared_5194_ == 0)
{
v___x_5196_ = v___x_5193_;
goto v_reusejp_5195_;
}
else
{
lean_object* v_reuseFailAlloc_5197_; 
v_reuseFailAlloc_5197_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5197_, 0, v_a_5190_);
lean_ctor_set(v_reuseFailAlloc_5197_, 1, v_a_5191_);
v___x_5196_ = v_reuseFailAlloc_5197_;
goto v_reusejp_5195_;
}
v_reusejp_5195_:
{
return v___x_5196_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0___boxed(lean_object* v_f_5199_, lean_object* v_formatterName_5200_, lean_object* v_sz_5201_, lean_object* v_i_5202_, lean_object* v_bs_5203_, lean_object* v___y_5204_, lean_object* v___y_5205_){
_start:
{
size_t v_sz_boxed_5206_; size_t v_i_boxed_5207_; lean_object* v_res_5208_; 
v_sz_boxed_5206_ = lean_unbox_usize(v_sz_5201_);
lean_dec(v_sz_5201_);
v_i_boxed_5207_ = lean_unbox_usize(v_i_5202_);
lean_dec(v_i_5202_);
v_res_5208_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(v_f_5199_, v_formatterName_5200_, v_sz_boxed_5206_, v_i_boxed_5207_, v_bs_5203_, v___y_5204_, v___y_5205_);
lean_dec_ref(v___y_5204_);
return v_res_5208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___redArg(lean_object* v_f_5209_, lean_object* v_formatterName_5210_, lean_object* v_array_5211_, lean_object* v_a_5212_, lean_object* v_a_5213_){
_start:
{
size_t v_sz_5214_; size_t v___x_5215_; lean_object* v___x_5216_; 
v_sz_5214_ = lean_array_size(v_array_5211_);
v___x_5215_ = ((size_t)0ULL);
v___x_5216_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(v_f_5209_, v_formatterName_5210_, v_sz_5214_, v___x_5215_, v_array_5211_, v_a_5212_, v_a_5213_);
return v___x_5216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___redArg___boxed(lean_object* v_f_5217_, lean_object* v_formatterName_5218_, lean_object* v_array_5219_, lean_object* v_a_5220_, lean_object* v_a_5221_){
_start:
{
lean_object* v_res_5222_; 
v_res_5222_ = l_Lean_Fmt_fmtArrayWith___redArg(v_f_5217_, v_formatterName_5218_, v_array_5219_, v_a_5220_, v_a_5221_);
lean_dec_ref(v_a_5220_);
return v_res_5222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith(lean_object* v_ks_5223_, lean_object* v_f_5224_, lean_object* v_formatterName_5225_, lean_object* v_array_5226_, lean_object* v_a_5227_, lean_object* v_a_5228_){
_start:
{
lean_object* v___x_5229_; 
v___x_5229_ = l_Lean_Fmt_fmtArrayWith___redArg(v_f_5224_, v_formatterName_5225_, v_array_5226_, v_a_5227_, v_a_5228_);
return v___x_5229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___boxed(lean_object* v_ks_5230_, lean_object* v_f_5231_, lean_object* v_formatterName_5232_, lean_object* v_array_5233_, lean_object* v_a_5234_, lean_object* v_a_5235_){
_start:
{
lean_object* v_res_5236_; 
v_res_5236_ = l_Lean_Fmt_fmtArrayWith(v_ks_5230_, v_f_5231_, v_formatterName_5232_, v_array_5233_, v_a_5234_, v_a_5235_);
lean_dec_ref(v_a_5234_);
lean_dec(v_ks_5230_);
return v_res_5236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___redArg(lean_object* v_sepArray_5237_, lean_object* v_a_5238_, lean_object* v_a_5239_){
_start:
{
size_t v_sz_5240_; size_t v___x_5241_; lean_object* v___x_5242_; 
v_sz_5240_ = lean_array_size(v_sepArray_5237_);
v___x_5241_ = ((size_t)0ULL);
v___x_5242_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5240_, v___x_5241_, v_sepArray_5237_, v_a_5238_, v_a_5239_);
if (lean_ptr_tag(v___x_5242_) == 0)
{
lean_object* v_a_5243_; lean_object* v_a_5244_; lean_object* v___x_5246_; uint8_t v_isShared_5247_; uint8_t v_isSharedCheck_5251_; 
v_a_5243_ = lean_ctor_get(v___x_5242_, 0);
v_a_5244_ = lean_ctor_get(v___x_5242_, 1);
v_isSharedCheck_5251_ = !lean_is_exclusive(v___x_5242_);
if (v_isSharedCheck_5251_ == 0)
{
v___x_5246_ = v___x_5242_;
v_isShared_5247_ = v_isSharedCheck_5251_;
goto v_resetjp_5245_;
}
else
{
lean_inc(v_a_5244_);
lean_inc(v_a_5243_);
lean_dec(v___x_5242_);
v___x_5246_ = lean_box(0);
v_isShared_5247_ = v_isSharedCheck_5251_;
goto v_resetjp_5245_;
}
v_resetjp_5245_:
{
lean_object* v___x_5249_; 
if (v_isShared_5247_ == 0)
{
v___x_5249_ = v___x_5246_;
goto v_reusejp_5248_;
}
else
{
lean_object* v_reuseFailAlloc_5250_; 
v_reuseFailAlloc_5250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5250_, 0, v_a_5243_);
lean_ctor_set(v_reuseFailAlloc_5250_, 1, v_a_5244_);
v___x_5249_ = v_reuseFailAlloc_5250_;
goto v_reusejp_5248_;
}
v_reusejp_5248_:
{
return v___x_5249_;
}
}
}
else
{
lean_object* v_a_5252_; lean_object* v_a_5253_; lean_object* v___x_5255_; uint8_t v_isShared_5256_; uint8_t v_isSharedCheck_5260_; 
v_a_5252_ = lean_ctor_get(v___x_5242_, 0);
v_a_5253_ = lean_ctor_get(v___x_5242_, 1);
v_isSharedCheck_5260_ = !lean_is_exclusive(v___x_5242_);
if (v_isSharedCheck_5260_ == 0)
{
v___x_5255_ = v___x_5242_;
v_isShared_5256_ = v_isSharedCheck_5260_;
goto v_resetjp_5254_;
}
else
{
lean_inc(v_a_5253_);
lean_inc(v_a_5252_);
lean_dec(v___x_5242_);
v___x_5255_ = lean_box(0);
v_isShared_5256_ = v_isSharedCheck_5260_;
goto v_resetjp_5254_;
}
v_resetjp_5254_:
{
lean_object* v___x_5258_; 
if (v_isShared_5256_ == 0)
{
v___x_5258_ = v___x_5255_;
goto v_reusejp_5257_;
}
else
{
lean_object* v_reuseFailAlloc_5259_; 
v_reuseFailAlloc_5259_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5259_, 0, v_a_5252_);
lean_ctor_set(v_reuseFailAlloc_5259_, 1, v_a_5253_);
v___x_5258_ = v_reuseFailAlloc_5259_;
goto v_reusejp_5257_;
}
v_reusejp_5257_:
{
return v___x_5258_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___redArg___boxed(lean_object* v_sepArray_5261_, lean_object* v_a_5262_, lean_object* v_a_5263_){
_start:
{
lean_object* v_res_5264_; 
v_res_5264_ = l_Lean_Fmt_fmtSepArray___redArg(v_sepArray_5261_, v_a_5262_, v_a_5263_);
lean_dec_ref(v_a_5262_);
return v_res_5264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray(lean_object* v_sep_5265_, lean_object* v_sepArray_5266_, lean_object* v_a_5267_, lean_object* v_a_5268_){
_start:
{
lean_object* v___x_5269_; 
v___x_5269_ = l_Lean_Fmt_fmtSepArray___redArg(v_sepArray_5266_, v_a_5267_, v_a_5268_);
return v___x_5269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___boxed(lean_object* v_sep_5270_, lean_object* v_sepArray_5271_, lean_object* v_a_5272_, lean_object* v_a_5273_){
_start:
{
lean_object* v_res_5274_; 
v_res_5274_ = l_Lean_Fmt_fmtSepArray(v_sep_5270_, v_sepArray_5271_, v_a_5272_, v_a_5273_);
lean_dec_ref(v_a_5272_);
lean_dec_ref(v_sep_5270_);
return v_res_5274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(lean_object* v_f_5275_, lean_object* v_formatterName_5276_, size_t v_sz_5277_, size_t v_i_5278_, lean_object* v_bs_5279_, lean_object* v___y_5280_, lean_object* v___y_5281_){
_start:
{
uint8_t v___x_5282_; 
v___x_5282_ = lean_usize_dec_lt(v_i_5278_, v_sz_5277_);
if (v___x_5282_ == 0)
{
lean_object* v___x_5283_; 
lean_dec(v_formatterName_5276_);
lean_dec_ref(v_f_5275_);
v___x_5283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5283_, 0, v_bs_5279_);
lean_ctor_set(v___x_5283_, 1, v___y_5281_);
return v___x_5283_;
}
else
{
lean_object* v_v_5284_; lean_object* v___x_5285_; lean_object* v_bs_x27_5286_; lean_object* v___y_5288_; lean_object* v___x_5304_; lean_object* v___x_5305_; lean_object* v___x_5306_; uint8_t v___x_5307_; 
v_v_5284_ = lean_array_uget(v_bs_5279_, v_i_5278_);
v___x_5285_ = lean_unsigned_to_nat(0u);
v_bs_x27_5286_ = lean_array_uset(v_bs_5279_, v_i_5278_, v___x_5285_);
v___x_5304_ = lean_usize_to_nat(v_i_5278_);
v___x_5305_ = lean_unsigned_to_nat(2u);
v___x_5306_ = lean_nat_mod(v___x_5304_, v___x_5305_);
lean_dec(v___x_5304_);
v___x_5307_ = lean_nat_dec_eq(v___x_5306_, v___x_5285_);
lean_dec(v___x_5306_);
if (v___x_5307_ == 0)
{
lean_object* v___x_5308_; 
v___x_5308_ = l_Lean_Fmt_fmt(v_v_5284_, v___y_5280_, v___y_5281_);
v___y_5288_ = v___x_5308_;
goto v___jp_5287_;
}
else
{
lean_object* v___x_5309_; 
lean_inc(v_formatterName_5276_);
lean_inc_ref(v_f_5275_);
v___x_5309_ = l_Lean_Fmt_fmtWith(v_f_5275_, v_formatterName_5276_, v_v_5284_, v___y_5280_, v___y_5281_);
v___y_5288_ = v___x_5309_;
goto v___jp_5287_;
}
v___jp_5287_:
{
if (lean_ptr_tag(v___y_5288_) == 0)
{
lean_object* v_a_5289_; lean_object* v_a_5290_; size_t v___x_5291_; size_t v___x_5292_; lean_object* v___x_5293_; 
v_a_5289_ = lean_ctor_get(v___y_5288_, 0);
lean_inc(v_a_5289_);
v_a_5290_ = lean_ctor_get(v___y_5288_, 1);
lean_inc(v_a_5290_);
lean_dec_ref_known(v___y_5288_, 2);
v___x_5291_ = ((size_t)1ULL);
v___x_5292_ = lean_usize_add(v_i_5278_, v___x_5291_);
v___x_5293_ = lean_array_uset(v_bs_x27_5286_, v_i_5278_, v_a_5289_);
v_i_5278_ = v___x_5292_;
v_bs_5279_ = v___x_5293_;
v___y_5281_ = v_a_5290_;
goto _start;
}
else
{
lean_object* v_a_5295_; lean_object* v_a_5296_; lean_object* v___x_5298_; uint8_t v_isShared_5299_; uint8_t v_isSharedCheck_5303_; 
lean_dec_ref(v_bs_x27_5286_);
lean_dec(v_formatterName_5276_);
lean_dec_ref(v_f_5275_);
v_a_5295_ = lean_ctor_get(v___y_5288_, 0);
v_a_5296_ = lean_ctor_get(v___y_5288_, 1);
v_isSharedCheck_5303_ = !lean_is_exclusive(v___y_5288_);
if (v_isSharedCheck_5303_ == 0)
{
v___x_5298_ = v___y_5288_;
v_isShared_5299_ = v_isSharedCheck_5303_;
goto v_resetjp_5297_;
}
else
{
lean_inc(v_a_5296_);
lean_inc(v_a_5295_);
lean_dec(v___y_5288_);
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
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg___boxed(lean_object* v_f_5310_, lean_object* v_formatterName_5311_, lean_object* v_sz_5312_, lean_object* v_i_5313_, lean_object* v_bs_5314_, lean_object* v___y_5315_, lean_object* v___y_5316_){
_start:
{
size_t v_sz_boxed_5317_; size_t v_i_boxed_5318_; lean_object* v_res_5319_; 
v_sz_boxed_5317_ = lean_unbox_usize(v_sz_5312_);
lean_dec(v_sz_5312_);
v_i_boxed_5318_ = lean_unbox_usize(v_i_5313_);
lean_dec(v_i_5313_);
v_res_5319_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5310_, v_formatterName_5311_, v_sz_boxed_5317_, v_i_boxed_5318_, v_bs_5314_, v___y_5315_, v___y_5316_);
lean_dec_ref(v___y_5315_);
return v_res_5319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___redArg(lean_object* v_f_5320_, lean_object* v_formatterName_5321_, lean_object* v_sepArray_5322_, lean_object* v_a_5323_, lean_object* v_a_5324_){
_start:
{
size_t v_sz_5325_; size_t v___x_5326_; lean_object* v___x_5327_; 
v_sz_5325_ = lean_array_size(v_sepArray_5322_);
v___x_5326_ = ((size_t)0ULL);
v___x_5327_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5320_, v_formatterName_5321_, v_sz_5325_, v___x_5326_, v_sepArray_5322_, v_a_5323_, v_a_5324_);
if (lean_ptr_tag(v___x_5327_) == 0)
{
lean_object* v_a_5328_; lean_object* v_a_5329_; lean_object* v___x_5331_; uint8_t v_isShared_5332_; uint8_t v_isSharedCheck_5336_; 
v_a_5328_ = lean_ctor_get(v___x_5327_, 0);
v_a_5329_ = lean_ctor_get(v___x_5327_, 1);
v_isSharedCheck_5336_ = !lean_is_exclusive(v___x_5327_);
if (v_isSharedCheck_5336_ == 0)
{
v___x_5331_ = v___x_5327_;
v_isShared_5332_ = v_isSharedCheck_5336_;
goto v_resetjp_5330_;
}
else
{
lean_inc(v_a_5329_);
lean_inc(v_a_5328_);
lean_dec(v___x_5327_);
v___x_5331_ = lean_box(0);
v_isShared_5332_ = v_isSharedCheck_5336_;
goto v_resetjp_5330_;
}
v_resetjp_5330_:
{
lean_object* v___x_5334_; 
if (v_isShared_5332_ == 0)
{
v___x_5334_ = v___x_5331_;
goto v_reusejp_5333_;
}
else
{
lean_object* v_reuseFailAlloc_5335_; 
v_reuseFailAlloc_5335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5335_, 0, v_a_5328_);
lean_ctor_set(v_reuseFailAlloc_5335_, 1, v_a_5329_);
v___x_5334_ = v_reuseFailAlloc_5335_;
goto v_reusejp_5333_;
}
v_reusejp_5333_:
{
return v___x_5334_;
}
}
}
else
{
lean_object* v_a_5337_; lean_object* v_a_5338_; lean_object* v___x_5340_; uint8_t v_isShared_5341_; uint8_t v_isSharedCheck_5345_; 
v_a_5337_ = lean_ctor_get(v___x_5327_, 0);
v_a_5338_ = lean_ctor_get(v___x_5327_, 1);
v_isSharedCheck_5345_ = !lean_is_exclusive(v___x_5327_);
if (v_isSharedCheck_5345_ == 0)
{
v___x_5340_ = v___x_5327_;
v_isShared_5341_ = v_isSharedCheck_5345_;
goto v_resetjp_5339_;
}
else
{
lean_inc(v_a_5338_);
lean_inc(v_a_5337_);
lean_dec(v___x_5327_);
v___x_5340_ = lean_box(0);
v_isShared_5341_ = v_isSharedCheck_5345_;
goto v_resetjp_5339_;
}
v_resetjp_5339_:
{
lean_object* v___x_5343_; 
if (v_isShared_5341_ == 0)
{
v___x_5343_ = v___x_5340_;
goto v_reusejp_5342_;
}
else
{
lean_object* v_reuseFailAlloc_5344_; 
v_reuseFailAlloc_5344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5344_, 0, v_a_5337_);
lean_ctor_set(v_reuseFailAlloc_5344_, 1, v_a_5338_);
v___x_5343_ = v_reuseFailAlloc_5344_;
goto v_reusejp_5342_;
}
v_reusejp_5342_:
{
return v___x_5343_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___redArg___boxed(lean_object* v_f_5346_, lean_object* v_formatterName_5347_, lean_object* v_sepArray_5348_, lean_object* v_a_5349_, lean_object* v_a_5350_){
_start:
{
lean_object* v_res_5351_; 
v_res_5351_ = l_Lean_Fmt_fmtSepArrayWith___redArg(v_f_5346_, v_formatterName_5347_, v_sepArray_5348_, v_a_5349_, v_a_5350_);
lean_dec_ref(v_a_5349_);
return v_res_5351_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith(lean_object* v_sep_5352_, lean_object* v_f_5353_, lean_object* v_formatterName_5354_, lean_object* v_sepArray_5355_, lean_object* v_a_5356_, lean_object* v_a_5357_){
_start:
{
lean_object* v___x_5358_; 
v___x_5358_ = l_Lean_Fmt_fmtSepArrayWith___redArg(v_f_5353_, v_formatterName_5354_, v_sepArray_5355_, v_a_5356_, v_a_5357_);
return v___x_5358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___boxed(lean_object* v_sep_5359_, lean_object* v_f_5360_, lean_object* v_formatterName_5361_, lean_object* v_sepArray_5362_, lean_object* v_a_5363_, lean_object* v_a_5364_){
_start:
{
lean_object* v_res_5365_; 
v_res_5365_ = l_Lean_Fmt_fmtSepArrayWith(v_sep_5359_, v_f_5360_, v_formatterName_5361_, v_sepArray_5362_, v_a_5363_, v_a_5364_);
lean_dec_ref(v_a_5363_);
lean_dec_ref(v_sep_5359_);
return v_res_5365_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0(lean_object* v_f_5366_, lean_object* v_formatterName_5367_, lean_object* v_as_5368_, size_t v_sz_5369_, size_t v_i_5370_, lean_object* v_bs_5371_, lean_object* v___y_5372_, lean_object* v___y_5373_){
_start:
{
lean_object* v___x_5374_; 
v___x_5374_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5366_, v_formatterName_5367_, v_sz_5369_, v_i_5370_, v_bs_5371_, v___y_5372_, v___y_5373_);
return v___x_5374_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___boxed(lean_object* v_f_5375_, lean_object* v_formatterName_5376_, lean_object* v_as_5377_, lean_object* v_sz_5378_, lean_object* v_i_5379_, lean_object* v_bs_5380_, lean_object* v___y_5381_, lean_object* v___y_5382_){
_start:
{
size_t v_sz_boxed_5383_; size_t v_i_boxed_5384_; lean_object* v_res_5385_; 
v_sz_boxed_5383_ = lean_unbox_usize(v_sz_5378_);
lean_dec(v_sz_5378_);
v_i_boxed_5384_ = lean_unbox_usize(v_i_5379_);
lean_dec(v_i_5379_);
v_res_5385_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0(v_f_5375_, v_formatterName_5376_, v_as_5377_, v_sz_boxed_5383_, v_i_boxed_5384_, v_bs_5380_, v___y_5381_, v___y_5382_);
lean_dec_ref(v___y_5381_);
lean_dec_ref(v_as_5377_);
return v_res_5385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object* v_sepArray_5386_, lean_object* v_a_5387_, lean_object* v_a_5388_){
_start:
{
size_t v_sz_5389_; size_t v___x_5390_; lean_object* v___x_5391_; 
v_sz_5389_ = lean_array_size(v_sepArray_5386_);
v___x_5390_ = ((size_t)0ULL);
v___x_5391_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5389_, v___x_5390_, v_sepArray_5386_, v_a_5387_, v_a_5388_);
if (lean_ptr_tag(v___x_5391_) == 0)
{
lean_object* v_a_5392_; lean_object* v_a_5393_; lean_object* v___x_5395_; uint8_t v_isShared_5396_; uint8_t v_isSharedCheck_5400_; 
v_a_5392_ = lean_ctor_get(v___x_5391_, 0);
v_a_5393_ = lean_ctor_get(v___x_5391_, 1);
v_isSharedCheck_5400_ = !lean_is_exclusive(v___x_5391_);
if (v_isSharedCheck_5400_ == 0)
{
v___x_5395_ = v___x_5391_;
v_isShared_5396_ = v_isSharedCheck_5400_;
goto v_resetjp_5394_;
}
else
{
lean_inc(v_a_5393_);
lean_inc(v_a_5392_);
lean_dec(v___x_5391_);
v___x_5395_ = lean_box(0);
v_isShared_5396_ = v_isSharedCheck_5400_;
goto v_resetjp_5394_;
}
v_resetjp_5394_:
{
lean_object* v___x_5398_; 
if (v_isShared_5396_ == 0)
{
v___x_5398_ = v___x_5395_;
goto v_reusejp_5397_;
}
else
{
lean_object* v_reuseFailAlloc_5399_; 
v_reuseFailAlloc_5399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5399_, 0, v_a_5392_);
lean_ctor_set(v_reuseFailAlloc_5399_, 1, v_a_5393_);
v___x_5398_ = v_reuseFailAlloc_5399_;
goto v_reusejp_5397_;
}
v_reusejp_5397_:
{
return v___x_5398_;
}
}
}
else
{
lean_object* v_a_5401_; lean_object* v_a_5402_; lean_object* v___x_5404_; uint8_t v_isShared_5405_; uint8_t v_isSharedCheck_5409_; 
v_a_5401_ = lean_ctor_get(v___x_5391_, 0);
v_a_5402_ = lean_ctor_get(v___x_5391_, 1);
v_isSharedCheck_5409_ = !lean_is_exclusive(v___x_5391_);
if (v_isSharedCheck_5409_ == 0)
{
v___x_5404_ = v___x_5391_;
v_isShared_5405_ = v_isSharedCheck_5409_;
goto v_resetjp_5403_;
}
else
{
lean_inc(v_a_5402_);
lean_inc(v_a_5401_);
lean_dec(v___x_5391_);
v___x_5404_ = lean_box(0);
v_isShared_5405_ = v_isSharedCheck_5409_;
goto v_resetjp_5403_;
}
v_resetjp_5403_:
{
lean_object* v___x_5407_; 
if (v_isShared_5405_ == 0)
{
v___x_5407_ = v___x_5404_;
goto v_reusejp_5406_;
}
else
{
lean_object* v_reuseFailAlloc_5408_; 
v_reuseFailAlloc_5408_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5408_, 0, v_a_5401_);
lean_ctor_set(v_reuseFailAlloc_5408_, 1, v_a_5402_);
v___x_5407_ = v_reuseFailAlloc_5408_;
goto v_reusejp_5406_;
}
v_reusejp_5406_:
{
return v___x_5407_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___redArg___boxed(lean_object* v_sepArray_5410_, lean_object* v_a_5411_, lean_object* v_a_5412_){
_start:
{
lean_object* v_res_5413_; 
v_res_5413_ = l_Lean_Fmt_fmtTSepArray___redArg(v_sepArray_5410_, v_a_5411_, v_a_5412_);
lean_dec_ref(v_a_5411_);
return v_res_5413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray(lean_object* v_ks_5414_, lean_object* v_sep_5415_, lean_object* v_sepArray_5416_, lean_object* v_a_5417_, lean_object* v_a_5418_){
_start:
{
lean_object* v___x_5419_; 
v___x_5419_ = l_Lean_Fmt_fmtTSepArray___redArg(v_sepArray_5416_, v_a_5417_, v_a_5418_);
return v___x_5419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___boxed(lean_object* v_ks_5420_, lean_object* v_sep_5421_, lean_object* v_sepArray_5422_, lean_object* v_a_5423_, lean_object* v_a_5424_){
_start:
{
lean_object* v_res_5425_; 
v_res_5425_ = l_Lean_Fmt_fmtTSepArray(v_ks_5420_, v_sep_5421_, v_sepArray_5422_, v_a_5423_, v_a_5424_);
lean_dec_ref(v_a_5423_);
lean_dec_ref(v_sep_5421_);
lean_dec(v_ks_5420_);
return v_res_5425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg(lean_object* v_f_5426_, lean_object* v_formatterName_5427_, lean_object* v_sepArray_5428_, lean_object* v_a_5429_, lean_object* v_a_5430_){
_start:
{
size_t v_sz_5431_; size_t v___x_5432_; lean_object* v___x_5433_; 
v_sz_5431_ = lean_array_size(v_sepArray_5428_);
v___x_5432_ = ((size_t)0ULL);
v___x_5433_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5426_, v_formatterName_5427_, v_sz_5431_, v___x_5432_, v_sepArray_5428_, v_a_5429_, v_a_5430_);
if (lean_ptr_tag(v___x_5433_) == 0)
{
lean_object* v_a_5434_; lean_object* v_a_5435_; lean_object* v___x_5437_; uint8_t v_isShared_5438_; uint8_t v_isSharedCheck_5442_; 
v_a_5434_ = lean_ctor_get(v___x_5433_, 0);
v_a_5435_ = lean_ctor_get(v___x_5433_, 1);
v_isSharedCheck_5442_ = !lean_is_exclusive(v___x_5433_);
if (v_isSharedCheck_5442_ == 0)
{
v___x_5437_ = v___x_5433_;
v_isShared_5438_ = v_isSharedCheck_5442_;
goto v_resetjp_5436_;
}
else
{
lean_inc(v_a_5435_);
lean_inc(v_a_5434_);
lean_dec(v___x_5433_);
v___x_5437_ = lean_box(0);
v_isShared_5438_ = v_isSharedCheck_5442_;
goto v_resetjp_5436_;
}
v_resetjp_5436_:
{
lean_object* v___x_5440_; 
if (v_isShared_5438_ == 0)
{
v___x_5440_ = v___x_5437_;
goto v_reusejp_5439_;
}
else
{
lean_object* v_reuseFailAlloc_5441_; 
v_reuseFailAlloc_5441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5441_, 0, v_a_5434_);
lean_ctor_set(v_reuseFailAlloc_5441_, 1, v_a_5435_);
v___x_5440_ = v_reuseFailAlloc_5441_;
goto v_reusejp_5439_;
}
v_reusejp_5439_:
{
return v___x_5440_;
}
}
}
else
{
lean_object* v_a_5443_; lean_object* v_a_5444_; lean_object* v___x_5446_; uint8_t v_isShared_5447_; uint8_t v_isSharedCheck_5451_; 
v_a_5443_ = lean_ctor_get(v___x_5433_, 0);
v_a_5444_ = lean_ctor_get(v___x_5433_, 1);
v_isSharedCheck_5451_ = !lean_is_exclusive(v___x_5433_);
if (v_isSharedCheck_5451_ == 0)
{
v___x_5446_ = v___x_5433_;
v_isShared_5447_ = v_isSharedCheck_5451_;
goto v_resetjp_5445_;
}
else
{
lean_inc(v_a_5444_);
lean_inc(v_a_5443_);
lean_dec(v___x_5433_);
v___x_5446_ = lean_box(0);
v_isShared_5447_ = v_isSharedCheck_5451_;
goto v_resetjp_5445_;
}
v_resetjp_5445_:
{
lean_object* v___x_5449_; 
if (v_isShared_5447_ == 0)
{
v___x_5449_ = v___x_5446_;
goto v_reusejp_5448_;
}
else
{
lean_object* v_reuseFailAlloc_5450_; 
v_reuseFailAlloc_5450_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5450_, 0, v_a_5443_);
lean_ctor_set(v_reuseFailAlloc_5450_, 1, v_a_5444_);
v___x_5449_ = v_reuseFailAlloc_5450_;
goto v_reusejp_5448_;
}
v_reusejp_5448_:
{
return v___x_5449_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg___boxed(lean_object* v_f_5452_, lean_object* v_formatterName_5453_, lean_object* v_sepArray_5454_, lean_object* v_a_5455_, lean_object* v_a_5456_){
_start:
{
lean_object* v_res_5457_; 
v_res_5457_ = l_Lean_Fmt_fmtTSepArrayWith___redArg(v_f_5452_, v_formatterName_5453_, v_sepArray_5454_, v_a_5455_, v_a_5456_);
lean_dec_ref(v_a_5455_);
return v_res_5457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith(lean_object* v_ks_5458_, lean_object* v_sep_5459_, lean_object* v_f_5460_, lean_object* v_formatterName_5461_, lean_object* v_sepArray_5462_, lean_object* v_a_5463_, lean_object* v_a_5464_){
_start:
{
lean_object* v___x_5465_; 
v___x_5465_ = l_Lean_Fmt_fmtTSepArrayWith___redArg(v_f_5460_, v_formatterName_5461_, v_sepArray_5462_, v_a_5463_, v_a_5464_);
return v___x_5465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___boxed(lean_object* v_ks_5466_, lean_object* v_sep_5467_, lean_object* v_f_5468_, lean_object* v_formatterName_5469_, lean_object* v_sepArray_5470_, lean_object* v_a_5471_, lean_object* v_a_5472_){
_start:
{
lean_object* v_res_5473_; 
v_res_5473_ = l_Lean_Fmt_fmtTSepArrayWith(v_ks_5466_, v_sep_5467_, v_f_5468_, v_formatterName_5469_, v_sepArray_5470_, v_a_5471_, v_a_5472_);
lean_dec_ref(v_a_5471_);
lean_dec_ref(v_sep_5467_);
lean_dec(v_ks_5466_);
return v_res_5473_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(uint8_t v___x_5474_, lean_object* v___x_5475_, lean_object* v___x_5476_, lean_object* v___x_5477_, lean_object* v_a_5478_, lean_object* v_b_5479_){
_start:
{
lean_object* v___x_5480_; uint8_t v_decide_5481_; 
v___x_5480_ = lean_nat_sub(v___x_5475_, v___x_5476_);
v_decide_5481_ = lean_nat_dec_eq(v_a_5478_, v___x_5480_);
lean_dec(v___x_5480_);
if (v_decide_5481_ == 0)
{
uint32_t v___x_5482_; lean_object* v___x_5483_; uint32_t v___x_5484_; uint8_t v___x_5485_; 
v___x_5482_ = 10;
v___x_5483_ = lean_nat_add(v___x_5476_, v_a_5478_);
v___x_5484_ = lean_string_utf8_get_fast(v___x_5477_, v___x_5483_);
v___x_5485_ = lean_uint32_dec_eq(v___x_5484_, v___x_5482_);
if (v___x_5485_ == 0)
{
lean_object* v___x_5486_; lean_object* v___x_5487_; 
lean_dec(v_a_5478_);
v___x_5486_ = lean_string_utf8_next_fast(v___x_5477_, v___x_5483_);
lean_dec(v___x_5483_);
v___x_5487_ = lean_nat_sub(v___x_5486_, v___x_5476_);
v_a_5478_ = v___x_5487_;
goto _start;
}
else
{
lean_object* v___x_5489_; lean_object* v___x_5490_; lean_object* v___x_5491_; 
v___x_5489_ = lean_string_utf8_next_fast(v___x_5477_, v___x_5483_);
v___x_5490_ = lean_nat_sub(v___x_5489_, v___x_5483_);
lean_dec(v___x_5483_);
v___x_5491_ = lean_nat_add(v_a_5478_, v___x_5490_);
lean_dec(v___x_5490_);
lean_dec(v_a_5478_);
if (v___x_5474_ == 0)
{
v_a_5478_ = v___x_5491_;
goto _start;
}
else
{
lean_object* v___x_5493_; lean_object* v___x_5494_; 
v___x_5493_ = lean_unsigned_to_nat(1u);
v___x_5494_ = lean_nat_add(v_b_5479_, v___x_5493_);
lean_dec(v_b_5479_);
v_a_5478_ = v___x_5491_;
v_b_5479_ = v___x_5494_;
goto _start;
}
}
}
else
{
lean_dec(v_a_5478_);
return v_b_5479_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg___boxed(lean_object* v___x_5496_, lean_object* v___x_5497_, lean_object* v___x_5498_, lean_object* v___x_5499_, lean_object* v_a_5500_, lean_object* v_b_5501_){
_start:
{
uint8_t v___x_1498__boxed_5502_; lean_object* v_res_5503_; 
v___x_1498__boxed_5502_ = lean_unbox(v___x_5496_);
v_res_5503_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_1498__boxed_5502_, v___x_5497_, v___x_5498_, v___x_5499_, v_a_5500_, v_b_5501_);
lean_dec_ref(v___x_5499_);
lean_dec(v___x_5498_);
lean_dec(v___x_5497_);
return v_res_5503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0(lean_object* v_maxNewlines_5506_, lean_object* v_minNewlines_5507_, lean_object* v_leadingTk_5508_, lean_object* v_leading_5509_, lean_object* v___y_5510_, lean_object* v___y_5511_){
_start:
{
lean_object* v___y_5519_; lean_object* v___y_5530_; lean_object* v_str_5532_; lean_object* v_startPos_5533_; lean_object* v_stopPos_5534_; uint8_t v___x_5535_; 
v_str_5532_ = lean_ctor_get(v_leading_5509_, 0);
v_startPos_5533_ = lean_ctor_get(v_leading_5509_, 1);
v_stopPos_5534_ = lean_ctor_get(v_leading_5509_, 2);
v___x_5535_ = lean_string_is_valid_pos(v_str_5532_, v_startPos_5533_);
if (v___x_5535_ == 0)
{
lean_dec(v_minNewlines_5507_);
lean_dec(v_maxNewlines_5506_);
goto v___jp_5512_;
}
else
{
uint8_t v___x_5536_; 
v___x_5536_ = lean_string_is_valid_pos(v_str_5532_, v_stopPos_5534_);
if (v___x_5536_ == 0)
{
lean_dec(v_minNewlines_5507_);
lean_dec(v_maxNewlines_5506_);
goto v___jp_5512_;
}
else
{
uint8_t v___x_5537_; 
v___x_5537_ = lean_nat_dec_le(v_startPos_5533_, v_stopPos_5534_);
if (v___x_5537_ == 0)
{
lean_dec(v_minNewlines_5507_);
lean_dec(v_maxNewlines_5506_);
goto v___jp_5512_;
}
else
{
lean_object* v_searcher_5538_; lean_object* v_numNewlines_5539_; uint8_t v___x_5540_; 
lean_dec(v_leadingTk_5508_);
v_searcher_5538_ = lean_unsigned_to_nat(0u);
v_numNewlines_5539_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5537_, v_stopPos_5534_, v_startPos_5533_, v_str_5532_, v_searcher_5538_, v_searcher_5538_);
v___x_5540_ = lean_nat_dec_le(v_numNewlines_5539_, v_minNewlines_5507_);
if (v___x_5540_ == 0)
{
lean_dec(v_minNewlines_5507_);
v___y_5530_ = v_numNewlines_5539_;
goto v___jp_5529_;
}
else
{
lean_dec(v_numNewlines_5539_);
v___y_5530_ = v_minNewlines_5507_;
goto v___jp_5529_;
}
}
}
}
v___jp_5512_:
{
lean_object* v___x_5513_; lean_object* v___x_5514_; lean_object* v___x_5515_; lean_object* v___x_5516_; lean_object* v___x_5517_; 
v___x_5513_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_5514_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_5515_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5515_, 0, v_leadingTk_5508_);
lean_ctor_set(v___x_5515_, 1, v___x_5513_);
lean_ctor_set(v___x_5515_, 2, v___x_5514_);
v___x_5516_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5516_, 0, v___x_5515_);
v___x_5517_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5517_, 0, v___x_5516_);
lean_ctor_set(v___x_5517_, 1, v___y_5511_);
return v___x_5517_;
}
v___jp_5518_:
{
lean_object* v___x_5520_; lean_object* v_nls_5521_; lean_object* v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5524_; lean_object* v___x_5525_; lean_object* v___x_5526_; lean_object* v___x_5527_; lean_object* v___x_5528_; 
v___x_5520_ = l_Lean_Fmt_TaggedDoc_hardNl;
v_nls_5521_ = lean_mk_array(v___y_5519_, v___x_5520_);
v___x_5522_ = l_Lean_Fmt_TaggedDoc_join(v_nls_5521_);
v___x_5523_ = lean_box(0);
v___x_5524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5524_, 0, v___x_5522_);
lean_ctor_set(v___x_5524_, 1, v___x_5523_);
v___x_5525_ = lean_unsigned_to_nat(1u);
v___x_5526_ = lean_mk_empty_array_with_capacity(v___x_5525_);
v___x_5527_ = lean_array_push(v___x_5526_, v___x_5524_);
v___x_5528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5528_, 0, v___x_5527_);
lean_ctor_set(v___x_5528_, 1, v___y_5511_);
return v___x_5528_;
}
v___jp_5529_:
{
uint8_t v___x_5531_; 
v___x_5531_ = lean_nat_dec_le(v___y_5530_, v_maxNewlines_5506_);
if (v___x_5531_ == 0)
{
lean_dec(v___y_5530_);
v___y_5519_ = v_maxNewlines_5506_;
goto v___jp_5518_;
}
else
{
lean_dec(v_maxNewlines_5506_);
v___y_5519_ = v___y_5530_;
goto v___jp_5518_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___boxed(lean_object* v_maxNewlines_5541_, lean_object* v_minNewlines_5542_, lean_object* v_leadingTk_5543_, lean_object* v_leading_5544_, lean_object* v___y_5545_, lean_object* v___y_5546_){
_start:
{
lean_object* v_res_5547_; 
v_res_5547_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0(v_maxNewlines_5541_, v_minNewlines_5542_, v_leadingTk_5543_, v_leading_5544_, v___y_5545_, v___y_5546_);
lean_dec_ref(v___y_5545_);
lean_dec_ref(v_leading_5544_);
return v_res_5547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines(lean_object* v_stx_5548_, lean_object* v_minNewlines_5549_, lean_object* v_maxNewlines_5550_, lean_object* v_a_5551_, lean_object* v_a_5552_){
_start:
{
lean_object* v___f_5553_; lean_object* v___x_5554_; 
v___f_5553_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___boxed), 6, 2);
lean_closure_set(v___f_5553_, 0, v_maxNewlines_5550_);
lean_closure_set(v___f_5553_, 1, v_minNewlines_5549_);
v___x_5554_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_5548_, v___f_5553_, v_a_5551_, v_a_5552_);
return v___x_5554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___boxed(lean_object* v_stx_5555_, lean_object* v_minNewlines_5556_, lean_object* v_maxNewlines_5557_, lean_object* v_a_5558_, lean_object* v_a_5559_){
_start:
{
lean_object* v_res_5560_; 
v_res_5560_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlines(v_stx_5555_, v_minNewlines_5556_, v_maxNewlines_5557_, v_a_5558_, v_a_5559_);
lean_dec_ref(v_a_5558_);
return v_res_5560_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0(uint8_t v___x_5561_, lean_object* v___x_5562_, lean_object* v___x_5563_, lean_object* v___x_5564_, lean_object* v___x_5565_, lean_object* v_inst_5566_, lean_object* v_R_5567_, lean_object* v_a_5568_, lean_object* v_b_5569_, lean_object* v_c_5570_){
_start:
{
lean_object* v___x_5571_; 
v___x_5571_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5561_, v___x_5562_, v___x_5563_, v___x_5565_, v_a_5568_, v_b_5569_);
return v___x_5571_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___boxed(lean_object* v___x_5572_, lean_object* v___x_5573_, lean_object* v___x_5574_, lean_object* v___x_5575_, lean_object* v___x_5576_, lean_object* v_inst_5577_, lean_object* v_R_5578_, lean_object* v_a_5579_, lean_object* v_b_5580_, lean_object* v_c_5581_){
_start:
{
uint8_t v___x_1607__boxed_5582_; lean_object* v_res_5583_; 
v___x_1607__boxed_5582_ = lean_unbox(v___x_5572_);
v_res_5583_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0(v___x_1607__boxed_5582_, v___x_5573_, v___x_5574_, v___x_5575_, v___x_5576_, v_inst_5577_, v_R_5578_, v_a_5579_, v_b_5580_, v_c_5581_);
lean_dec_ref(v___x_5576_);
lean_dec_ref(v___x_5575_);
lean_dec(v___x_5574_);
lean_dec(v___x_5573_);
return v_res_5583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0(lean_object* v_maxNewlines_5584_, lean_object* v_minNewlines_5585_, lean_object* v_trailingTk_5586_, lean_object* v_trailing_5587_, lean_object* v___y_5588_, lean_object* v___y_5589_){
_start:
{
lean_object* v___y_5597_; lean_object* v___y_5608_; lean_object* v_str_5610_; lean_object* v_startPos_5611_; lean_object* v_stopPos_5612_; uint8_t v___x_5613_; 
v_str_5610_ = lean_ctor_get(v_trailing_5587_, 0);
v_startPos_5611_ = lean_ctor_get(v_trailing_5587_, 1);
v_stopPos_5612_ = lean_ctor_get(v_trailing_5587_, 2);
v___x_5613_ = lean_string_is_valid_pos(v_str_5610_, v_startPos_5611_);
if (v___x_5613_ == 0)
{
lean_dec(v_minNewlines_5585_);
lean_dec(v_maxNewlines_5584_);
goto v___jp_5590_;
}
else
{
uint8_t v___x_5614_; 
v___x_5614_ = lean_string_is_valid_pos(v_str_5610_, v_stopPos_5612_);
if (v___x_5614_ == 0)
{
lean_dec(v_minNewlines_5585_);
lean_dec(v_maxNewlines_5584_);
goto v___jp_5590_;
}
else
{
uint8_t v___x_5615_; 
v___x_5615_ = lean_nat_dec_le(v_startPos_5611_, v_stopPos_5612_);
if (v___x_5615_ == 0)
{
lean_dec(v_minNewlines_5585_);
lean_dec(v_maxNewlines_5584_);
goto v___jp_5590_;
}
else
{
lean_object* v_searcher_5616_; lean_object* v_numNewlines_5617_; uint8_t v___x_5618_; 
lean_dec(v_trailingTk_5586_);
v_searcher_5616_ = lean_unsigned_to_nat(0u);
v_numNewlines_5617_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5615_, v_stopPos_5612_, v_startPos_5611_, v_str_5610_, v_searcher_5616_, v_searcher_5616_);
v___x_5618_ = lean_nat_dec_le(v_numNewlines_5617_, v_minNewlines_5585_);
if (v___x_5618_ == 0)
{
lean_dec(v_minNewlines_5585_);
v___y_5608_ = v_numNewlines_5617_;
goto v___jp_5607_;
}
else
{
lean_dec(v_numNewlines_5617_);
v___y_5608_ = v_minNewlines_5585_;
goto v___jp_5607_;
}
}
}
}
v___jp_5590_:
{
lean_object* v___x_5591_; lean_object* v___x_5592_; lean_object* v___x_5593_; lean_object* v___x_5594_; lean_object* v___x_5595_; 
v___x_5591_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_5592_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_5593_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5593_, 0, v_trailingTk_5586_);
lean_ctor_set(v___x_5593_, 1, v___x_5591_);
lean_ctor_set(v___x_5593_, 2, v___x_5592_);
v___x_5594_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5594_, 0, v___x_5593_);
v___x_5595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5595_, 0, v___x_5594_);
lean_ctor_set(v___x_5595_, 1, v___y_5589_);
return v___x_5595_;
}
v___jp_5596_:
{
lean_object* v___x_5598_; lean_object* v_nls_5599_; lean_object* v___x_5600_; lean_object* v___x_5601_; lean_object* v___x_5602_; lean_object* v___x_5603_; lean_object* v___x_5604_; lean_object* v___x_5605_; lean_object* v___x_5606_; 
v___x_5598_ = l_Lean_Fmt_TaggedDoc_hardNl;
v_nls_5599_ = lean_mk_array(v___y_5597_, v___x_5598_);
v___x_5600_ = l_Lean_Fmt_TaggedDoc_join(v_nls_5599_);
v___x_5601_ = lean_box(0);
v___x_5602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5602_, 0, v___x_5600_);
lean_ctor_set(v___x_5602_, 1, v___x_5601_);
v___x_5603_ = lean_unsigned_to_nat(1u);
v___x_5604_ = lean_mk_empty_array_with_capacity(v___x_5603_);
v___x_5605_ = lean_array_push(v___x_5604_, v___x_5602_);
v___x_5606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5606_, 0, v___x_5605_);
lean_ctor_set(v___x_5606_, 1, v___y_5589_);
return v___x_5606_;
}
v___jp_5607_:
{
uint8_t v___x_5609_; 
v___x_5609_ = lean_nat_dec_le(v___y_5608_, v_maxNewlines_5584_);
if (v___x_5609_ == 0)
{
lean_dec(v___y_5608_);
v___y_5597_ = v_maxNewlines_5584_;
goto v___jp_5596_;
}
else
{
lean_dec(v_maxNewlines_5584_);
v___y_5597_ = v___y_5608_;
goto v___jp_5596_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0___boxed(lean_object* v_maxNewlines_5619_, lean_object* v_minNewlines_5620_, lean_object* v_trailingTk_5621_, lean_object* v_trailing_5622_, lean_object* v___y_5623_, lean_object* v___y_5624_){
_start:
{
lean_object* v_res_5625_; 
v_res_5625_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0(v_maxNewlines_5619_, v_minNewlines_5620_, v_trailingTk_5621_, v_trailing_5622_, v___y_5623_, v___y_5624_);
lean_dec_ref(v___y_5623_);
lean_dec_ref(v_trailing_5622_);
return v_res_5625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines(lean_object* v_stx_5626_, lean_object* v_minNewlines_5627_, lean_object* v_maxNewlines_5628_, lean_object* v_a_5629_, lean_object* v_a_5630_){
_start:
{
lean_object* v___f_5631_; lean_object* v___x_5632_; 
v___f_5631_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0___boxed), 6, 2);
lean_closure_set(v___f_5631_, 0, v_maxNewlines_5628_);
lean_closure_set(v___f_5631_, 1, v_minNewlines_5627_);
v___x_5632_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_5626_, v___f_5631_, v_a_5629_, v_a_5630_);
return v___x_5632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___boxed(lean_object* v_stx_5633_, lean_object* v_minNewlines_5634_, lean_object* v_maxNewlines_5635_, lean_object* v_a_5636_, lean_object* v_a_5637_){
_start:
{
lean_object* v_res_5638_; 
v_res_5638_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines(v_stx_5633_, v_minNewlines_5634_, v_maxNewlines_5635_, v_a_5636_, v_a_5637_);
lean_dec_ref(v_a_5636_);
return v_res_5638_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(lean_object* v_b_5639_, lean_object* v_a_5640_, lean_object* v_trailingDoc_5641_, lean_object* v___y_5642_, lean_object* v___y_5643_){
_start:
{
lean_object* v___y_5645_; uint8_t v___x_5649_; 
v___x_5649_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_5640_);
if (v___x_5649_ == 0)
{
uint8_t v___x_5650_; 
v___x_5650_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_trailingDoc_5641_);
if (v___x_5650_ == 0)
{
lean_object* v_doc_5651_; lean_object* v_doc_5652_; uint8_t v___x_5653_; 
v_doc_5651_ = lean_ctor_get(v_a_5640_, 0);
lean_inc(v_doc_5651_);
lean_dec_ref(v_a_5640_);
v_doc_5652_ = lean_ctor_get(v_trailingDoc_5641_, 0);
lean_inc(v_doc_5652_);
lean_dec_ref(v_trailingDoc_5641_);
v___x_5653_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_5651_);
if (v___x_5653_ == 0)
{
uint8_t v___x_5654_; 
v___x_5654_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_5652_);
if (v___x_5654_ == 0)
{
lean_object* v___x_5655_; lean_object* v___x_5656_; 
v___x_5655_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_5651_, v_doc_5652_);
v___x_5656_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_5655_);
v___y_5645_ = v___x_5656_;
goto v___jp_5644_;
}
else
{
lean_object* v___x_5657_; 
lean_dec(v_doc_5652_);
v___x_5657_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_5651_);
v___y_5645_ = v___x_5657_;
goto v___jp_5644_;
}
}
else
{
lean_object* v___x_5658_; 
lean_dec(v_doc_5651_);
v___x_5658_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_5652_);
v___y_5645_ = v___x_5658_;
goto v___jp_5644_;
}
}
else
{
lean_dec_ref(v_trailingDoc_5641_);
v___y_5645_ = v_a_5640_;
goto v___jp_5644_;
}
}
else
{
lean_dec_ref(v_a_5640_);
v___y_5645_ = v_trailingDoc_5641_;
goto v___jp_5644_;
}
v___jp_5644_:
{
lean_object* v___x_5646_; lean_object* v___x_5647_; lean_object* v___x_5648_; 
v___x_5646_ = lean_array_push(v_b_5639_, v___y_5645_);
v___x_5647_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5647_, 0, v___x_5646_);
v___x_5648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5648_, 0, v___x_5647_);
lean_ctor_set(v___x_5648_, 1, v___y_5643_);
return v___x_5648_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0___boxed(lean_object* v_b_5659_, lean_object* v_a_5660_, lean_object* v_trailingDoc_5661_, lean_object* v___y_5662_, lean_object* v___y_5663_){
_start:
{
lean_object* v_res_5664_; 
v_res_5664_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5659_, v_a_5660_, v_trailingDoc_5661_, v___y_5662_, v___y_5663_);
lean_dec_ref(v___y_5662_);
return v_res_5664_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(lean_object* v_upperBound_5665_, lean_object* v_stxs_5666_, lean_object* v___x_5667_, lean_object* v_a_5668_, lean_object* v_b_5669_, lean_object* v___y_5670_, lean_object* v___y_5671_){
_start:
{
uint8_t v___x_5672_; 
v___x_5672_ = lean_nat_dec_lt(v_a_5668_, v_upperBound_5665_);
if (v___x_5672_ == 0)
{
lean_object* v___x_5673_; 
lean_dec(v_a_5668_);
v___x_5673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5673_, 0, v_b_5669_);
lean_ctor_set(v___x_5673_, 1, v___y_5671_);
return v___x_5673_;
}
else
{
lean_object* v___x_5674_; lean_object* v___x_5675_; 
v___x_5674_ = lean_array_fget_borrowed(v_stxs_5666_, v_a_5668_);
lean_inc(v___x_5674_);
v___x_5675_ = l_Lean_Fmt_fmt(v___x_5674_, v___y_5670_, v___y_5671_);
if (lean_ptr_tag(v___x_5675_) == 0)
{
lean_object* v_a_5676_; lean_object* v_a_5677_; lean_object* v___x_5678_; lean_object* v___y_5680_; lean_object* v___x_5705_; uint8_t v___x_5706_; 
v_a_5676_ = lean_ctor_get(v___x_5675_, 0);
lean_inc(v_a_5676_);
v_a_5677_ = lean_ctor_get(v___x_5675_, 1);
lean_inc(v_a_5677_);
lean_dec_ref_known(v___x_5675_, 2);
v___x_5678_ = lean_unsigned_to_nat(1u);
v___x_5705_ = lean_nat_sub(v___x_5667_, v___x_5678_);
v___x_5706_ = lean_nat_dec_lt(v_a_5668_, v___x_5705_);
lean_dec(v___x_5705_);
if (v___x_5706_ == 0)
{
lean_object* v___x_5707_; lean_object* v___x_5708_; 
v___x_5707_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5708_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5669_, v_a_5676_, v___x_5707_, v___y_5670_, v_a_5677_);
v___y_5680_ = v___x_5708_;
goto v___jp_5679_;
}
else
{
lean_object* v___x_5709_; lean_object* v___x_5710_; 
v___x_5709_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_5674_);
v___x_5710_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines(v___x_5674_, v___x_5678_, v___x_5709_, v___y_5670_, v_a_5677_);
if (lean_ptr_tag(v___x_5710_) == 0)
{
lean_object* v_a_5711_; lean_object* v_a_5712_; lean_object* v___x_5713_; 
v_a_5711_ = lean_ctor_get(v___x_5710_, 0);
lean_inc(v_a_5711_);
v_a_5712_ = lean_ctor_get(v___x_5710_, 1);
lean_inc(v_a_5712_);
lean_dec_ref_known(v___x_5710_, 2);
v___x_5713_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5669_, v_a_5676_, v_a_5711_, v___y_5670_, v_a_5712_);
v___y_5680_ = v___x_5713_;
goto v___jp_5679_;
}
else
{
lean_object* v_a_5714_; lean_object* v_a_5715_; lean_object* v___x_5717_; uint8_t v_isShared_5718_; uint8_t v_isSharedCheck_5722_; 
lean_dec(v_a_5676_);
lean_dec_ref(v_b_5669_);
lean_dec(v_a_5668_);
v_a_5714_ = lean_ctor_get(v___x_5710_, 0);
v_a_5715_ = lean_ctor_get(v___x_5710_, 1);
v_isSharedCheck_5722_ = !lean_is_exclusive(v___x_5710_);
if (v_isSharedCheck_5722_ == 0)
{
v___x_5717_ = v___x_5710_;
v_isShared_5718_ = v_isSharedCheck_5722_;
goto v_resetjp_5716_;
}
else
{
lean_inc(v_a_5715_);
lean_inc(v_a_5714_);
lean_dec(v___x_5710_);
v___x_5717_ = lean_box(0);
v_isShared_5718_ = v_isSharedCheck_5722_;
goto v_resetjp_5716_;
}
v_resetjp_5716_:
{
lean_object* v___x_5720_; 
if (v_isShared_5718_ == 0)
{
v___x_5720_ = v___x_5717_;
goto v_reusejp_5719_;
}
else
{
lean_object* v_reuseFailAlloc_5721_; 
v_reuseFailAlloc_5721_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5721_, 0, v_a_5714_);
lean_ctor_set(v_reuseFailAlloc_5721_, 1, v_a_5715_);
v___x_5720_ = v_reuseFailAlloc_5721_;
goto v_reusejp_5719_;
}
v_reusejp_5719_:
{
return v___x_5720_;
}
}
}
}
v___jp_5679_:
{
if (lean_ptr_tag(v___y_5680_) == 0)
{
lean_object* v_a_5681_; 
v_a_5681_ = lean_ctor_get(v___y_5680_, 0);
lean_inc(v_a_5681_);
if (lean_obj_tag(v_a_5681_) == 0)
{
lean_object* v_a_5682_; lean_object* v___x_5684_; uint8_t v_isShared_5685_; uint8_t v_isSharedCheck_5690_; 
lean_dec(v_a_5668_);
v_a_5682_ = lean_ctor_get(v___y_5680_, 1);
v_isSharedCheck_5690_ = !lean_is_exclusive(v___y_5680_);
if (v_isSharedCheck_5690_ == 0)
{
lean_object* v_unused_5691_; 
v_unused_5691_ = lean_ctor_get(v___y_5680_, 0);
lean_dec(v_unused_5691_);
v___x_5684_ = v___y_5680_;
v_isShared_5685_ = v_isSharedCheck_5690_;
goto v_resetjp_5683_;
}
else
{
lean_inc(v_a_5682_);
lean_dec(v___y_5680_);
v___x_5684_ = lean_box(0);
v_isShared_5685_ = v_isSharedCheck_5690_;
goto v_resetjp_5683_;
}
v_resetjp_5683_:
{
lean_object* v_a_5686_; lean_object* v___x_5688_; 
v_a_5686_ = lean_ctor_get(v_a_5681_, 0);
lean_inc(v_a_5686_);
lean_dec_ref_known(v_a_5681_, 1);
if (v_isShared_5685_ == 0)
{
lean_ctor_set(v___x_5684_, 0, v_a_5686_);
v___x_5688_ = v___x_5684_;
goto v_reusejp_5687_;
}
else
{
lean_object* v_reuseFailAlloc_5689_; 
v_reuseFailAlloc_5689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5689_, 0, v_a_5686_);
lean_ctor_set(v_reuseFailAlloc_5689_, 1, v_a_5682_);
v___x_5688_ = v_reuseFailAlloc_5689_;
goto v_reusejp_5687_;
}
v_reusejp_5687_:
{
return v___x_5688_;
}
}
}
else
{
lean_object* v_a_5692_; lean_object* v_a_5693_; lean_object* v___x_5694_; 
v_a_5692_ = lean_ctor_get(v___y_5680_, 1);
lean_inc(v_a_5692_);
lean_dec_ref_known(v___y_5680_, 2);
v_a_5693_ = lean_ctor_get(v_a_5681_, 0);
lean_inc(v_a_5693_);
lean_dec_ref_known(v_a_5681_, 1);
v___x_5694_ = lean_nat_add(v_a_5668_, v___x_5678_);
lean_dec(v_a_5668_);
v_a_5668_ = v___x_5694_;
v_b_5669_ = v_a_5693_;
v___y_5671_ = v_a_5692_;
goto _start;
}
}
else
{
lean_object* v_a_5696_; lean_object* v_a_5697_; lean_object* v___x_5699_; uint8_t v_isShared_5700_; uint8_t v_isSharedCheck_5704_; 
lean_dec(v_a_5668_);
v_a_5696_ = lean_ctor_get(v___y_5680_, 0);
v_a_5697_ = lean_ctor_get(v___y_5680_, 1);
v_isSharedCheck_5704_ = !lean_is_exclusive(v___y_5680_);
if (v_isSharedCheck_5704_ == 0)
{
v___x_5699_ = v___y_5680_;
v_isShared_5700_ = v_isSharedCheck_5704_;
goto v_resetjp_5698_;
}
else
{
lean_inc(v_a_5697_);
lean_inc(v_a_5696_);
lean_dec(v___y_5680_);
v___x_5699_ = lean_box(0);
v_isShared_5700_ = v_isSharedCheck_5704_;
goto v_resetjp_5698_;
}
v_resetjp_5698_:
{
lean_object* v___x_5702_; 
if (v_isShared_5700_ == 0)
{
v___x_5702_ = v___x_5699_;
goto v_reusejp_5701_;
}
else
{
lean_object* v_reuseFailAlloc_5703_; 
v_reuseFailAlloc_5703_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5703_, 0, v_a_5696_);
lean_ctor_set(v_reuseFailAlloc_5703_, 1, v_a_5697_);
v___x_5702_ = v_reuseFailAlloc_5703_;
goto v_reusejp_5701_;
}
v_reusejp_5701_:
{
return v___x_5702_;
}
}
}
}
}
else
{
lean_object* v_a_5723_; lean_object* v_a_5724_; lean_object* v___x_5726_; uint8_t v_isShared_5727_; uint8_t v_isSharedCheck_5731_; 
lean_dec_ref(v_b_5669_);
lean_dec(v_a_5668_);
v_a_5723_ = lean_ctor_get(v___x_5675_, 0);
v_a_5724_ = lean_ctor_get(v___x_5675_, 1);
v_isSharedCheck_5731_ = !lean_is_exclusive(v___x_5675_);
if (v_isSharedCheck_5731_ == 0)
{
v___x_5726_ = v___x_5675_;
v_isShared_5727_ = v_isSharedCheck_5731_;
goto v_resetjp_5725_;
}
else
{
lean_inc(v_a_5724_);
lean_inc(v_a_5723_);
lean_dec(v___x_5675_);
v___x_5726_ = lean_box(0);
v_isShared_5727_ = v_isSharedCheck_5731_;
goto v_resetjp_5725_;
}
v_resetjp_5725_:
{
lean_object* v___x_5729_; 
if (v_isShared_5727_ == 0)
{
v___x_5729_ = v___x_5726_;
goto v_reusejp_5728_;
}
else
{
lean_object* v_reuseFailAlloc_5730_; 
v_reuseFailAlloc_5730_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5730_, 0, v_a_5723_);
lean_ctor_set(v_reuseFailAlloc_5730_, 1, v_a_5724_);
v___x_5729_ = v_reuseFailAlloc_5730_;
goto v_reusejp_5728_;
}
v_reusejp_5728_:
{
return v___x_5729_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___boxed(lean_object* v_upperBound_5732_, lean_object* v_stxs_5733_, lean_object* v___x_5734_, lean_object* v_a_5735_, lean_object* v_b_5736_, lean_object* v___y_5737_, lean_object* v___y_5738_){
_start:
{
lean_object* v_res_5739_; 
v_res_5739_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v_upperBound_5732_, v_stxs_5733_, v___x_5734_, v_a_5735_, v_b_5736_, v___y_5737_, v___y_5738_);
lean_dec_ref(v___y_5737_);
lean_dec(v___x_5734_);
lean_dec_ref(v_stxs_5733_);
lean_dec(v_upperBound_5732_);
return v_res_5739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines(lean_object* v_stxs_5742_, lean_object* v_a_5743_, lean_object* v_a_5744_){
_start:
{
lean_object* v___x_5745_; lean_object* v___x_5746_; uint8_t v___x_5747_; 
v___x_5745_ = lean_array_get_size(v_stxs_5742_);
v___x_5746_ = lean_unsigned_to_nat(1u);
v___x_5747_ = lean_nat_dec_eq(v___x_5745_, v___x_5746_);
if (v___x_5747_ == 0)
{
lean_object* v___x_5748_; lean_object* v_acc_5749_; lean_object* v___x_5750_; 
v___x_5748_ = lean_unsigned_to_nat(0u);
v_acc_5749_ = ((lean_object*)(l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0));
v___x_5750_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v___x_5745_, v_stxs_5742_, v___x_5745_, v___x_5748_, v_acc_5749_, v_a_5743_, v_a_5744_);
if (lean_ptr_tag(v___x_5750_) == 0)
{
lean_object* v_a_5751_; lean_object* v_a_5752_; lean_object* v___x_5754_; uint8_t v_isShared_5755_; uint8_t v_isSharedCheck_5760_; 
v_a_5751_ = lean_ctor_get(v___x_5750_, 0);
v_a_5752_ = lean_ctor_get(v___x_5750_, 1);
v_isSharedCheck_5760_ = !lean_is_exclusive(v___x_5750_);
if (v_isSharedCheck_5760_ == 0)
{
v___x_5754_ = v___x_5750_;
v_isShared_5755_ = v_isSharedCheck_5760_;
goto v_resetjp_5753_;
}
else
{
lean_inc(v_a_5752_);
lean_inc(v_a_5751_);
lean_dec(v___x_5750_);
v___x_5754_ = lean_box(0);
v_isShared_5755_ = v_isSharedCheck_5760_;
goto v_resetjp_5753_;
}
v_resetjp_5753_:
{
lean_object* v___x_5756_; lean_object* v___x_5758_; 
v___x_5756_ = l_Lean_Fmt_TaggedDoc_join(v_a_5751_);
if (v_isShared_5755_ == 0)
{
lean_ctor_set(v___x_5754_, 0, v___x_5756_);
v___x_5758_ = v___x_5754_;
goto v_reusejp_5757_;
}
else
{
lean_object* v_reuseFailAlloc_5759_; 
v_reuseFailAlloc_5759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5759_, 0, v___x_5756_);
lean_ctor_set(v_reuseFailAlloc_5759_, 1, v_a_5752_);
v___x_5758_ = v_reuseFailAlloc_5759_;
goto v_reusejp_5757_;
}
v_reusejp_5757_:
{
return v___x_5758_;
}
}
}
else
{
lean_object* v_a_5761_; lean_object* v_a_5762_; lean_object* v___x_5764_; uint8_t v_isShared_5765_; uint8_t v_isSharedCheck_5769_; 
v_a_5761_ = lean_ctor_get(v___x_5750_, 0);
v_a_5762_ = lean_ctor_get(v___x_5750_, 1);
v_isSharedCheck_5769_ = !lean_is_exclusive(v___x_5750_);
if (v_isSharedCheck_5769_ == 0)
{
v___x_5764_ = v___x_5750_;
v_isShared_5765_ = v_isSharedCheck_5769_;
goto v_resetjp_5763_;
}
else
{
lean_inc(v_a_5762_);
lean_inc(v_a_5761_);
lean_dec(v___x_5750_);
v___x_5764_ = lean_box(0);
v_isShared_5765_ = v_isSharedCheck_5769_;
goto v_resetjp_5763_;
}
v_resetjp_5763_:
{
lean_object* v___x_5767_; 
if (v_isShared_5765_ == 0)
{
v___x_5767_ = v___x_5764_;
goto v_reusejp_5766_;
}
else
{
lean_object* v_reuseFailAlloc_5768_; 
v_reuseFailAlloc_5768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5768_, 0, v_a_5761_);
lean_ctor_set(v_reuseFailAlloc_5768_, 1, v_a_5762_);
v___x_5767_ = v_reuseFailAlloc_5768_;
goto v_reusejp_5766_;
}
v_reusejp_5766_:
{
return v___x_5767_;
}
}
}
}
else
{
lean_object* v___x_5770_; lean_object* v___x_5771_; lean_object* v___x_5772_; lean_object* v___x_5773_; 
v___x_5770_ = lean_box(0);
v___x_5771_ = lean_unsigned_to_nat(0u);
v___x_5772_ = lean_array_get_borrowed(v___x_5770_, v_stxs_5742_, v___x_5771_);
lean_inc(v___x_5772_);
v___x_5773_ = l_Lean_Fmt_fmt(v___x_5772_, v_a_5743_, v_a_5744_);
return v___x_5773_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___boxed(lean_object* v_stxs_5774_, lean_object* v_a_5775_, lean_object* v_a_5776_){
_start:
{
lean_object* v_res_5777_; 
v_res_5777_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines(v_stxs_5774_, v_a_5775_, v_a_5776_);
lean_dec_ref(v_a_5775_);
lean_dec_ref(v_stxs_5774_);
return v_res_5777_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0(lean_object* v_upperBound_5778_, lean_object* v_stxs_5779_, lean_object* v___x_5780_, lean_object* v_inst_5781_, lean_object* v_R_5782_, lean_object* v_a_5783_, lean_object* v_b_5784_, lean_object* v_c_5785_, lean_object* v___y_5786_, lean_object* v___y_5787_){
_start:
{
lean_object* v___x_5788_; 
v___x_5788_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v_upperBound_5778_, v_stxs_5779_, v___x_5780_, v_a_5783_, v_b_5784_, v___y_5786_, v___y_5787_);
return v___x_5788_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___boxed(lean_object* v_upperBound_5789_, lean_object* v_stxs_5790_, lean_object* v___x_5791_, lean_object* v_inst_5792_, lean_object* v_R_5793_, lean_object* v_a_5794_, lean_object* v_b_5795_, lean_object* v_c_5796_, lean_object* v___y_5797_, lean_object* v___y_5798_){
_start:
{
lean_object* v_res_5799_; 
v_res_5799_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0(v_upperBound_5789_, v_stxs_5790_, v___x_5791_, v_inst_5792_, v_R_5793_, v_a_5794_, v_b_5795_, v_c_5796_, v___y_5797_, v___y_5798_);
lean_dec_ref(v___y_5797_);
lean_dec(v___x_5791_);
lean_dec_ref(v_stxs_5790_);
lean_dec(v_upperBound_5789_);
return v_res_5799_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(lean_object* v_comments_5800_, lean_object* v_out_5801_, lean_object* v_a_5802_){
_start:
{
lean_object* v___x_5803_; uint8_t v___x_5804_; 
v___x_5803_ = lean_array_get_size(v_comments_5800_);
v___x_5804_ = lean_nat_dec_lt(v_a_5802_, v___x_5803_);
if (v___x_5804_ == 0)
{
return v_a_5802_;
}
else
{
lean_object* v___x_5805_; lean_object* v_originalWhitespaceRange_5806_; lean_object* v_stop_5807_; uint8_t v___x_5808_; 
v___x_5805_ = lean_array_fget_borrowed(v_comments_5800_, v_a_5802_);
v_originalWhitespaceRange_5806_ = lean_ctor_get(v___x_5805_, 1);
v_stop_5807_ = lean_ctor_get(v_originalWhitespaceRange_5806_, 1);
v___x_5808_ = lean_nat_dec_lt(v_out_5801_, v_stop_5807_);
if (v___x_5808_ == 0)
{
lean_object* v___x_5809_; lean_object* v___x_5810_; 
v___x_5809_ = lean_unsigned_to_nat(1u);
v___x_5810_ = lean_nat_add(v_a_5802_, v___x_5809_);
lean_dec(v_a_5802_);
v_a_5802_ = v___x_5810_;
goto _start;
}
else
{
return v_a_5802_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg___boxed(lean_object* v_comments_5812_, lean_object* v_out_5813_, lean_object* v_a_5814_){
_start:
{
lean_object* v_res_5815_; 
v_res_5815_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_5812_, v_out_5813_, v_a_5814_);
lean_dec(v_out_5813_);
lean_dec_ref(v_comments_5812_);
return v_res_5815_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_5816_, lean_object* v_x_5817_){
_start:
{
if (!lean_is_scalar(v_x_5817_))
{
lean_object* v_key_5818_; lean_object* v_value_5819_; lean_object* v_tail_5820_; lean_object* v___x_5822_; uint8_t v_isShared_5823_; uint8_t v_isSharedCheck_5843_; 
v_key_5818_ = lean_ctor_get(v_x_5817_, 0);
v_value_5819_ = lean_ctor_get(v_x_5817_, 1);
v_tail_5820_ = lean_ctor_get(v_x_5817_, 2);
v_isSharedCheck_5843_ = !lean_is_exclusive(v_x_5817_);
if (v_isSharedCheck_5843_ == 0)
{
v___x_5822_ = v_x_5817_;
v_isShared_5823_ = v_isSharedCheck_5843_;
goto v_resetjp_5821_;
}
else
{
lean_inc(v_tail_5820_);
lean_inc(v_value_5819_);
lean_inc(v_key_5818_);
lean_dec(v_x_5817_);
v___x_5822_ = lean_box(0);
v_isShared_5823_ = v_isSharedCheck_5843_;
goto v_resetjp_5821_;
}
v_resetjp_5821_:
{
lean_object* v___x_5824_; uint64_t v___x_5825_; uint64_t v___x_5826_; uint64_t v___x_5827_; uint64_t v_fold_5828_; uint64_t v___x_5829_; uint64_t v___x_5830_; uint64_t v___x_5831_; size_t v___x_5832_; size_t v___x_5833_; size_t v___x_5834_; size_t v___x_5835_; size_t v___x_5836_; lean_object* v___x_5837_; lean_object* v___x_5839_; 
v___x_5824_ = lean_array_get_size(v_x_5816_);
v___x_5825_ = lean_uint64_of_nat(v_key_5818_);
v___x_5826_ = 32ULL;
v___x_5827_ = lean_uint64_shift_right(v___x_5825_, v___x_5826_);
v_fold_5828_ = lean_uint64_xor(v___x_5825_, v___x_5827_);
v___x_5829_ = 16ULL;
v___x_5830_ = lean_uint64_shift_right(v_fold_5828_, v___x_5829_);
v___x_5831_ = lean_uint64_xor(v_fold_5828_, v___x_5830_);
v___x_5832_ = lean_uint64_to_usize(v___x_5831_);
v___x_5833_ = lean_usize_of_nat(v___x_5824_);
v___x_5834_ = ((size_t)1ULL);
v___x_5835_ = lean_usize_sub(v___x_5833_, v___x_5834_);
v___x_5836_ = lean_usize_land(v___x_5832_, v___x_5835_);
v___x_5837_ = lean_array_uget_borrowed(v_x_5816_, v___x_5836_);
lean_inc(v___x_5837_);
if (v_isShared_5823_ == 0)
{
lean_ctor_set(v___x_5822_, 2, v___x_5837_);
v___x_5839_ = v___x_5822_;
goto v_reusejp_5838_;
}
else
{
lean_object* v_reuseFailAlloc_5842_; 
v_reuseFailAlloc_5842_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5842_, 0, v_key_5818_);
lean_ctor_set(v_reuseFailAlloc_5842_, 1, v_value_5819_);
lean_ctor_set(v_reuseFailAlloc_5842_, 2, v___x_5837_);
v___x_5839_ = v_reuseFailAlloc_5842_;
goto v_reusejp_5838_;
}
v_reusejp_5838_:
{
lean_object* v___x_5840_; 
v___x_5840_ = lean_array_uset(v_x_5816_, v___x_5836_, v___x_5839_);
v_x_5816_ = v___x_5840_;
v_x_5817_ = v_tail_5820_;
goto _start;
}
}
}
else
{
return v_x_5816_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(lean_object* v_i_5844_, lean_object* v_source_5845_, lean_object* v_target_5846_){
_start:
{
lean_object* v___x_5847_; uint8_t v___x_5848_; 
v___x_5847_ = lean_array_get_size(v_source_5845_);
v___x_5848_ = lean_nat_dec_lt(v_i_5844_, v___x_5847_);
if (v___x_5848_ == 0)
{
lean_dec_ref(v_source_5845_);
lean_dec(v_i_5844_);
return v_target_5846_;
}
else
{
lean_object* v_xs_5849_; lean_object* v_es_5850_; lean_object* v___x_5851_; lean_object* v_source_5852_; lean_object* v_target_5853_; lean_object* v___x_5854_; lean_object* v___x_5855_; 
v_xs_5849_ = lean_ensure_exclusive_array(v_source_5845_);
v_es_5850_ = lean_array_fget_borrowed(v_xs_5849_, v_i_5844_);
v___x_5851_ = lean_box(0);
v_source_5852_ = lean_array_fset_exclusive_no_dec(v_xs_5849_, v_i_5844_, v___x_5851_);
v_target_5853_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(v_target_5846_, v_es_5850_);
v___x_5854_ = lean_unsigned_to_nat(1u);
v___x_5855_ = lean_nat_add(v_i_5844_, v___x_5854_);
lean_dec(v_i_5844_);
v_i_5844_ = v___x_5855_;
v_source_5845_ = v_source_5852_;
v_target_5846_ = v_target_5853_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(lean_object* v_data_5857_){
_start:
{
lean_object* v___x_5858_; lean_object* v___x_5859_; lean_object* v_nbuckets_5860_; lean_object* v___x_5861_; lean_object* v___x_5862_; lean_object* v___x_5863_; lean_object* v___x_5864_; lean_object* v___x_5865_; 
v___x_5858_ = lean_array_get_size(v_data_5857_);
v___x_5859_ = lean_unsigned_to_nat(2u);
v_nbuckets_5860_ = lean_nat_mul(v___x_5858_, v___x_5859_);
v___x_5861_ = lean_unsigned_to_nat(0u);
v___x_5862_ = lean_box(0);
v___x_5863_ = lean_mk_array(v_nbuckets_5860_, v___x_5862_);
v___x_5864_ = lean_array_propagate_mark(v_data_5857_, v___x_5863_);
v___x_5865_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(v___x_5861_, v_data_5857_, v___x_5864_);
return v___x_5865_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(lean_object* v_a_5866_, lean_object* v_x_5867_){
_start:
{
if (!lean_is_scalar(v_x_5867_))
{
lean_object* v_key_5869_; lean_object* v_tail_5870_; uint8_t v___x_5871_; 
v_key_5869_ = lean_ctor_get(v_x_5867_, 0);
v_tail_5870_ = lean_ctor_get(v_x_5867_, 2);
v___x_5871_ = lean_nat_dec_eq(v_key_5869_, v_a_5866_);
if (v___x_5871_ == 0)
{
v_x_5867_ = v_tail_5870_;
goto _start;
}
else
{
return v___x_5871_;
}
}
else
{
uint8_t v___x_5868_; 
v___x_5868_ = 0;
return v___x_5868_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg___boxed(lean_object* v_a_5873_, lean_object* v_x_5874_){
_start:
{
uint8_t v_res_5875_; lean_object* v_r_5876_; 
v_res_5875_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5873_, v_x_5874_);
lean_dec(v_x_5874_);
lean_dec(v_a_5873_);
v_r_5876_ = lean_box(v_res_5875_);
return v_r_5876_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(lean_object* v_x_5879_){
_start:
{
if (!lean_is_scalar(v_x_5879_))
{
lean_object* v_val_5881_; lean_object* v___x_5883_; uint8_t v_isShared_5884_; uint8_t v_isSharedCheck_5890_; 
v_val_5881_ = lean_ctor_get(v_x_5879_, 0);
v_isSharedCheck_5890_ = !lean_is_exclusive(v_x_5879_);
if (v_isSharedCheck_5890_ == 0)
{
v___x_5883_ = v_x_5879_;
v_isShared_5884_ = v_isSharedCheck_5890_;
goto v_resetjp_5882_;
}
else
{
lean_inc(v_val_5881_);
lean_dec(v_x_5879_);
v___x_5883_ = lean_box(0);
v_isShared_5884_ = v_isSharedCheck_5890_;
goto v_resetjp_5882_;
}
v_resetjp_5882_:
{
lean_object* v___x_5885_; lean_object* v___x_5886_; lean_object* v___x_5888_; 
v___x_5885_ = lean_unsigned_to_nat(1u);
v___x_5886_ = lean_nat_add(v_val_5881_, v___x_5885_);
lean_dec(v_val_5881_);
if (v_isShared_5884_ == 0)
{
lean_ctor_set(v___x_5883_, 0, v___x_5886_);
v___x_5888_ = v___x_5883_;
goto v_reusejp_5887_;
}
else
{
lean_object* v_reuseFailAlloc_5889_; 
v_reuseFailAlloc_5889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5889_, 0, v___x_5886_);
v___x_5888_ = v_reuseFailAlloc_5889_;
goto v_reusejp_5887_;
}
v_reusejp_5887_:
{
return v___x_5888_;
}
}
}
else
{
lean_object* v___x_5880_; 
v___x_5880_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0___closed__0));
return v___x_5880_;
}
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0(void){
_start:
{
lean_object* v___x_5891_; lean_object* v___x_5892_; 
v___x_5891_ = lean_box(0);
v___x_5892_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(v___x_5891_);
return v___x_5892_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(lean_object* v_a_5893_, lean_object* v_x_5894_){
_start:
{
if (!lean_is_scalar(v_x_5894_))
{
lean_object* v_key_5898_; lean_object* v_value_5899_; lean_object* v_tail_5900_; lean_object* v___x_5902_; uint8_t v_isShared_5903_; uint8_t v_isSharedCheck_5915_; 
v_key_5898_ = lean_ctor_get(v_x_5894_, 0);
v_value_5899_ = lean_ctor_get(v_x_5894_, 1);
v_tail_5900_ = lean_ctor_get(v_x_5894_, 2);
v_isSharedCheck_5915_ = !lean_is_exclusive(v_x_5894_);
if (v_isSharedCheck_5915_ == 0)
{
v___x_5902_ = v_x_5894_;
v_isShared_5903_ = v_isSharedCheck_5915_;
goto v_resetjp_5901_;
}
else
{
lean_inc(v_tail_5900_);
lean_inc(v_value_5899_);
lean_inc(v_key_5898_);
lean_dec(v_x_5894_);
v___x_5902_ = lean_box(0);
v_isShared_5903_ = v_isSharedCheck_5915_;
goto v_resetjp_5901_;
}
v_resetjp_5901_:
{
uint8_t v___x_5904_; 
v___x_5904_ = lean_nat_dec_eq(v_key_5898_, v_a_5893_);
if (v___x_5904_ == 0)
{
lean_object* v_tail_5905_; lean_object* v___x_5907_; 
v_tail_5905_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(v_a_5893_, v_tail_5900_);
if (v_isShared_5903_ == 0)
{
lean_ctor_set(v___x_5902_, 2, v_tail_5905_);
v___x_5907_ = v___x_5902_;
goto v_reusejp_5906_;
}
else
{
lean_object* v_reuseFailAlloc_5908_; 
v_reuseFailAlloc_5908_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5908_, 0, v_key_5898_);
lean_ctor_set(v_reuseFailAlloc_5908_, 1, v_value_5899_);
lean_ctor_set(v_reuseFailAlloc_5908_, 2, v_tail_5905_);
v___x_5907_ = v_reuseFailAlloc_5908_;
goto v_reusejp_5906_;
}
v_reusejp_5906_:
{
return v___x_5907_;
}
}
else
{
lean_object* v___x_5909_; lean_object* v___x_5910_; lean_object* v_val_5911_; lean_object* v___x_5913_; 
lean_dec(v_key_5898_);
v___x_5909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5909_, 0, v_value_5899_);
v___x_5910_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(v___x_5909_);
v_val_5911_ = lean_ctor_get(v___x_5910_, 0);
lean_inc(v_val_5911_);
lean_dec(v___x_5910_);
if (v_isShared_5903_ == 0)
{
lean_ctor_set(v___x_5902_, 1, v_val_5911_);
lean_ctor_set(v___x_5902_, 0, v_a_5893_);
v___x_5913_ = v___x_5902_;
goto v_reusejp_5912_;
}
else
{
lean_object* v_reuseFailAlloc_5914_; 
v_reuseFailAlloc_5914_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5914_, 0, v_a_5893_);
lean_ctor_set(v_reuseFailAlloc_5914_, 1, v_val_5911_);
lean_ctor_set(v_reuseFailAlloc_5914_, 2, v_tail_5900_);
v___x_5913_ = v_reuseFailAlloc_5914_;
goto v_reusejp_5912_;
}
v_reusejp_5912_:
{
return v___x_5913_;
}
}
}
}
else
{
lean_object* v___x_5895_; lean_object* v_val_5896_; lean_object* v___x_5897_; 
v___x_5895_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0, &l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0_once, _init_l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0);
v_val_5896_ = lean_ctor_get(v___x_5895_, 0);
lean_inc(v_val_5896_);
v___x_5897_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5897_, 0, v_a_5893_);
lean_ctor_set(v___x_5897_, 1, v_val_5896_);
lean_ctor_set(v___x_5897_, 2, v_x_5894_);
return v___x_5897_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1(lean_object* v_m_5916_, lean_object* v_a_5917_){
_start:
{
lean_object* v_size_5918_; lean_object* v_buckets_5919_; lean_object* v___x_5921_; uint8_t v_isShared_5922_; uint8_t v_isSharedCheck_5967_; 
v_size_5918_ = lean_ctor_get(v_m_5916_, 0);
v_buckets_5919_ = lean_ctor_get(v_m_5916_, 1);
v_isSharedCheck_5967_ = !lean_is_exclusive(v_m_5916_);
if (v_isSharedCheck_5967_ == 0)
{
v___x_5921_ = v_m_5916_;
v_isShared_5922_ = v_isSharedCheck_5967_;
goto v_resetjp_5920_;
}
else
{
lean_inc(v_buckets_5919_);
lean_inc(v_size_5918_);
lean_dec(v_m_5916_);
v___x_5921_ = lean_box(0);
v_isShared_5922_ = v_isSharedCheck_5967_;
goto v_resetjp_5920_;
}
v_resetjp_5920_:
{
lean_object* v___x_5923_; uint64_t v___x_5924_; uint64_t v___x_5925_; uint64_t v___x_5926_; uint64_t v_fold_5927_; uint64_t v___x_5928_; uint64_t v___x_5929_; uint64_t v___x_5930_; size_t v___x_5931_; size_t v___x_5932_; size_t v___x_5933_; size_t v___x_5934_; size_t v___x_5935_; lean_object* v_bkt_5936_; uint8_t v___x_5937_; 
v___x_5923_ = lean_array_get_size(v_buckets_5919_);
v___x_5924_ = lean_uint64_of_nat(v_a_5917_);
v___x_5925_ = 32ULL;
v___x_5926_ = lean_uint64_shift_right(v___x_5924_, v___x_5925_);
v_fold_5927_ = lean_uint64_xor(v___x_5924_, v___x_5926_);
v___x_5928_ = 16ULL;
v___x_5929_ = lean_uint64_shift_right(v_fold_5927_, v___x_5928_);
v___x_5930_ = lean_uint64_xor(v_fold_5927_, v___x_5929_);
v___x_5931_ = lean_uint64_to_usize(v___x_5930_);
v___x_5932_ = lean_usize_of_nat(v___x_5923_);
v___x_5933_ = ((size_t)1ULL);
v___x_5934_ = lean_usize_sub(v___x_5932_, v___x_5933_);
v___x_5935_ = lean_usize_land(v___x_5931_, v___x_5934_);
v_bkt_5936_ = lean_array_uget_borrowed(v_buckets_5919_, v___x_5935_);
v___x_5937_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5917_, v_bkt_5936_);
if (v___x_5937_ == 0)
{
lean_object* v___x_5938_; lean_object* v_size_x27_5939_; lean_object* v___x_5940_; lean_object* v_buckets_x27_5941_; lean_object* v___x_5942_; lean_object* v___x_5943_; lean_object* v___x_5944_; lean_object* v___x_5945_; lean_object* v___x_5946_; uint8_t v___x_5947_; 
v___x_5938_ = lean_unsigned_to_nat(1u);
v_size_x27_5939_ = lean_nat_add(v_size_5918_, v___x_5938_);
lean_dec(v_size_5918_);
lean_inc(v_bkt_5936_);
v___x_5940_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5940_, 0, v_a_5917_);
lean_ctor_set(v___x_5940_, 1, v___x_5938_);
lean_ctor_set(v___x_5940_, 2, v_bkt_5936_);
v_buckets_x27_5941_ = lean_array_uset(v_buckets_5919_, v___x_5935_, v___x_5940_);
v___x_5942_ = lean_unsigned_to_nat(4u);
v___x_5943_ = lean_nat_mul(v_size_x27_5939_, v___x_5942_);
v___x_5944_ = lean_unsigned_to_nat(3u);
v___x_5945_ = lean_nat_div(v___x_5943_, v___x_5944_);
lean_dec(v___x_5943_);
v___x_5946_ = lean_array_get_size(v_buckets_x27_5941_);
v___x_5947_ = lean_nat_dec_le(v___x_5945_, v___x_5946_);
lean_dec(v___x_5945_);
if (v___x_5947_ == 0)
{
lean_object* v_val_5948_; lean_object* v___x_5950_; 
v_val_5948_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(v_buckets_x27_5941_);
if (v_isShared_5922_ == 0)
{
lean_ctor_set(v___x_5921_, 1, v_val_5948_);
lean_ctor_set(v___x_5921_, 0, v_size_x27_5939_);
v___x_5950_ = v___x_5921_;
goto v_reusejp_5949_;
}
else
{
lean_object* v_reuseFailAlloc_5951_; 
v_reuseFailAlloc_5951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5951_, 0, v_size_x27_5939_);
lean_ctor_set(v_reuseFailAlloc_5951_, 1, v_val_5948_);
v___x_5950_ = v_reuseFailAlloc_5951_;
goto v_reusejp_5949_;
}
v_reusejp_5949_:
{
return v___x_5950_;
}
}
else
{
lean_object* v___x_5953_; 
if (v_isShared_5922_ == 0)
{
lean_ctor_set(v___x_5921_, 1, v_buckets_x27_5941_);
lean_ctor_set(v___x_5921_, 0, v_size_x27_5939_);
v___x_5953_ = v___x_5921_;
goto v_reusejp_5952_;
}
else
{
lean_object* v_reuseFailAlloc_5954_; 
v_reuseFailAlloc_5954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5954_, 0, v_size_x27_5939_);
lean_ctor_set(v_reuseFailAlloc_5954_, 1, v_buckets_x27_5941_);
v___x_5953_ = v_reuseFailAlloc_5954_;
goto v_reusejp_5952_;
}
v_reusejp_5952_:
{
return v___x_5953_;
}
}
}
else
{
lean_object* v___x_5955_; lean_object* v_buckets_x27_5956_; lean_object* v_bkt_x27_5957_; lean_object* v___y_5959_; uint8_t v___x_5964_; 
lean_inc(v_bkt_5936_);
v___x_5955_ = lean_box(0);
v_buckets_x27_5956_ = lean_array_uset(v_buckets_5919_, v___x_5935_, v___x_5955_);
lean_inc(v_a_5917_);
v_bkt_x27_5957_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(v_a_5917_, v_bkt_5936_);
v___x_5964_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5917_, v_bkt_x27_5957_);
lean_dec(v_a_5917_);
if (v___x_5964_ == 0)
{
lean_object* v___x_5965_; lean_object* v___x_5966_; 
v___x_5965_ = lean_unsigned_to_nat(1u);
v___x_5966_ = lean_nat_sub(v_size_5918_, v___x_5965_);
lean_dec(v_size_5918_);
v___y_5959_ = v___x_5966_;
goto v___jp_5958_;
}
else
{
v___y_5959_ = v_size_5918_;
goto v___jp_5958_;
}
v___jp_5958_:
{
lean_object* v___x_5960_; lean_object* v___x_5962_; 
v___x_5960_ = lean_array_uset(v_buckets_x27_5956_, v___x_5935_, v_bkt_x27_5957_);
if (v_isShared_5922_ == 0)
{
lean_ctor_set(v___x_5921_, 1, v___x_5960_);
lean_ctor_set(v___x_5921_, 0, v___y_5959_);
v___x_5962_ = v___x_5921_;
goto v_reusejp_5961_;
}
else
{
lean_object* v_reuseFailAlloc_5963_; 
v_reuseFailAlloc_5963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5963_, 0, v___y_5959_);
lean_ctor_set(v_reuseFailAlloc_5963_, 1, v___x_5960_);
v___x_5962_ = v_reuseFailAlloc_5963_;
goto v_reusejp_5961_;
}
v_reusejp_5961_:
{
return v___x_5962_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(lean_object* v_fst_5968_, lean_object* v___x_5969_, lean_object* v_____r_5970_){
_start:
{
lean_object* v___x_5971_; lean_object* v___x_5972_; lean_object* v___x_5973_; 
lean_inc(v___x_5969_);
v___x_5971_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1(v_fst_5968_, v___x_5969_);
v___x_5972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5972_, 0, v___x_5971_);
lean_ctor_set(v___x_5972_, 1, v___x_5969_);
v___x_5973_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5973_, 0, v___x_5972_);
return v___x_5973_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(lean_object* v_comments_5974_, lean_object* v_whitespace_5975_, lean_object* v_a_5976_, lean_object* v_b_5977_){
_start:
{
lean_object* v_str_5978_; lean_object* v_startInclusive_5979_; lean_object* v_endExclusive_5980_; lean_object* v___x_5981_; uint8_t v_decide_5982_; 
v_str_5978_ = lean_ctor_get(v_whitespace_5975_, 0);
v_startInclusive_5979_ = lean_ctor_get(v_whitespace_5975_, 1);
v_endExclusive_5980_ = lean_ctor_get(v_whitespace_5975_, 2);
v___x_5981_ = lean_nat_sub(v_endExclusive_5980_, v_startInclusive_5979_);
v_decide_5982_ = lean_nat_dec_eq(v_a_5976_, v___x_5981_);
lean_dec(v___x_5981_);
if (v_decide_5982_ == 0)
{
uint32_t v___x_5983_; lean_object* v___x_5984_; uint32_t v___x_5985_; uint8_t v___x_5986_; 
v___x_5983_ = 10;
v___x_5984_ = lean_nat_add(v_startInclusive_5979_, v_a_5976_);
v___x_5985_ = lean_string_utf8_get_fast(v_str_5978_, v___x_5984_);
v___x_5986_ = lean_uint32_dec_eq(v___x_5985_, v___x_5983_);
if (v___x_5986_ == 0)
{
lean_object* v___x_5987_; lean_object* v___x_5988_; 
lean_dec(v_a_5976_);
v___x_5987_ = lean_string_utf8_next_fast(v_str_5978_, v___x_5984_);
lean_dec(v___x_5984_);
v___x_5988_ = lean_nat_sub(v___x_5987_, v_startInclusive_5979_);
v_a_5976_ = v___x_5988_;
goto _start;
}
else
{
lean_object* v_fst_5990_; lean_object* v_snd_5991_; lean_object* v___x_5993_; uint8_t v_isShared_5994_; uint8_t v_isSharedCheck_6017_; 
v_fst_5990_ = lean_ctor_get(v_b_5977_, 0);
v_snd_5991_ = lean_ctor_get(v_b_5977_, 1);
v_isSharedCheck_6017_ = !lean_is_exclusive(v_b_5977_);
if (v_isSharedCheck_6017_ == 0)
{
v___x_5993_ = v_b_5977_;
v_isShared_5994_ = v_isSharedCheck_6017_;
goto v_resetjp_5992_;
}
else
{
lean_inc(v_snd_5991_);
lean_inc(v_fst_5990_);
lean_dec(v_b_5977_);
v___x_5993_ = lean_box(0);
v_isShared_5994_ = v_isSharedCheck_6017_;
goto v_resetjp_5992_;
}
v_resetjp_5992_:
{
lean_object* v___x_5995_; lean_object* v___x_5996_; lean_object* v___x_5997_; lean_object* v_val_5999_; lean_object* v___x_6003_; lean_object* v___x_6004_; uint8_t v___x_6005_; 
v___x_5995_ = lean_string_utf8_next_fast(v_str_5978_, v___x_5984_);
v___x_5996_ = lean_nat_sub(v___x_5995_, v___x_5984_);
v___x_5997_ = lean_nat_add(v_a_5976_, v___x_5996_);
lean_dec(v___x_5996_);
lean_dec(v_a_5976_);
v___x_6003_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_5974_, v___x_5984_, v_snd_5991_);
v___x_6004_ = lean_array_get_size(v_comments_5974_);
v___x_6005_ = lean_nat_dec_lt(v___x_6003_, v___x_6004_);
if (v___x_6005_ == 0)
{
lean_object* v___x_6006_; lean_object* v___x_6007_; 
lean_del_object(v___x_5993_);
lean_dec(v___x_5984_);
v___x_6006_ = lean_box(0);
v___x_6007_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(v_fst_5990_, v___x_6003_, v___x_6006_);
v_val_5999_ = v___x_6007_;
goto v___jp_5998_;
}
else
{
lean_object* v___x_6008_; lean_object* v_originalWhitespaceRange_6009_; uint8_t v___x_6010_; 
v___x_6008_ = lean_array_fget_borrowed(v_comments_5974_, v___x_6003_);
v_originalWhitespaceRange_6009_ = lean_ctor_get(v___x_6008_, 1);
v___x_6010_ = l_Lean_Syntax_Range_contains(v_originalWhitespaceRange_6009_, v___x_5984_, v_decide_5982_);
lean_dec(v___x_5984_);
if (v___x_6010_ == 0)
{
lean_object* v___x_6011_; lean_object* v___x_6012_; 
lean_del_object(v___x_5993_);
v___x_6011_ = lean_box(0);
v___x_6012_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(v_fst_5990_, v___x_6003_, v___x_6011_);
v_val_5999_ = v___x_6012_;
goto v___jp_5998_;
}
else
{
lean_object* v___x_6014_; 
if (v_isShared_5994_ == 0)
{
lean_ctor_set(v___x_5993_, 1, v___x_6003_);
v___x_6014_ = v___x_5993_;
goto v_reusejp_6013_;
}
else
{
lean_object* v_reuseFailAlloc_6016_; 
v_reuseFailAlloc_6016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6016_, 0, v_fst_5990_);
lean_ctor_set(v_reuseFailAlloc_6016_, 1, v___x_6003_);
v___x_6014_ = v_reuseFailAlloc_6016_;
goto v_reusejp_6013_;
}
v_reusejp_6013_:
{
v_a_5976_ = v___x_5997_;
v_b_5977_ = v___x_6014_;
goto _start;
}
}
}
v___jp_5998_:
{
if (lean_ptr_tag(v_val_5999_) == 0)
{
lean_object* v_a_6000_; 
lean_dec(v___x_5997_);
v_a_6000_ = lean_ctor_get(v_val_5999_, 0);
lean_inc(v_a_6000_);
lean_dec_ref_known(v_val_5999_, 1);
return v_a_6000_;
}
else
{
lean_object* v_a_6001_; 
v_a_6001_ = lean_ctor_get(v_val_5999_, 0);
lean_inc(v_a_6001_);
lean_dec_ref_known(v_val_5999_, 1);
v_a_5976_ = v___x_5997_;
v_b_5977_ = v_a_6001_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_a_5976_);
return v_b_5977_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___boxed(lean_object* v_comments_6018_, lean_object* v_whitespace_6019_, lean_object* v_a_6020_, lean_object* v_b_6021_){
_start:
{
lean_object* v_res_6022_; 
v_res_6022_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6018_, v_whitespace_6019_, v_a_6020_, v_b_6021_);
lean_dec_ref(v_whitespace_6019_);
lean_dec_ref(v_comments_6018_);
return v_res_6022_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0(void){
_start:
{
lean_object* v___x_6023_; lean_object* v___x_6024_; lean_object* v___x_6025_; 
v___x_6023_ = lean_box(0);
v___x_6024_ = lean_unsigned_to_nat(16u);
v___x_6025_ = lean_mk_array(v___x_6024_, v___x_6023_);
return v___x_6025_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1(void){
_start:
{
lean_object* v___x_6026_; lean_object* v_newlinePositions_6027_; lean_object* v_newlinesBeforeComment_6028_; 
v___x_6026_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0);
v_newlinePositions_6027_ = lean_unsigned_to_nat(0u);
v_newlinesBeforeComment_6028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_newlinesBeforeComment_6028_, 0, v_newlinePositions_6027_);
lean_ctor_set(v_newlinesBeforeComment_6028_, 1, v___x_6026_);
return v_newlinesBeforeComment_6028_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2(void){
_start:
{
lean_object* v_newlinePositions_6029_; lean_object* v_newlinesBeforeComment_6030_; lean_object* v___x_6031_; 
v_newlinePositions_6029_ = lean_unsigned_to_nat(0u);
v_newlinesBeforeComment_6030_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1);
v___x_6031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6031_, 0, v_newlinesBeforeComment_6030_);
lean_ctor_set(v___x_6031_, 1, v_newlinePositions_6029_);
return v___x_6031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(lean_object* v_comments_6032_, lean_object* v_whitespace_6033_){
_start:
{
lean_object* v_newlinePositions_6034_; lean_object* v___x_6035_; lean_object* v___x_6036_; lean_object* v_fst_6037_; 
v_newlinePositions_6034_ = lean_unsigned_to_nat(0u);
v___x_6035_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2);
v___x_6036_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6032_, v_whitespace_6033_, v_newlinePositions_6034_, v___x_6035_);
v_fst_6037_ = lean_ctor_get(v___x_6036_, 0);
lean_inc(v_fst_6037_);
lean_dec_ref(v___x_6036_);
return v_fst_6037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___boxed(lean_object* v_comments_6038_, lean_object* v_whitespace_6039_){
_start:
{
lean_object* v_res_6040_; 
v_res_6040_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(v_comments_6038_, v_whitespace_6039_);
lean_dec_ref(v_whitespace_6039_);
lean_dec_ref(v_comments_6038_);
return v_res_6040_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0(lean_object* v_comments_6041_, lean_object* v_out_6042_, lean_object* v_inst_6043_, lean_object* v_a_6044_){
_start:
{
lean_object* v___x_6045_; 
v___x_6045_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_6041_, v_out_6042_, v_a_6044_);
return v___x_6045_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___boxed(lean_object* v_comments_6046_, lean_object* v_out_6047_, lean_object* v_inst_6048_, lean_object* v_a_6049_){
_start:
{
lean_object* v_res_6050_; 
v_res_6050_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0(v_comments_6046_, v_out_6047_, v_inst_6048_, v_a_6049_);
lean_dec(v_out_6047_);
lean_dec_ref(v_comments_6046_);
return v_res_6050_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2(lean_object* v_comments_6051_, lean_object* v_whitespace_6052_, lean_object* v_inst_6053_, lean_object* v_R_6054_, lean_object* v_a_6055_, lean_object* v_b_6056_, lean_object* v_c_6057_){
_start:
{
lean_object* v___x_6058_; 
v___x_6058_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6051_, v_whitespace_6052_, v_a_6055_, v_b_6056_);
return v___x_6058_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___boxed(lean_object* v_comments_6059_, lean_object* v_whitespace_6060_, lean_object* v_inst_6061_, lean_object* v_R_6062_, lean_object* v_a_6063_, lean_object* v_b_6064_, lean_object* v_c_6065_){
_start:
{
lean_object* v_res_6066_; 
v_res_6066_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2(v_comments_6059_, v_whitespace_6060_, v_inst_6061_, v_R_6062_, v_a_6063_, v_b_6064_, v_c_6065_);
lean_dec_ref(v_whitespace_6060_);
lean_dec_ref(v_comments_6059_);
return v_res_6066_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1(lean_object* v_00_u03b2_6067_, lean_object* v_a_6068_, lean_object* v_x_6069_){
_start:
{
uint8_t v___x_6070_; 
v___x_6070_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_6068_, v_x_6069_);
return v___x_6070_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___boxed(lean_object* v_00_u03b2_6071_, lean_object* v_a_6072_, lean_object* v_x_6073_){
_start:
{
uint8_t v_res_6074_; lean_object* v_r_6075_; 
v_res_6074_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1(v_00_u03b2_6071_, v_a_6072_, v_x_6073_);
lean_dec(v_x_6073_);
lean_dec(v_a_6072_);
v_r_6075_ = lean_box(v_res_6074_);
return v_r_6075_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2(lean_object* v_00_u03b2_6076_, lean_object* v_data_6077_){
_start:
{
lean_object* v___x_6078_; 
v___x_6078_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(v_data_6077_);
return v___x_6078_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_6079_, lean_object* v_i_6080_, lean_object* v_source_6081_, lean_object* v_target_6082_){
_start:
{
lean_object* v___x_6083_; 
v___x_6083_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(v_i_6080_, v_source_6081_, v_target_6082_);
return v___x_6083_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_6084_, lean_object* v_x_6085_, lean_object* v_x_6086_){
_start:
{
lean_object* v___x_6087_; 
v___x_6087_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(v_x_6085_, v_x_6086_);
return v___x_6087_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg(){
_start:
{
lean_object* v___x_6091_; 
v___x_6091_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___closed__0));
return v___x_6091_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___boxed(lean_object* v___dummy_6092_){
_start:
{
lean_object* v_res_6093_; 
v_res_6093_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg();
return v_res_6093_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0(void){
_start:
{
lean_object* v___x_6094_; 
v___x_6094_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg();
return v___x_6094_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0(lean_object* v_s_6095_){
_start:
{
lean_object* v___x_6096_; 
v___x_6096_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0);
return v___x_6096_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___boxed(lean_object* v_s_6097_){
_start:
{
lean_object* v_res_6098_; 
v_res_6098_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0(v_s_6097_);
lean_dec_ref(v_s_6097_);
return v_res_6098_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(size_t v_sz_6099_, size_t v_i_6100_, lean_object* v_bs_6101_){
_start:
{
uint8_t v___x_6102_; 
v___x_6102_ = lean_usize_dec_lt(v_i_6100_, v_sz_6099_);
if (v___x_6102_ == 0)
{
return v_bs_6101_;
}
else
{
lean_object* v_v_6103_; lean_object* v_rendered_6104_; lean_object* v___x_6105_; lean_object* v_bs_x27_6106_; size_t v___x_6107_; size_t v___x_6108_; lean_object* v___x_6109_; 
v_v_6103_ = lean_array_uget_borrowed(v_bs_6101_, v_i_6100_);
v_rendered_6104_ = lean_ctor_get(v_v_6103_, 0);
lean_inc_ref(v_rendered_6104_);
v___x_6105_ = lean_unsigned_to_nat(0u);
v_bs_x27_6106_ = lean_array_uset(v_bs_6101_, v_i_6100_, v___x_6105_);
v___x_6107_ = ((size_t)1ULL);
v___x_6108_ = lean_usize_add(v_i_6100_, v___x_6107_);
v___x_6109_ = lean_array_uset(v_bs_x27_6106_, v_i_6100_, v_rendered_6104_);
v_i_6100_ = v___x_6108_;
v_bs_6101_ = v___x_6109_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2___boxed(lean_object* v_sz_6111_, lean_object* v_i_6112_, lean_object* v_bs_6113_){
_start:
{
size_t v_sz_boxed_6114_; size_t v_i_boxed_6115_; lean_object* v_res_6116_; 
v_sz_boxed_6114_ = lean_unbox_usize(v_sz_6111_);
lean_dec(v_sz_6111_);
v_i_boxed_6115_ = lean_unbox_usize(v_i_6112_);
lean_dec(v_i_6112_);
v_res_6116_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(v_sz_boxed_6114_, v_i_boxed_6115_, v_bs_6113_);
return v_res_6116_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_6117_; lean_object* v___x_6118_; lean_object* v___x_6119_; 
v___x_6117_ = lean_box(0);
v___x_6118_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6119_, 0, v___x_6118_);
lean_ctor_set(v___x_6119_, 1, v___x_6117_);
return v___x_6119_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(lean_object* v_upperBound_6120_, lean_object* v_next_6121_, lean_object* v_upperBound_6122_, lean_object* v_a_6123_, lean_object* v_b_6124_){
_start:
{
uint8_t v___x_6125_; 
v___x_6125_ = lean_nat_dec_lt(v_a_6123_, v_upperBound_6120_);
if (v___x_6125_ == 0)
{
lean_dec(v_a_6123_);
return v_b_6124_;
}
else
{
lean_object* v_fst_6126_; lean_object* v___x_6128_; uint8_t v_isShared_6129_; uint8_t v_isSharedCheck_6140_; 
v_fst_6126_ = lean_ctor_get(v_b_6124_, 0);
v_isSharedCheck_6140_ = !lean_is_exclusive(v_b_6124_);
if (v_isSharedCheck_6140_ == 0)
{
lean_object* v_unused_6141_; 
v_unused_6141_ = lean_ctor_get(v_b_6124_, 1);
lean_dec(v_unused_6141_);
v___x_6128_ = v_b_6124_;
v_isShared_6129_ = v_isSharedCheck_6140_;
goto v_resetjp_6127_;
}
else
{
lean_inc(v_fst_6126_);
lean_dec(v_b_6124_);
v___x_6128_ = lean_box(0);
v_isShared_6129_ = v_isSharedCheck_6140_;
goto v_resetjp_6127_;
}
v_resetjp_6127_:
{
uint8_t v___x_6130_; lean_object* v___x_6131_; lean_object* v___x_6132_; lean_object* v___x_6133_; lean_object* v___x_6135_; 
v___x_6130_ = lean_nat_dec_lt(v_next_6121_, v_upperBound_6122_);
v___x_6131_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6132_ = lean_array_push(v_fst_6126_, v___x_6131_);
v___x_6133_ = lean_box(v___x_6130_);
if (v_isShared_6129_ == 0)
{
lean_ctor_set(v___x_6128_, 1, v___x_6133_);
lean_ctor_set(v___x_6128_, 0, v___x_6132_);
v___x_6135_ = v___x_6128_;
goto v_reusejp_6134_;
}
else
{
lean_object* v_reuseFailAlloc_6139_; 
v_reuseFailAlloc_6139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6139_, 0, v___x_6132_);
lean_ctor_set(v_reuseFailAlloc_6139_, 1, v___x_6133_);
v___x_6135_ = v_reuseFailAlloc_6139_;
goto v_reusejp_6134_;
}
v_reusejp_6134_:
{
lean_object* v___x_6136_; lean_object* v___x_6137_; 
v___x_6136_ = lean_unsigned_to_nat(1u);
v___x_6137_ = lean_nat_add(v_a_6123_, v___x_6136_);
lean_dec(v_a_6123_);
v_a_6123_ = v___x_6137_;
v_b_6124_ = v___x_6135_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___boxed(lean_object* v_upperBound_6142_, lean_object* v_next_6143_, lean_object* v_upperBound_6144_, lean_object* v_a_6145_, lean_object* v_b_6146_){
_start:
{
lean_object* v_res_6147_; 
v_res_6147_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v_upperBound_6142_, v_next_6143_, v_upperBound_6144_, v_a_6145_, v_b_6146_);
lean_dec(v_upperBound_6144_);
lean_dec(v_next_6143_);
lean_dec(v_upperBound_6142_);
return v_res_6147_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(lean_object* v_originalWhitespaceRange_6148_, lean_object* v_fst_6149_, lean_object* v_____r_6150_, uint8_t v_insertedAnyNewlines_6151_, lean_object* v_d_6152_){
_start:
{
lean_object* v___x_6153_; lean_object* v___x_6154_; lean_object* v___x_6155_; lean_object* v___x_6156_; lean_object* v___x_6157_; lean_object* v___x_6158_; 
v___x_6153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6153_, 0, v_originalWhitespaceRange_6148_);
v___x_6154_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6154_, 0, v_d_6152_);
lean_ctor_set(v___x_6154_, 1, v___x_6153_);
v___x_6155_ = lean_array_push(v_fst_6149_, v___x_6154_);
v___x_6156_ = lean_box(v_insertedAnyNewlines_6151_);
v___x_6157_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6157_, 0, v___x_6155_);
lean_ctor_set(v___x_6157_, 1, v___x_6156_);
v___x_6158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6158_, 0, v___x_6157_);
return v___x_6158_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0___boxed(lean_object* v_originalWhitespaceRange_6159_, lean_object* v_fst_6160_, lean_object* v_____r_6161_, lean_object* v_insertedAnyNewlines_6162_, lean_object* v_d_6163_){
_start:
{
uint8_t v_insertedAnyNewlines_boxed_6164_; lean_object* v_res_6165_; 
v_insertedAnyNewlines_boxed_6164_ = lean_unbox(v_insertedAnyNewlines_6162_);
v_res_6165_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(v_originalWhitespaceRange_6159_, v_fst_6160_, v_____r_6161_, v_insertedAnyNewlines_boxed_6164_, v_d_6163_);
return v_res_6165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(lean_object* v_a_6166_, lean_object* v___x_6167_, lean_object* v___x_6168_, lean_object* v_a_6169_, lean_object* v_b_6170_){
_start:
{
lean_object* v_it_6172_; lean_object* v_startInclusive_6173_; lean_object* v_endExclusive_6174_; 
if (!lean_is_scalar(v_a_6169_))
{
lean_object* v_currPos_6180_; lean_object* v_searcher_6181_; lean_object* v___x_6183_; uint8_t v_isShared_6184_; uint8_t v_isSharedCheck_6204_; 
v_currPos_6180_ = lean_ctor_get(v_a_6169_, 0);
v_searcher_6181_ = lean_ctor_get(v_a_6169_, 1);
v_isSharedCheck_6204_ = !lean_is_exclusive(v_a_6169_);
if (v_isSharedCheck_6204_ == 0)
{
v___x_6183_ = v_a_6169_;
v_isShared_6184_ = v_isSharedCheck_6204_;
goto v_resetjp_6182_;
}
else
{
lean_inc(v_searcher_6181_);
lean_inc(v_currPos_6180_);
lean_dec(v_a_6169_);
v___x_6183_ = lean_box(0);
v_isShared_6184_ = v_isSharedCheck_6204_;
goto v_resetjp_6182_;
}
v_resetjp_6182_:
{
uint8_t v_decide_6185_; 
v_decide_6185_ = lean_nat_dec_eq(v_searcher_6181_, v___x_6168_);
if (v_decide_6185_ == 0)
{
uint32_t v___x_6186_; uint32_t v___x_6187_; uint8_t v___x_6188_; 
v___x_6186_ = 10;
v___x_6187_ = lean_string_utf8_get_fast(v_a_6166_, v_searcher_6181_);
v___x_6188_ = lean_uint32_dec_eq(v___x_6187_, v___x_6186_);
if (v___x_6188_ == 0)
{
lean_object* v___x_6189_; lean_object* v___x_6191_; 
v___x_6189_ = lean_string_utf8_next_fast(v_a_6166_, v_searcher_6181_);
lean_dec(v_searcher_6181_);
if (v_isShared_6184_ == 0)
{
lean_ctor_set(v___x_6183_, 1, v___x_6189_);
v___x_6191_ = v___x_6183_;
goto v_reusejp_6190_;
}
else
{
lean_object* v_reuseFailAlloc_6193_; 
v_reuseFailAlloc_6193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6193_, 0, v_currPos_6180_);
lean_ctor_set(v_reuseFailAlloc_6193_, 1, v___x_6189_);
v___x_6191_ = v_reuseFailAlloc_6193_;
goto v_reusejp_6190_;
}
v_reusejp_6190_:
{
v_a_6169_ = v___x_6191_;
goto _start;
}
}
else
{
lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v___x_6196_; lean_object* v_slice_6197_; lean_object* v_nextIt_6199_; 
v___x_6194_ = lean_string_utf8_next_fast(v_a_6166_, v_searcher_6181_);
v___x_6195_ = lean_nat_sub(v___x_6194_, v_searcher_6181_);
v___x_6196_ = lean_nat_add(v_searcher_6181_, v___x_6195_);
lean_dec(v___x_6195_);
v_slice_6197_ = l_String_Slice_subslice_x21(v___x_6167_, v_currPos_6180_, v_searcher_6181_);
lean_inc(v___x_6196_);
if (v_isShared_6184_ == 0)
{
lean_ctor_set(v___x_6183_, 1, v___x_6196_);
lean_ctor_set(v___x_6183_, 0, v___x_6196_);
v_nextIt_6199_ = v___x_6183_;
goto v_reusejp_6198_;
}
else
{
lean_object* v_reuseFailAlloc_6202_; 
v_reuseFailAlloc_6202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6202_, 0, v___x_6196_);
lean_ctor_set(v_reuseFailAlloc_6202_, 1, v___x_6196_);
v_nextIt_6199_ = v_reuseFailAlloc_6202_;
goto v_reusejp_6198_;
}
v_reusejp_6198_:
{
lean_object* v_startInclusive_6200_; lean_object* v_endExclusive_6201_; 
v_startInclusive_6200_ = lean_ctor_get(v_slice_6197_, 0);
lean_inc(v_startInclusive_6200_);
v_endExclusive_6201_ = lean_ctor_get(v_slice_6197_, 1);
lean_inc(v_endExclusive_6201_);
lean_dec_ref(v_slice_6197_);
v_it_6172_ = v_nextIt_6199_;
v_startInclusive_6173_ = v_startInclusive_6200_;
v_endExclusive_6174_ = v_endExclusive_6201_;
goto v___jp_6171_;
}
}
}
else
{
lean_object* v___x_6203_; 
lean_del_object(v___x_6183_);
lean_dec(v_searcher_6181_);
v___x_6203_ = lean_box(1);
lean_inc(v___x_6168_);
v_it_6172_ = v___x_6203_;
v_startInclusive_6173_ = v_currPos_6180_;
v_endExclusive_6174_ = v___x_6168_;
goto v___jp_6171_;
}
}
}
else
{
lean_dec(v___x_6168_);
lean_dec_ref(v_a_6166_);
return v_b_6170_;
}
v___jp_6171_:
{
lean_object* v___x_6175_; lean_object* v___x_6176_; lean_object* v___x_6177_; lean_object* v___x_6178_; 
lean_inc_ref(v_a_6166_);
v___x_6175_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6175_, 0, v_a_6166_);
lean_ctor_set(v___x_6175_, 1, v_startInclusive_6173_);
lean_ctor_set(v___x_6175_, 2, v_endExclusive_6174_);
v___x_6176_ = l_String_Slice_toString(v___x_6175_);
lean_dec_ref_known(v___x_6175_, 3);
v___x_6177_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_6176_);
v___x_6178_ = lean_array_push(v_b_6170_, v___x_6177_);
v_a_6169_ = v_it_6172_;
v_b_6170_ = v___x_6178_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg___boxed(lean_object* v_a_6205_, lean_object* v___x_6206_, lean_object* v___x_6207_, lean_object* v_a_6208_, lean_object* v_b_6209_){
_start:
{
lean_object* v_res_6210_; 
v_res_6210_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_a_6205_, v___x_6206_, v___x_6207_, v_a_6208_, v_b_6209_);
lean_dec_ref(v___x_6206_);
return v_res_6210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(size_t v_sz_6211_, size_t v_i_6212_, lean_object* v_bs_6213_){
_start:
{
uint8_t v___x_6214_; 
v___x_6214_ = lean_usize_dec_lt(v_i_6212_, v_sz_6211_);
if (v___x_6214_ == 0)
{
return v_bs_6213_;
}
else
{
lean_object* v_v_6215_; lean_object* v___x_6216_; lean_object* v_bs_x27_6217_; lean_object* v___x_6218_; lean_object* v___x_6219_; lean_object* v___x_6220_; lean_object* v___x_6221_; lean_object* v___x_6222_; lean_object* v___x_6223_; lean_object* v___x_6224_; lean_object* v___x_6225_; size_t v___x_6226_; size_t v___x_6227_; lean_object* v___x_6228_; 
v_v_6215_ = lean_array_uget(v_bs_6213_, v_i_6212_);
v___x_6216_ = lean_unsigned_to_nat(0u);
v_bs_x27_6217_ = lean_array_uset(v_bs_6213_, v_i_6212_, v___x_6216_);
v___x_6218_ = lean_string_utf8_byte_size(v_v_6215_);
lean_inc(v_v_6215_);
v___x_6219_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6219_, 0, v_v_6215_);
lean_ctor_set(v___x_6219_, 1, v___x_6216_);
lean_ctor_set(v___x_6219_, 2, v___x_6218_);
v___x_6220_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0);
v___x_6221_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v___x_6222_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_v_6215_, v___x_6219_, v___x_6218_, v___x_6220_, v___x_6221_);
lean_dec_ref_known(v___x_6219_, 3);
v___x_6223_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_6224_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_6223_, v___x_6222_);
v___x_6225_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_6224_);
v___x_6226_ = ((size_t)1ULL);
v___x_6227_ = lean_usize_add(v_i_6212_, v___x_6226_);
v___x_6228_ = lean_array_uset(v_bs_x27_6217_, v_i_6212_, v___x_6225_);
v_i_6212_ = v___x_6227_;
v_bs_6213_ = v___x_6228_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg___boxed(lean_object* v_sz_6230_, lean_object* v_i_6231_, lean_object* v_bs_6232_){
_start:
{
size_t v_sz_boxed_6233_; size_t v_i_boxed_6234_; lean_object* v_res_6235_; 
v_sz_boxed_6233_ = lean_unbox_usize(v_sz_6230_);
lean_dec(v_sz_6230_);
v_i_boxed_6234_ = lean_unbox_usize(v_i_6231_);
lean_dec(v_i_6231_);
v_res_6235_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_boxed_6233_, v_i_boxed_6234_, v_bs_6232_);
return v_res_6235_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(lean_object* v_a_6236_, lean_object* v_x_6237_){
_start:
{
if (!lean_is_scalar(v_x_6237_))
{
lean_object* v_key_6239_; lean_object* v_value_6240_; lean_object* v_tail_6241_; uint8_t v___x_6242_; 
v_key_6239_ = lean_ctor_get(v_x_6237_, 0);
v_value_6240_ = lean_ctor_get(v_x_6237_, 1);
v_tail_6241_ = lean_ctor_get(v_x_6237_, 2);
v___x_6242_ = lean_nat_dec_eq(v_key_6239_, v_a_6236_);
if (v___x_6242_ == 0)
{
v_x_6237_ = v_tail_6241_;
goto _start;
}
else
{
lean_object* v___x_6244_; 
lean_inc(v_value_6240_);
v___x_6244_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6244_, 0, v_value_6240_);
return v___x_6244_;
}
}
else
{
lean_object* v___x_6238_; 
v___x_6238_ = lean_box(0);
return v___x_6238_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg___boxed(lean_object* v_a_6245_, lean_object* v_x_6246_){
_start:
{
lean_object* v_res_6247_; 
v_res_6247_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6245_, v_x_6246_);
lean_dec(v_x_6246_);
lean_dec(v_a_6245_);
return v_res_6247_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(lean_object* v_m_6248_, lean_object* v_a_6249_){
_start:
{
lean_object* v_buckets_6250_; lean_object* v___x_6251_; uint64_t v___x_6252_; uint64_t v___x_6253_; uint64_t v___x_6254_; uint64_t v_fold_6255_; uint64_t v___x_6256_; uint64_t v___x_6257_; uint64_t v___x_6258_; size_t v___x_6259_; size_t v___x_6260_; size_t v___x_6261_; size_t v___x_6262_; size_t v___x_6263_; lean_object* v___x_6264_; lean_object* v___x_6265_; 
v_buckets_6250_ = lean_ctor_get(v_m_6248_, 1);
v___x_6251_ = lean_array_get_size(v_buckets_6250_);
v___x_6252_ = lean_uint64_of_nat(v_a_6249_);
v___x_6253_ = 32ULL;
v___x_6254_ = lean_uint64_shift_right(v___x_6252_, v___x_6253_);
v_fold_6255_ = lean_uint64_xor(v___x_6252_, v___x_6254_);
v___x_6256_ = 16ULL;
v___x_6257_ = lean_uint64_shift_right(v_fold_6255_, v___x_6256_);
v___x_6258_ = lean_uint64_xor(v_fold_6255_, v___x_6257_);
v___x_6259_ = lean_uint64_to_usize(v___x_6258_);
v___x_6260_ = lean_usize_of_nat(v___x_6251_);
v___x_6261_ = ((size_t)1ULL);
v___x_6262_ = lean_usize_sub(v___x_6260_, v___x_6261_);
v___x_6263_ = lean_usize_land(v___x_6259_, v___x_6262_);
v___x_6264_ = lean_array_uget_borrowed(v_buckets_6250_, v___x_6263_);
v___x_6265_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6249_, v___x_6264_);
return v___x_6265_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg___boxed(lean_object* v_m_6266_, lean_object* v_a_6267_){
_start:
{
lean_object* v_res_6268_; 
v_res_6268_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_m_6266_, v_a_6267_);
lean_dec(v_a_6267_);
lean_dec_ref(v_m_6266_);
return v_res_6268_;
}
}
static uint8_t _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_6269_; uint8_t v___x_6270_; 
v___x_6269_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6270_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_6269_);
return v___x_6270_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(lean_object* v_upperBound_6271_, lean_object* v_comments_6272_, lean_object* v_numNewlinesBeforeComments_6273_, lean_object* v_a_6274_, lean_object* v_b_6275_){
_start:
{
lean_object* v___y_6277_; uint8_t v___x_6283_; lean_object* v___y_6285_; lean_object* v___y_6286_; 
v___x_6283_ = lean_nat_dec_lt(v_a_6274_, v_upperBound_6271_);
if (v___x_6283_ == 0)
{
lean_dec(v_a_6274_);
return v_b_6275_;
}
else
{
lean_object* v_fst_6290_; lean_object* v_snd_6291_; lean_object* v___x_6293_; uint8_t v_isShared_6294_; uint8_t v_isSharedCheck_6357_; 
v_fst_6290_ = lean_ctor_get(v_b_6275_, 0);
v_snd_6291_ = lean_ctor_get(v_b_6275_, 1);
v_isSharedCheck_6357_ = !lean_is_exclusive(v_b_6275_);
if (v_isSharedCheck_6357_ == 0)
{
v___x_6293_ = v_b_6275_;
v_isShared_6294_ = v_isSharedCheck_6357_;
goto v_resetjp_6292_;
}
else
{
lean_inc(v_snd_6291_);
lean_inc(v_fst_6290_);
lean_dec(v_b_6275_);
v___x_6293_ = lean_box(0);
v_isShared_6294_ = v_isSharedCheck_6357_;
goto v_resetjp_6292_;
}
v_resetjp_6292_:
{
lean_object* v___x_6295_; lean_object* v___y_6297_; lean_object* v___y_6331_; lean_object* v___y_6332_; lean_object* v___y_6335_; uint8_t v___y_6338_; lean_object* v___y_6339_; uint8_t v___y_6343_; lean_object* v___y_6344_; uint8_t v___y_6348_; uint8_t v_insertedAnyNewlines_6351_; uint8_t v___x_6352_; 
v___x_6295_ = lean_unsigned_to_nat(0u);
v_insertedAnyNewlines_6351_ = 0;
v___x_6352_ = lean_nat_dec_eq(v_a_6274_, v___x_6295_);
if (v___x_6352_ == 0)
{
lean_object* v___x_6353_; lean_object* v___x_6354_; lean_object* v___x_6355_; uint8_t v_kind_6356_; 
v___x_6353_ = lean_unsigned_to_nat(1u);
v___x_6354_ = lean_nat_sub(v_a_6274_, v___x_6353_);
v___x_6355_ = lean_array_fget_borrowed(v_comments_6272_, v___x_6354_);
lean_dec(v___x_6354_);
v_kind_6356_ = lean_ctor_get_uint8(v___x_6355_, sizeof(void*)*3);
if (v_kind_6356_ == 1)
{
v___y_6348_ = v___x_6283_;
goto v___jp_6347_;
}
else
{
v___y_6348_ = v_insertedAnyNewlines_6351_;
goto v___jp_6347_;
}
}
else
{
v___y_6348_ = v_insertedAnyNewlines_6351_;
goto v___jp_6347_;
}
v___jp_6296_:
{
lean_object* v___x_6299_; 
if (v_isShared_6294_ == 0)
{
v___x_6299_ = v___x_6293_;
goto v_reusejp_6298_;
}
else
{
lean_object* v_reuseFailAlloc_6329_; 
v_reuseFailAlloc_6329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6329_, 0, v_fst_6290_);
lean_ctor_set(v_reuseFailAlloc_6329_, 1, v_snd_6291_);
v___x_6299_ = v_reuseFailAlloc_6329_;
goto v_reusejp_6298_;
}
v_reusejp_6298_:
{
lean_object* v___x_6300_; lean_object* v_fst_6301_; lean_object* v_snd_6302_; lean_object* v___x_6303_; lean_object* v___x_6304_; size_t v_sz_6305_; size_t v___x_6306_; lean_object* v___x_6307_; size_t v_sz_6308_; uint8_t v_kind_6309_; lean_object* v_originalWhitespaceRange_6310_; lean_object* v___x_6311_; lean_object* v___f_6312_; lean_object* v___x_6313_; lean_object* v___x_6314_; 
v___x_6300_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v___y_6297_, v_a_6274_, v_upperBound_6271_, v___x_6295_, v___x_6299_);
lean_dec(v___y_6297_);
v_fst_6301_ = lean_ctor_get(v___x_6300_, 0);
lean_inc_n(v_fst_6301_, 2);
v_snd_6302_ = lean_ctor_get(v___x_6300_, 1);
lean_inc(v_snd_6302_);
lean_dec_ref(v___x_6300_);
v___x_6303_ = lean_array_fget_borrowed(v_comments_6272_, v_a_6274_);
lean_inc(v___x_6303_);
v___x_6304_ = l_Lean_Fmt_Comment_render(v___x_6303_);
v_sz_6305_ = lean_array_size(v___x_6304_);
v___x_6306_ = ((size_t)0ULL);
v___x_6307_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(v_sz_6305_, v___x_6306_, v___x_6304_);
v_sz_6308_ = lean_array_size(v___x_6307_);
v_kind_6309_ = lean_ctor_get_uint8(v___x_6303_, sizeof(void*)*3);
v_originalWhitespaceRange_6310_ = lean_ctor_get(v___x_6303_, 1);
v___x_6311_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_6308_, v___x_6306_, v___x_6307_);
lean_inc_ref(v_originalWhitespaceRange_6310_);
v___f_6312_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_6312_, 0, v_originalWhitespaceRange_6310_);
lean_closure_set(v___f_6312_, 1, v_fst_6301_);
v___x_6313_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_6311_);
v___x_6314_ = l_Lean_Fmt_TaggedDoc_free(v___x_6313_);
if (v_kind_6309_ == 0)
{
lean_object* v___x_6315_; uint8_t v___x_6316_; 
lean_dec(v_snd_6302_);
lean_dec(v_fst_6301_);
v___x_6315_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6316_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_6314_);
if (v___x_6316_ == 0)
{
uint8_t v___x_6317_; 
v___x_6317_ = lean_uint8_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0);
if (v___x_6317_ == 0)
{
lean_object* v_doc_6318_; lean_object* v_doc_6319_; uint8_t v___x_6320_; 
v_doc_6318_ = lean_ctor_get(v___x_6314_, 0);
lean_inc(v_doc_6318_);
lean_dec_ref(v___x_6314_);
v_doc_6319_ = lean_ctor_get(v___x_6315_, 0);
v___x_6320_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_6318_);
if (v___x_6320_ == 0)
{
uint8_t v___x_6321_; 
v___x_6321_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_6319_);
if (v___x_6321_ == 0)
{
lean_object* v___x_6322_; lean_object* v___x_6323_; 
lean_inc(v_doc_6319_);
v___x_6322_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_6318_, v_doc_6319_);
v___x_6323_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_6322_);
v___y_6285_ = v___f_6312_;
v___y_6286_ = v___x_6323_;
goto v___jp_6284_;
}
else
{
lean_object* v___x_6324_; 
v___x_6324_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_6318_);
v___y_6285_ = v___f_6312_;
v___y_6286_ = v___x_6324_;
goto v___jp_6284_;
}
}
else
{
lean_object* v___x_6325_; 
lean_dec(v_doc_6318_);
lean_inc(v_doc_6319_);
v___x_6325_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_6319_);
v___y_6285_ = v___f_6312_;
v___y_6286_ = v___x_6325_;
goto v___jp_6284_;
}
}
else
{
v___y_6285_ = v___f_6312_;
v___y_6286_ = v___x_6314_;
goto v___jp_6284_;
}
}
else
{
lean_dec_ref(v___x_6314_);
v___y_6285_ = v___f_6312_;
v___y_6286_ = v___x_6315_;
goto v___jp_6284_;
}
}
else
{
lean_object* v___x_6326_; uint8_t v___x_6327_; lean_object* v___x_6328_; 
lean_dec_ref(v___f_6312_);
v___x_6326_ = lean_box(0);
v___x_6327_ = lean_unbox(v_snd_6302_);
lean_dec(v_snd_6302_);
lean_inc_ref(v_originalWhitespaceRange_6310_);
v___x_6328_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(v_originalWhitespaceRange_6310_, v_fst_6301_, v___x_6326_, v___x_6327_, v___x_6314_);
v___y_6277_ = v___x_6328_;
goto v___jp_6276_;
}
}
}
v___jp_6330_:
{
uint8_t v___x_6333_; 
v___x_6333_ = lean_nat_dec_le(v___y_6331_, v___y_6332_);
if (v___x_6333_ == 0)
{
lean_dec(v___y_6331_);
v___y_6297_ = v___y_6332_;
goto v___jp_6296_;
}
else
{
lean_dec(v___y_6332_);
v___y_6297_ = v___y_6331_;
goto v___jp_6296_;
}
}
v___jp_6334_:
{
lean_object* v___x_6336_; 
v___x_6336_ = lean_unsigned_to_nat(2u);
v___y_6331_ = v___y_6335_;
v___y_6332_ = v___x_6336_;
goto v___jp_6330_;
}
v___jp_6337_:
{
uint8_t v___x_6340_; 
v___x_6340_ = lean_nat_dec_eq(v_a_6274_, v___x_6295_);
if (v___x_6340_ == 0)
{
if (v___y_6338_ == 0)
{
lean_object* v___x_6341_; 
v___x_6341_ = lean_unsigned_to_nat(1u);
v___y_6331_ = v___y_6339_;
v___y_6332_ = v___x_6341_;
goto v___jp_6330_;
}
else
{
v___y_6335_ = v___y_6339_;
goto v___jp_6334_;
}
}
else
{
v___y_6335_ = v___y_6339_;
goto v___jp_6334_;
}
}
v___jp_6342_:
{
if (v___y_6343_ == 0)
{
v___y_6338_ = v___y_6343_;
v___y_6339_ = v___y_6344_;
goto v___jp_6337_;
}
else
{
lean_object* v___x_6345_; uint8_t v___x_6346_; 
v___x_6345_ = lean_unsigned_to_nat(1u);
v___x_6346_ = lean_nat_dec_le(v___y_6344_, v___x_6345_);
if (v___x_6346_ == 0)
{
v___y_6338_ = v___y_6343_;
v___y_6339_ = v___y_6344_;
goto v___jp_6337_;
}
else
{
lean_dec(v___y_6344_);
v___y_6338_ = v___y_6343_;
v___y_6339_ = v___x_6345_;
goto v___jp_6337_;
}
}
}
v___jp_6347_:
{
lean_object* v___x_6349_; 
v___x_6349_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_numNewlinesBeforeComments_6273_, v_a_6274_);
if (!lean_is_scalar(v___x_6349_))
{
lean_object* v_val_6350_; 
v_val_6350_ = lean_ctor_get(v___x_6349_, 0);
lean_inc(v_val_6350_);
lean_dec_ref_known(v___x_6349_, 1);
v___y_6343_ = v___y_6348_;
v___y_6344_ = v_val_6350_;
goto v___jp_6342_;
}
else
{
v___y_6343_ = v___y_6348_;
v___y_6344_ = v___x_6295_;
goto v___jp_6342_;
}
}
}
}
v___jp_6276_:
{
if (lean_ptr_tag(v___y_6277_) == 0)
{
lean_object* v_a_6278_; 
lean_dec(v_a_6274_);
v_a_6278_ = lean_ctor_get(v___y_6277_, 0);
lean_inc(v_a_6278_);
lean_dec_ref_known(v___y_6277_, 1);
return v_a_6278_;
}
else
{
lean_object* v_a_6279_; lean_object* v___x_6280_; lean_object* v___x_6281_; 
v_a_6279_ = lean_ctor_get(v___y_6277_, 0);
lean_inc(v_a_6279_);
lean_dec_ref_known(v___y_6277_, 1);
v___x_6280_ = lean_unsigned_to_nat(1u);
v___x_6281_ = lean_nat_add(v_a_6274_, v___x_6280_);
lean_dec(v_a_6274_);
v_a_6274_ = v___x_6281_;
v_b_6275_ = v_a_6279_;
goto _start;
}
}
v___jp_6284_:
{
lean_object* v___x_6287_; lean_object* v___x_6288_; lean_object* v___x_6289_; 
v___x_6287_ = lean_box(0);
v___x_6288_ = lean_box(v___x_6283_);
v___x_6289_ = lean_apply_3(v___y_6285_, v___x_6287_, v___x_6288_, v___y_6286_);
v___y_6277_ = v___x_6289_;
goto v___jp_6276_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___boxed(lean_object* v_upperBound_6358_, lean_object* v_comments_6359_, lean_object* v_numNewlinesBeforeComments_6360_, lean_object* v_a_6361_, lean_object* v_b_6362_){
_start:
{
lean_object* v_res_6363_; 
v_res_6363_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v_upperBound_6358_, v_comments_6359_, v_numNewlinesBeforeComments_6360_, v_a_6361_, v_b_6362_);
lean_dec_ref(v_numNewlinesBeforeComments_6360_);
lean_dec_ref(v_comments_6359_);
lean_dec(v_upperBound_6358_);
return v_res_6363_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(lean_object* v_upperBound_6364_, lean_object* v_a_6365_, lean_object* v_b_6366_){
_start:
{
uint8_t v___x_6367_; 
v___x_6367_ = lean_nat_dec_lt(v_a_6365_, v_upperBound_6364_);
if (v___x_6367_ == 0)
{
lean_dec(v_a_6365_);
return v_b_6366_;
}
else
{
lean_object* v_fst_6368_; lean_object* v___x_6370_; uint8_t v_isShared_6371_; uint8_t v_isSharedCheck_6381_; 
v_fst_6368_ = lean_ctor_get(v_b_6366_, 0);
v_isSharedCheck_6381_ = !lean_is_exclusive(v_b_6366_);
if (v_isSharedCheck_6381_ == 0)
{
lean_object* v_unused_6382_; 
v_unused_6382_ = lean_ctor_get(v_b_6366_, 1);
lean_dec(v_unused_6382_);
v___x_6370_ = v_b_6366_;
v_isShared_6371_ = v_isSharedCheck_6381_;
goto v_resetjp_6369_;
}
else
{
lean_inc(v_fst_6368_);
lean_dec(v_b_6366_);
v___x_6370_ = lean_box(0);
v_isShared_6371_ = v_isSharedCheck_6381_;
goto v_resetjp_6369_;
}
v_resetjp_6369_:
{
lean_object* v___x_6372_; lean_object* v___x_6373_; lean_object* v___x_6374_; lean_object* v___x_6376_; 
v___x_6372_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6373_ = lean_array_push(v_fst_6368_, v___x_6372_);
v___x_6374_ = lean_box(v___x_6367_);
if (v_isShared_6371_ == 0)
{
lean_ctor_set(v___x_6370_, 1, v___x_6374_);
lean_ctor_set(v___x_6370_, 0, v___x_6373_);
v___x_6376_ = v___x_6370_;
goto v_reusejp_6375_;
}
else
{
lean_object* v_reuseFailAlloc_6380_; 
v_reuseFailAlloc_6380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6380_, 0, v___x_6373_);
lean_ctor_set(v_reuseFailAlloc_6380_, 1, v___x_6374_);
v___x_6376_ = v_reuseFailAlloc_6380_;
goto v_reusejp_6375_;
}
v_reusejp_6375_:
{
lean_object* v___x_6377_; lean_object* v___x_6378_; 
v___x_6377_ = lean_unsigned_to_nat(1u);
v___x_6378_ = lean_nat_add(v_a_6365_, v___x_6377_);
lean_dec(v_a_6365_);
v_a_6365_ = v___x_6378_;
v_b_6366_ = v___x_6376_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg___boxed(lean_object* v_upperBound_6383_, lean_object* v_a_6384_, lean_object* v_b_6385_){
_start:
{
lean_object* v_res_6386_; 
v_res_6386_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v_upperBound_6383_, v_a_6384_, v_b_6385_);
lean_dec(v_upperBound_6383_);
return v_res_6386_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(lean_object* v_as_6387_, size_t v_i_6388_, size_t v_stop_6389_, lean_object* v_b_6390_){
_start:
{
lean_object* v___y_6392_; uint8_t v___x_6396_; 
v___x_6396_ = lean_usize_dec_eq(v_i_6388_, v_stop_6389_);
if (v___x_6396_ == 0)
{
lean_object* v___x_6397_; uint8_t v_placement_6398_; 
v___x_6397_ = lean_array_uget_borrowed(v_as_6387_, v_i_6388_);
v_placement_6398_ = lean_ctor_get_uint8(v___x_6397_, sizeof(void*)*3 + 1);
if (v_placement_6398_ == 0)
{
v___y_6392_ = v_b_6390_;
goto v___jp_6391_;
}
else
{
lean_object* v___x_6399_; 
lean_inc(v___x_6397_);
v___x_6399_ = lean_array_push(v_b_6390_, v___x_6397_);
v___y_6392_ = v___x_6399_;
goto v___jp_6391_;
}
}
else
{
return v_b_6390_;
}
v___jp_6391_:
{
size_t v___x_6393_; size_t v___x_6394_; 
v___x_6393_ = ((size_t)1ULL);
v___x_6394_ = lean_usize_add(v_i_6388_, v___x_6393_);
v_i_6388_ = v___x_6394_;
v_b_6390_ = v___y_6392_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8___boxed(lean_object* v_as_6400_, lean_object* v_i_6401_, lean_object* v_stop_6402_, lean_object* v_b_6403_){
_start:
{
size_t v_i_boxed_6404_; size_t v_stop_boxed_6405_; lean_object* v_res_6406_; 
v_i_boxed_6404_ = lean_unbox_usize(v_i_6401_);
lean_dec(v_i_6401_);
v_stop_boxed_6405_ = lean_unbox_usize(v_stop_6402_);
lean_dec(v_stop_6402_);
v_res_6406_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v_as_6400_, v_i_boxed_6404_, v_stop_boxed_6405_, v_b_6403_);
lean_dec_ref(v_as_6400_);
return v_res_6406_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(lean_object* v_comments_6413_, lean_object* v_whitespace_6414_, uint8_t v_isLeading_6415_){
_start:
{
lean_object* v___x_6416_; lean_object* v___x_6417_; lean_object* v___y_6419_; lean_object* v___y_6420_; lean_object* v___y_6421_; lean_object* v___y_6434_; lean_object* v___y_6435_; lean_object* v___y_6436_; lean_object* v___y_6437_; lean_object* v___x_6439_; uint8_t v___y_6441_; lean_object* v___y_6442_; lean_object* v___y_6443_; lean_object* v___y_6444_; uint8_t v___y_6450_; lean_object* v___y_6451_; lean_object* v___y_6452_; lean_object* v___y_6453_; lean_object* v___y_6457_; lean_object* v___y_6458_; lean_object* v___y_6459_; uint8_t v___y_6460_; lean_object* v___y_6464_; lean_object* v___x_6477_; uint8_t v___x_6478_; 
v___x_6416_ = l_Lean_Fmt_instInhabitedComment_default;
v___x_6417_ = lean_unsigned_to_nat(0u);
v___x_6439_ = lean_array_get_size(v_comments_6413_);
v___x_6477_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1));
v___x_6478_ = lean_nat_dec_lt(v___x_6417_, v___x_6439_);
if (v___x_6478_ == 0)
{
v___y_6464_ = v___x_6477_;
goto v___jp_6463_;
}
else
{
size_t v___x_6479_; size_t v___x_6480_; lean_object* v___x_6481_; 
v___x_6479_ = ((size_t)0ULL);
v___x_6480_ = lean_usize_of_nat(v___x_6439_);
v___x_6481_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v_comments_6413_, v___x_6479_, v___x_6480_, v___x_6477_);
v___y_6464_ = v___x_6481_;
goto v___jp_6463_;
}
v___jp_6418_:
{
lean_object* v___x_6422_; lean_object* v___x_6423_; lean_object* v_fst_6424_; lean_object* v_snd_6425_; lean_object* v___x_6427_; uint8_t v_isShared_6428_; uint8_t v_isSharedCheck_6432_; 
v___x_6422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6422_, 0, v___y_6420_);
lean_ctor_set(v___x_6422_, 1, v___y_6419_);
v___x_6423_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v___y_6421_, v___x_6417_, v___x_6422_);
lean_dec(v___y_6421_);
v_fst_6424_ = lean_ctor_get(v___x_6423_, 0);
v_snd_6425_ = lean_ctor_get(v___x_6423_, 1);
v_isSharedCheck_6432_ = !lean_is_exclusive(v___x_6423_);
if (v_isSharedCheck_6432_ == 0)
{
v___x_6427_ = v___x_6423_;
v_isShared_6428_ = v_isSharedCheck_6432_;
goto v_resetjp_6426_;
}
else
{
lean_inc(v_snd_6425_);
lean_inc(v_fst_6424_);
lean_dec(v___x_6423_);
v___x_6427_ = lean_box(0);
v_isShared_6428_ = v_isSharedCheck_6432_;
goto v_resetjp_6426_;
}
v_resetjp_6426_:
{
lean_object* v___x_6430_; 
if (v_isShared_6428_ == 0)
{
v___x_6430_ = v___x_6427_;
goto v_reusejp_6429_;
}
else
{
lean_object* v_reuseFailAlloc_6431_; 
v_reuseFailAlloc_6431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6431_, 0, v_fst_6424_);
lean_ctor_set(v_reuseFailAlloc_6431_, 1, v_snd_6425_);
v___x_6430_ = v_reuseFailAlloc_6431_;
goto v_reusejp_6429_;
}
v_reusejp_6429_:
{
return v___x_6430_;
}
}
}
v___jp_6433_:
{
uint8_t v___x_6438_; 
v___x_6438_ = lean_nat_dec_le(v___y_6435_, v___y_6437_);
if (v___x_6438_ == 0)
{
lean_dec(v___y_6435_);
v___y_6419_ = v___y_6434_;
v___y_6420_ = v___y_6436_;
v___y_6421_ = v___y_6437_;
goto v___jp_6418_;
}
else
{
lean_dec(v___y_6437_);
v___y_6419_ = v___y_6434_;
v___y_6420_ = v___y_6436_;
v___y_6421_ = v___y_6435_;
goto v___jp_6418_;
}
}
v___jp_6440_:
{
uint8_t v___x_6445_; 
v___x_6445_ = lean_nat_dec_eq(v___x_6439_, v___x_6417_);
if (v___x_6445_ == 0)
{
if (v___y_6441_ == 0)
{
lean_object* v___x_6446_; 
v___x_6446_ = lean_unsigned_to_nat(1u);
v___y_6434_ = v___y_6442_;
v___y_6435_ = v___y_6444_;
v___y_6436_ = v___y_6443_;
v___y_6437_ = v___x_6446_;
goto v___jp_6433_;
}
else
{
lean_object* v___x_6447_; 
v___x_6447_ = lean_unsigned_to_nat(2u);
v___y_6434_ = v___y_6442_;
v___y_6435_ = v___y_6444_;
v___y_6436_ = v___y_6443_;
v___y_6437_ = v___x_6447_;
goto v___jp_6433_;
}
}
else
{
if (v_isLeading_6415_ == 0)
{
lean_object* v___x_6448_; 
v___x_6448_ = lean_unsigned_to_nat(2u);
v___y_6434_ = v___y_6442_;
v___y_6435_ = v___y_6444_;
v___y_6436_ = v___y_6443_;
v___y_6437_ = v___x_6448_;
goto v___jp_6433_;
}
else
{
v___y_6434_ = v___y_6442_;
v___y_6435_ = v___y_6444_;
v___y_6436_ = v___y_6443_;
v___y_6437_ = v___x_6417_;
goto v___jp_6433_;
}
}
}
v___jp_6449_:
{
if (v___y_6450_ == 0)
{
v___y_6441_ = v___y_6450_;
v___y_6442_ = v___y_6451_;
v___y_6443_ = v___y_6452_;
v___y_6444_ = v___y_6453_;
goto v___jp_6440_;
}
else
{
lean_object* v___x_6454_; uint8_t v___x_6455_; 
v___x_6454_ = lean_unsigned_to_nat(1u);
v___x_6455_ = lean_nat_dec_le(v___y_6453_, v___x_6454_);
if (v___x_6455_ == 0)
{
v___y_6441_ = v___y_6450_;
v___y_6442_ = v___y_6451_;
v___y_6443_ = v___y_6452_;
v___y_6444_ = v___y_6453_;
goto v___jp_6440_;
}
else
{
lean_dec(v___y_6453_);
v___y_6441_ = v___y_6450_;
v___y_6442_ = v___y_6451_;
v___y_6443_ = v___y_6452_;
v___y_6444_ = v___x_6454_;
goto v___jp_6440_;
}
}
}
v___jp_6456_:
{
lean_object* v___x_6461_; 
v___x_6461_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v___y_6458_, v___x_6439_);
lean_dec_ref(v___y_6458_);
if (!lean_is_scalar(v___x_6461_))
{
lean_object* v_val_6462_; 
v_val_6462_ = lean_ctor_get(v___x_6461_, 0);
lean_inc(v_val_6462_);
lean_dec_ref_known(v___x_6461_, 1);
v___y_6450_ = v___y_6460_;
v___y_6451_ = v___y_6457_;
v___y_6452_ = v___y_6459_;
v___y_6453_ = v_val_6462_;
goto v___jp_6449_;
}
else
{
v___y_6450_ = v___y_6460_;
v___y_6451_ = v___y_6457_;
v___y_6452_ = v___y_6459_;
v___y_6453_ = v___x_6417_;
goto v___jp_6449_;
}
}
v___jp_6463_:
{
lean_object* v_numNewlinesBeforeComments_6465_; uint8_t v_insertedAnyNewlines_6466_; lean_object* v___x_6467_; lean_object* v___x_6468_; lean_object* v_fst_6469_; lean_object* v_snd_6470_; uint8_t v___x_6471_; 
v_numNewlinesBeforeComments_6465_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(v___y_6464_, v_whitespace_6414_);
lean_dec_ref(v___y_6464_);
v_insertedAnyNewlines_6466_ = 0;
v___x_6467_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__0));
v___x_6468_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v___x_6439_, v_comments_6413_, v_numNewlinesBeforeComments_6465_, v___x_6417_, v___x_6467_);
v_fst_6469_ = lean_ctor_get(v___x_6468_, 0);
lean_inc(v_fst_6469_);
v_snd_6470_ = lean_ctor_get(v___x_6468_, 1);
lean_inc(v_snd_6470_);
lean_dec_ref(v___x_6468_);
v___x_6471_ = lean_nat_dec_eq(v___x_6439_, v___x_6417_);
if (v___x_6471_ == 0)
{
lean_object* v___x_6472_; lean_object* v___x_6473_; lean_object* v___x_6474_; uint8_t v_kind_6475_; 
v___x_6472_ = lean_unsigned_to_nat(1u);
v___x_6473_ = lean_nat_sub(v___x_6439_, v___x_6472_);
v___x_6474_ = lean_array_get_borrowed(v___x_6416_, v_comments_6413_, v___x_6473_);
lean_dec(v___x_6473_);
v_kind_6475_ = lean_ctor_get_uint8(v___x_6474_, sizeof(void*)*3);
if (v_kind_6475_ == 1)
{
uint8_t v___x_6476_; 
v___x_6476_ = 1;
v___y_6457_ = v_snd_6470_;
v___y_6458_ = v_numNewlinesBeforeComments_6465_;
v___y_6459_ = v_fst_6469_;
v___y_6460_ = v___x_6476_;
goto v___jp_6456_;
}
else
{
v___y_6457_ = v_snd_6470_;
v___y_6458_ = v_numNewlinesBeforeComments_6465_;
v___y_6459_ = v_fst_6469_;
v___y_6460_ = v_insertedAnyNewlines_6466_;
goto v___jp_6456_;
}
}
else
{
v___y_6457_ = v_snd_6470_;
v___y_6458_ = v_numNewlinesBeforeComments_6465_;
v___y_6459_ = v_fst_6469_;
v___y_6460_ = v_insertedAnyNewlines_6466_;
goto v___jp_6456_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___boxed(lean_object* v_comments_6482_, lean_object* v_whitespace_6483_, lean_object* v_isLeading_6484_){
_start:
{
uint8_t v_isLeading_boxed_6485_; lean_object* v_res_6486_; 
v_isLeading_boxed_6485_ = lean_unbox(v_isLeading_6484_);
v_res_6486_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v_comments_6482_, v_whitespace_6483_, v_isLeading_boxed_6485_);
lean_dec_ref(v_whitespace_6483_);
lean_dec_ref(v_comments_6482_);
return v_res_6486_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1(lean_object* v_a_6487_, lean_object* v___x_6488_, lean_object* v___x_6489_, lean_object* v_inst_6490_, lean_object* v_R_6491_, lean_object* v_a_6492_, lean_object* v_b_6493_){
_start:
{
lean_object* v___x_6494_; 
v___x_6494_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_a_6487_, v___x_6488_, v___x_6489_, v_a_6492_, v_b_6493_);
return v___x_6494_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___boxed(lean_object* v_a_6495_, lean_object* v___x_6496_, lean_object* v___x_6497_, lean_object* v_inst_6498_, lean_object* v_R_6499_, lean_object* v_a_6500_, lean_object* v_b_6501_){
_start:
{
lean_object* v_res_6502_; 
v_res_6502_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1(v_a_6495_, v___x_6496_, v___x_6497_, v_inst_6498_, v_R_6499_, v_a_6500_, v_b_6501_);
lean_dec_ref(v___x_6496_);
return v_res_6502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3(lean_object* v_as_6503_, size_t v_sz_6504_, size_t v_i_6505_, lean_object* v_bs_6506_){
_start:
{
lean_object* v___x_6507_; 
v___x_6507_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_6504_, v_i_6505_, v_bs_6506_);
return v___x_6507_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___boxed(lean_object* v_as_6508_, lean_object* v_sz_6509_, lean_object* v_i_6510_, lean_object* v_bs_6511_){
_start:
{
size_t v_sz_boxed_6512_; size_t v_i_boxed_6513_; lean_object* v_res_6514_; 
v_sz_boxed_6512_ = lean_unbox_usize(v_sz_6509_);
lean_dec(v_sz_6509_);
v_i_boxed_6513_ = lean_unbox_usize(v_i_6510_);
lean_dec(v_i_6510_);
v_res_6514_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3(v_as_6508_, v_sz_boxed_6512_, v_i_boxed_6513_, v_bs_6511_);
lean_dec_ref(v_as_6508_);
return v_res_6514_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4(lean_object* v_upperBound_6515_, lean_object* v_next_6516_, lean_object* v_upperBound_6517_, lean_object* v_inst_6518_, lean_object* v_R_6519_, lean_object* v_a_6520_, lean_object* v_b_6521_, lean_object* v_c_6522_){
_start:
{
lean_object* v___x_6523_; 
v___x_6523_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v_upperBound_6515_, v_next_6516_, v_upperBound_6517_, v_a_6520_, v_b_6521_);
return v___x_6523_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___boxed(lean_object* v_upperBound_6524_, lean_object* v_next_6525_, lean_object* v_upperBound_6526_, lean_object* v_inst_6527_, lean_object* v_R_6528_, lean_object* v_a_6529_, lean_object* v_b_6530_, lean_object* v_c_6531_){
_start:
{
lean_object* v_res_6532_; 
v_res_6532_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4(v_upperBound_6524_, v_next_6525_, v_upperBound_6526_, v_inst_6527_, v_R_6528_, v_a_6529_, v_b_6530_, v_c_6531_);
lean_dec(v_upperBound_6526_);
lean_dec(v_next_6525_);
lean_dec(v_upperBound_6524_);
return v_res_6532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5(lean_object* v_00_u03b2_6533_, lean_object* v_m_6534_, lean_object* v_a_6535_){
_start:
{
lean_object* v___x_6536_; 
v___x_6536_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_m_6534_, v_a_6535_);
return v___x_6536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___boxed(lean_object* v_00_u03b2_6537_, lean_object* v_m_6538_, lean_object* v_a_6539_){
_start:
{
lean_object* v_res_6540_; 
v_res_6540_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5(v_00_u03b2_6537_, v_m_6538_, v_a_6539_);
lean_dec(v_a_6539_);
lean_dec_ref(v_m_6538_);
return v_res_6540_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6(lean_object* v_upperBound_6541_, lean_object* v_inst_6542_, lean_object* v_R_6543_, lean_object* v_a_6544_, lean_object* v_b_6545_, lean_object* v_c_6546_){
_start:
{
lean_object* v___x_6547_; 
v___x_6547_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v_upperBound_6541_, v_a_6544_, v_b_6545_);
return v___x_6547_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___boxed(lean_object* v_upperBound_6548_, lean_object* v_inst_6549_, lean_object* v_R_6550_, lean_object* v_a_6551_, lean_object* v_b_6552_, lean_object* v_c_6553_){
_start:
{
lean_object* v_res_6554_; 
v_res_6554_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6(v_upperBound_6548_, v_inst_6549_, v_R_6550_, v_a_6551_, v_b_6552_, v_c_6553_);
lean_dec(v_upperBound_6548_);
return v_res_6554_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7(lean_object* v_upperBound_6555_, lean_object* v_comments_6556_, lean_object* v_numNewlinesBeforeComments_6557_, lean_object* v_inst_6558_, lean_object* v_R_6559_, lean_object* v_a_6560_, lean_object* v_b_6561_, lean_object* v_c_6562_){
_start:
{
lean_object* v___x_6563_; 
v___x_6563_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v_upperBound_6555_, v_comments_6556_, v_numNewlinesBeforeComments_6557_, v_a_6560_, v_b_6561_);
return v___x_6563_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___boxed(lean_object* v_upperBound_6564_, lean_object* v_comments_6565_, lean_object* v_numNewlinesBeforeComments_6566_, lean_object* v_inst_6567_, lean_object* v_R_6568_, lean_object* v_a_6569_, lean_object* v_b_6570_, lean_object* v_c_6571_){
_start:
{
lean_object* v_res_6572_; 
v_res_6572_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7(v_upperBound_6564_, v_comments_6565_, v_numNewlinesBeforeComments_6566_, v_inst_6567_, v_R_6568_, v_a_6569_, v_b_6570_, v_c_6571_);
lean_dec_ref(v_numNewlinesBeforeComments_6566_);
lean_dec_ref(v_comments_6565_);
lean_dec(v_upperBound_6564_);
return v_res_6572_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5(lean_object* v_00_u03b2_6573_, lean_object* v_a_6574_, lean_object* v_x_6575_){
_start:
{
lean_object* v___x_6576_; 
v___x_6576_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6574_, v_x_6575_);
return v___x_6576_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___boxed(lean_object* v_00_u03b2_6577_, lean_object* v_a_6578_, lean_object* v_x_6579_){
_start:
{
lean_object* v_res_6580_; 
v_res_6580_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5(v_00_u03b2_6577_, v_a_6578_, v_x_6579_);
lean_dec(v_x_6579_);
lean_dec(v_a_6578_);
return v_res_6580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0(lean_object* v_leadingTk_6583_, lean_object* v_leading_6584_, lean_object* v___y_6585_, lean_object* v___y_6586_){
_start:
{
uint8_t v___x_6593_; lean_object* v___x_6594_; 
v___x_6593_ = 0;
v___x_6594_ = l_Lean_Syntax_getRange_x3f(v_leadingTk_6583_, v___x_6593_);
if (lean_obj_tag(v___x_6594_) == 1)
{
lean_object* v_val_6595_; lean_object* v_str_6596_; lean_object* v_startPos_6597_; lean_object* v_stopPos_6598_; lean_object* v___x_6600_; uint8_t v_isShared_6601_; uint8_t v_isSharedCheck_6621_; 
v_val_6595_ = lean_ctor_get(v___x_6594_, 0);
lean_inc(v_val_6595_);
lean_dec_ref_known(v___x_6594_, 1);
v_str_6596_ = lean_ctor_get(v_leading_6584_, 0);
v_startPos_6597_ = lean_ctor_get(v_leading_6584_, 1);
v_stopPos_6598_ = lean_ctor_get(v_leading_6584_, 2);
v_isSharedCheck_6621_ = !lean_is_exclusive(v_leading_6584_);
if (v_isSharedCheck_6621_ == 0)
{
v___x_6600_ = v_leading_6584_;
v_isShared_6601_ = v_isSharedCheck_6621_;
goto v_resetjp_6599_;
}
else
{
lean_inc(v_stopPos_6598_);
lean_inc(v_startPos_6597_);
lean_inc(v_str_6596_);
lean_dec(v_leading_6584_);
v___x_6600_ = lean_box(0);
v_isShared_6601_ = v_isSharedCheck_6621_;
goto v_resetjp_6599_;
}
v_resetjp_6599_:
{
uint8_t v___x_6602_; 
v___x_6602_ = lean_string_is_valid_pos(v_str_6596_, v_startPos_6597_);
if (v___x_6602_ == 0)
{
lean_del_object(v___x_6600_);
lean_dec(v_stopPos_6598_);
lean_dec(v_startPos_6597_);
lean_dec_ref(v_str_6596_);
lean_dec(v_val_6595_);
goto v___jp_6587_;
}
else
{
uint8_t v___x_6603_; 
v___x_6603_ = lean_string_is_valid_pos(v_str_6596_, v_stopPos_6598_);
if (v___x_6603_ == 0)
{
lean_del_object(v___x_6600_);
lean_dec(v_stopPos_6598_);
lean_dec(v_startPos_6597_);
lean_dec_ref(v_str_6596_);
lean_dec(v_val_6595_);
goto v___jp_6587_;
}
else
{
uint8_t v___x_6604_; 
v___x_6604_ = lean_nat_dec_le(v_startPos_6597_, v_stopPos_6598_);
if (v___x_6604_ == 0)
{
lean_del_object(v___x_6600_);
lean_dec(v_stopPos_6598_);
lean_dec(v_startPos_6597_);
lean_dec_ref(v_str_6596_);
lean_dec(v_val_6595_);
goto v___jp_6587_;
}
else
{
lean_object* v_lineInfos_6605_; lean_object* v___x_6607_; 
lean_dec(v_leadingTk_6583_);
v_lineInfos_6605_ = lean_ctor_get(v___y_6585_, 4);
if (v_isShared_6601_ == 0)
{
v___x_6607_ = v___x_6600_;
goto v_reusejp_6606_;
}
else
{
lean_object* v_reuseFailAlloc_6620_; 
v_reuseFailAlloc_6620_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6620_, 0, v_str_6596_);
lean_ctor_set(v_reuseFailAlloc_6620_, 1, v_startPos_6597_);
lean_ctor_set(v_reuseFailAlloc_6620_, 2, v_stopPos_6598_);
v___x_6607_ = v_reuseFailAlloc_6620_;
goto v_reusejp_6606_;
}
v_reusejp_6606_:
{
uint8_t v___x_6608_; lean_object* v___x_6609_; lean_object* v___x_6610_; lean_object* v_fst_6611_; lean_object* v___x_6613_; uint8_t v_isShared_6614_; uint8_t v_isSharedCheck_6618_; 
v___x_6608_ = 0;
lean_inc_ref(v___x_6607_);
v___x_6609_ = l_Lean_Fmt_parseComments(v_lineInfos_6605_, v_val_6595_, v___x_6608_, v___x_6607_);
v___x_6610_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v___x_6609_, v___x_6607_, v___x_6604_);
lean_dec_ref(v___x_6607_);
lean_dec_ref(v___x_6609_);
v_fst_6611_ = lean_ctor_get(v___x_6610_, 0);
v_isSharedCheck_6618_ = !lean_is_exclusive(v___x_6610_);
if (v_isSharedCheck_6618_ == 0)
{
lean_object* v_unused_6619_; 
v_unused_6619_ = lean_ctor_get(v___x_6610_, 1);
lean_dec(v_unused_6619_);
v___x_6613_ = v___x_6610_;
v_isShared_6614_ = v_isSharedCheck_6618_;
goto v_resetjp_6612_;
}
else
{
lean_inc(v_fst_6611_);
lean_dec(v___x_6610_);
v___x_6613_ = lean_box(0);
v_isShared_6614_ = v_isSharedCheck_6618_;
goto v_resetjp_6612_;
}
v_resetjp_6612_:
{
lean_object* v___x_6616_; 
if (v_isShared_6614_ == 0)
{
lean_ctor_set(v___x_6613_, 1, v___y_6586_);
v___x_6616_ = v___x_6613_;
goto v_reusejp_6615_;
}
else
{
lean_object* v_reuseFailAlloc_6617_; 
v_reuseFailAlloc_6617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6617_, 0, v_fst_6611_);
lean_ctor_set(v_reuseFailAlloc_6617_, 1, v___y_6586_);
v___x_6616_ = v_reuseFailAlloc_6617_;
goto v_reusejp_6615_;
}
v_reusejp_6615_:
{
return v___x_6616_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_6622_; lean_object* v___x_6623_; lean_object* v___x_6624_; lean_object* v___x_6625_; lean_object* v___x_6626_; 
lean_dec(v___x_6594_);
lean_dec_ref(v_leading_6584_);
v___x_6622_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0));
v___x_6623_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1));
v___x_6624_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6624_, 0, v_leadingTk_6583_);
lean_ctor_set(v___x_6624_, 1, v___x_6622_);
lean_ctor_set(v___x_6624_, 2, v___x_6623_);
v___x_6625_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6625_, 0, v___x_6624_);
v___x_6626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6626_, 0, v___x_6625_);
lean_ctor_set(v___x_6626_, 1, v___y_6586_);
return v___x_6626_;
}
v___jp_6587_:
{
lean_object* v___x_6588_; lean_object* v___x_6589_; lean_object* v___x_6590_; lean_object* v___x_6591_; lean_object* v___x_6592_; 
v___x_6588_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_6589_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_6590_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6590_, 0, v_leadingTk_6583_);
lean_ctor_set(v___x_6590_, 1, v___x_6588_);
lean_ctor_set(v___x_6590_, 2, v___x_6589_);
v___x_6591_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6591_, 0, v___x_6590_);
v___x_6592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6592_, 0, v___x_6591_);
lean_ctor_set(v___x_6592_, 1, v___y_6586_);
return v___x_6592_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___boxed(lean_object* v_leadingTk_6627_, lean_object* v_leading_6628_, lean_object* v___y_6629_, lean_object* v___y_6630_){
_start:
{
lean_object* v_res_6631_; 
v_res_6631_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0(v_leadingTk_6627_, v_leading_6628_, v___y_6629_, v___y_6630_);
lean_dec_ref(v___y_6629_);
return v_res_6631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments(lean_object* v_stx_6633_, lean_object* v_a_6634_, lean_object* v_a_6635_){
_start:
{
lean_object* v___f_6636_; lean_object* v___x_6637_; 
v___f_6636_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___closed__0));
v___x_6637_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_6633_, v___f_6636_, v_a_6634_, v_a_6635_);
return v___x_6637_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___boxed(lean_object* v_stx_6638_, lean_object* v_a_6639_, lean_object* v_a_6640_){
_start:
{
lean_object* v_res_6641_; 
v_res_6641_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments(v_stx_6638_, v_a_6639_, v_a_6640_);
lean_dec_ref(v_a_6639_);
return v_res_6641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0(uint8_t v_atleastOneNewline_6642_, lean_object* v_trailingTk_6643_, lean_object* v_trailing_6644_, lean_object* v___y_6645_, lean_object* v___y_6646_){
_start:
{
uint8_t v___x_6653_; lean_object* v___x_6654_; 
v___x_6653_ = 0;
v___x_6654_ = l_Lean_Syntax_getRange_x3f(v_trailingTk_6643_, v___x_6653_);
if (lean_obj_tag(v___x_6654_) == 1)
{
lean_object* v_val_6655_; lean_object* v_str_6656_; lean_object* v_startPos_6657_; lean_object* v_stopPos_6658_; lean_object* v___x_6660_; uint8_t v_isShared_6661_; uint8_t v_isSharedCheck_6712_; 
v_val_6655_ = lean_ctor_get(v___x_6654_, 0);
lean_inc(v_val_6655_);
lean_dec_ref_known(v___x_6654_, 1);
v_str_6656_ = lean_ctor_get(v_trailing_6644_, 0);
v_startPos_6657_ = lean_ctor_get(v_trailing_6644_, 1);
v_stopPos_6658_ = lean_ctor_get(v_trailing_6644_, 2);
v_isSharedCheck_6712_ = !lean_is_exclusive(v_trailing_6644_);
if (v_isSharedCheck_6712_ == 0)
{
v___x_6660_ = v_trailing_6644_;
v_isShared_6661_ = v_isSharedCheck_6712_;
goto v_resetjp_6659_;
}
else
{
lean_inc(v_stopPos_6658_);
lean_inc(v_startPos_6657_);
lean_inc(v_str_6656_);
lean_dec(v_trailing_6644_);
v___x_6660_ = lean_box(0);
v_isShared_6661_ = v_isSharedCheck_6712_;
goto v_resetjp_6659_;
}
v_resetjp_6659_:
{
uint8_t v___x_6662_; 
v___x_6662_ = lean_string_is_valid_pos(v_str_6656_, v_startPos_6657_);
if (v___x_6662_ == 0)
{
lean_del_object(v___x_6660_);
lean_dec(v_stopPos_6658_);
lean_dec(v_startPos_6657_);
lean_dec_ref(v_str_6656_);
lean_dec(v_val_6655_);
goto v___jp_6647_;
}
else
{
uint8_t v___x_6663_; 
v___x_6663_ = lean_string_is_valid_pos(v_str_6656_, v_stopPos_6658_);
if (v___x_6663_ == 0)
{
lean_del_object(v___x_6660_);
lean_dec(v_stopPos_6658_);
lean_dec(v_startPos_6657_);
lean_dec_ref(v_str_6656_);
lean_dec(v_val_6655_);
goto v___jp_6647_;
}
else
{
uint8_t v___x_6664_; 
v___x_6664_ = lean_nat_dec_le(v_startPos_6657_, v_stopPos_6658_);
if (v___x_6664_ == 0)
{
lean_del_object(v___x_6660_);
lean_dec(v_stopPos_6658_);
lean_dec(v_startPos_6657_);
lean_dec_ref(v_str_6656_);
lean_dec(v_val_6655_);
goto v___jp_6647_;
}
else
{
lean_object* v_lineInfos_6665_; lean_object* v___x_6667_; 
lean_dec(v_trailingTk_6643_);
v_lineInfos_6665_ = lean_ctor_get(v___y_6645_, 4);
if (v_isShared_6661_ == 0)
{
v___x_6667_ = v___x_6660_;
goto v_reusejp_6666_;
}
else
{
lean_object* v_reuseFailAlloc_6711_; 
v_reuseFailAlloc_6711_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6711_, 0, v_str_6656_);
lean_ctor_set(v_reuseFailAlloc_6711_, 1, v_startPos_6657_);
lean_ctor_set(v_reuseFailAlloc_6711_, 2, v_stopPos_6658_);
v___x_6667_ = v_reuseFailAlloc_6711_;
goto v_reusejp_6666_;
}
v_reusejp_6666_:
{
lean_object* v___y_6669_; uint8_t v___x_6702_; lean_object* v___x_6703_; lean_object* v___x_6704_; lean_object* v___x_6705_; lean_object* v___x_6706_; uint8_t v___x_6707_; 
v___x_6702_ = 1;
lean_inc_ref(v___x_6667_);
v___x_6703_ = l_Lean_Fmt_parseComments(v_lineInfos_6665_, v_val_6655_, v___x_6702_, v___x_6667_);
v___x_6704_ = lean_unsigned_to_nat(0u);
v___x_6705_ = lean_array_get_size(v___x_6703_);
v___x_6706_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1));
v___x_6707_ = lean_nat_dec_lt(v___x_6704_, v___x_6705_);
if (v___x_6707_ == 0)
{
lean_dec_ref(v___x_6703_);
v___y_6669_ = v___x_6706_;
goto v___jp_6668_;
}
else
{
size_t v___x_6708_; size_t v___x_6709_; lean_object* v___x_6710_; 
v___x_6708_ = ((size_t)0ULL);
v___x_6709_ = lean_usize_of_nat(v___x_6705_);
v___x_6710_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v___x_6703_, v___x_6708_, v___x_6709_, v___x_6706_);
lean_dec_ref(v___x_6703_);
v___y_6669_ = v___x_6710_;
goto v___jp_6668_;
}
v___jp_6668_:
{
lean_object* v___x_6670_; lean_object* v_snd_6671_; uint8_t v___x_6672_; 
v___x_6670_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v___y_6669_, v___x_6667_, v___x_6653_);
lean_dec_ref(v___x_6667_);
lean_dec_ref(v___y_6669_);
v_snd_6671_ = lean_ctor_get(v___x_6670_, 1);
v___x_6672_ = lean_unbox(v_snd_6671_);
if (v___x_6672_ == 0)
{
if (v_atleastOneNewline_6642_ == 0)
{
lean_object* v_fst_6673_; lean_object* v___x_6675_; uint8_t v_isShared_6676_; uint8_t v_isSharedCheck_6680_; 
v_fst_6673_ = lean_ctor_get(v___x_6670_, 0);
v_isSharedCheck_6680_ = !lean_is_exclusive(v___x_6670_);
if (v_isSharedCheck_6680_ == 0)
{
lean_object* v_unused_6681_; 
v_unused_6681_ = lean_ctor_get(v___x_6670_, 1);
lean_dec(v_unused_6681_);
v___x_6675_ = v___x_6670_;
v_isShared_6676_ = v_isSharedCheck_6680_;
goto v_resetjp_6674_;
}
else
{
lean_inc(v_fst_6673_);
lean_dec(v___x_6670_);
v___x_6675_ = lean_box(0);
v_isShared_6676_ = v_isSharedCheck_6680_;
goto v_resetjp_6674_;
}
v_resetjp_6674_:
{
lean_object* v___x_6678_; 
if (v_isShared_6676_ == 0)
{
lean_ctor_set(v___x_6675_, 1, v___y_6646_);
v___x_6678_ = v___x_6675_;
goto v_reusejp_6677_;
}
else
{
lean_object* v_reuseFailAlloc_6679_; 
v_reuseFailAlloc_6679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6679_, 0, v_fst_6673_);
lean_ctor_set(v_reuseFailAlloc_6679_, 1, v___y_6646_);
v___x_6678_ = v_reuseFailAlloc_6679_;
goto v_reusejp_6677_;
}
v_reusejp_6677_:
{
return v___x_6678_;
}
}
}
else
{
lean_object* v_fst_6682_; lean_object* v___x_6684_; uint8_t v_isShared_6685_; uint8_t v_isSharedCheck_6691_; 
v_fst_6682_ = lean_ctor_get(v___x_6670_, 0);
v_isSharedCheck_6691_ = !lean_is_exclusive(v___x_6670_);
if (v_isSharedCheck_6691_ == 0)
{
lean_object* v_unused_6692_; 
v_unused_6692_ = lean_ctor_get(v___x_6670_, 1);
lean_dec(v_unused_6692_);
v___x_6684_ = v___x_6670_;
v_isShared_6685_ = v_isSharedCheck_6691_;
goto v_resetjp_6683_;
}
else
{
lean_inc(v_fst_6682_);
lean_dec(v___x_6670_);
v___x_6684_ = lean_box(0);
v_isShared_6685_ = v_isSharedCheck_6691_;
goto v_resetjp_6683_;
}
v_resetjp_6683_:
{
lean_object* v___x_6686_; lean_object* v___x_6687_; lean_object* v___x_6689_; 
v___x_6686_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6687_ = lean_array_push(v_fst_6682_, v___x_6686_);
if (v_isShared_6685_ == 0)
{
lean_ctor_set(v___x_6684_, 1, v___y_6646_);
lean_ctor_set(v___x_6684_, 0, v___x_6687_);
v___x_6689_ = v___x_6684_;
goto v_reusejp_6688_;
}
else
{
lean_object* v_reuseFailAlloc_6690_; 
v_reuseFailAlloc_6690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6690_, 0, v___x_6687_);
lean_ctor_set(v_reuseFailAlloc_6690_, 1, v___y_6646_);
v___x_6689_ = v_reuseFailAlloc_6690_;
goto v_reusejp_6688_;
}
v_reusejp_6688_:
{
return v___x_6689_;
}
}
}
}
else
{
lean_object* v_fst_6693_; lean_object* v___x_6695_; uint8_t v_isShared_6696_; uint8_t v_isSharedCheck_6700_; 
v_fst_6693_ = lean_ctor_get(v___x_6670_, 0);
v_isSharedCheck_6700_ = !lean_is_exclusive(v___x_6670_);
if (v_isSharedCheck_6700_ == 0)
{
lean_object* v_unused_6701_; 
v_unused_6701_ = lean_ctor_get(v___x_6670_, 1);
lean_dec(v_unused_6701_);
v___x_6695_ = v___x_6670_;
v_isShared_6696_ = v_isSharedCheck_6700_;
goto v_resetjp_6694_;
}
else
{
lean_inc(v_fst_6693_);
lean_dec(v___x_6670_);
v___x_6695_ = lean_box(0);
v_isShared_6696_ = v_isSharedCheck_6700_;
goto v_resetjp_6694_;
}
v_resetjp_6694_:
{
lean_object* v___x_6698_; 
if (v_isShared_6696_ == 0)
{
lean_ctor_set(v___x_6695_, 1, v___y_6646_);
v___x_6698_ = v___x_6695_;
goto v_reusejp_6697_;
}
else
{
lean_object* v_reuseFailAlloc_6699_; 
v_reuseFailAlloc_6699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6699_, 0, v_fst_6693_);
lean_ctor_set(v_reuseFailAlloc_6699_, 1, v___y_6646_);
v___x_6698_ = v_reuseFailAlloc_6699_;
goto v_reusejp_6697_;
}
v_reusejp_6697_:
{
return v___x_6698_;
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
else
{
lean_object* v___x_6713_; lean_object* v___x_6714_; lean_object* v___x_6715_; lean_object* v___x_6716_; lean_object* v___x_6717_; 
lean_dec(v___x_6654_);
lean_dec_ref(v_trailing_6644_);
v___x_6713_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0));
v___x_6714_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1));
v___x_6715_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6715_, 0, v_trailingTk_6643_);
lean_ctor_set(v___x_6715_, 1, v___x_6713_);
lean_ctor_set(v___x_6715_, 2, v___x_6714_);
v___x_6716_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6716_, 0, v___x_6715_);
v___x_6717_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6717_, 0, v___x_6716_);
lean_ctor_set(v___x_6717_, 1, v___y_6646_);
return v___x_6717_;
}
v___jp_6647_:
{
lean_object* v___x_6648_; lean_object* v___x_6649_; lean_object* v___x_6650_; lean_object* v___x_6651_; lean_object* v___x_6652_; 
v___x_6648_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_6649_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_6650_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6650_, 0, v_trailingTk_6643_);
lean_ctor_set(v___x_6650_, 1, v___x_6648_);
lean_ctor_set(v___x_6650_, 2, v___x_6649_);
v___x_6651_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6651_, 0, v___x_6650_);
v___x_6652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6652_, 0, v___x_6651_);
lean_ctor_set(v___x_6652_, 1, v___y_6646_);
return v___x_6652_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0___boxed(lean_object* v_atleastOneNewline_6718_, lean_object* v_trailingTk_6719_, lean_object* v_trailing_6720_, lean_object* v___y_6721_, lean_object* v___y_6722_){
_start:
{
uint8_t v_atleastOneNewline_boxed_6723_; lean_object* v_res_6724_; 
v_atleastOneNewline_boxed_6723_ = lean_unbox(v_atleastOneNewline_6718_);
v_res_6724_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0(v_atleastOneNewline_boxed_6723_, v_trailingTk_6719_, v_trailing_6720_, v___y_6721_, v___y_6722_);
lean_dec_ref(v___y_6721_);
return v_res_6724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(lean_object* v_stx_6725_, uint8_t v_atleastOneNewline_6726_, lean_object* v_a_6727_, lean_object* v_a_6728_){
_start:
{
lean_object* v___x_6729_; lean_object* v___f_6730_; lean_object* v___x_6731_; 
v___x_6729_ = lean_box(v_atleastOneNewline_6726_);
v___f_6730_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0___boxed), 5, 1);
lean_closure_set(v___f_6730_, 0, v___x_6729_);
v___x_6731_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_6725_, v___f_6730_, v_a_6727_, v_a_6728_);
return v___x_6731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___boxed(lean_object* v_stx_6732_, lean_object* v_atleastOneNewline_6733_, lean_object* v_a_6734_, lean_object* v_a_6735_){
_start:
{
uint8_t v_atleastOneNewline_boxed_6736_; lean_object* v_res_6737_; 
v_atleastOneNewline_boxed_6736_ = lean_unbox(v_atleastOneNewline_6733_);
v_res_6737_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v_stx_6732_, v_atleastOneNewline_boxed_6736_, v_a_6734_, v_a_6735_);
lean_dec_ref(v_a_6734_);
return v_res_6737_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(lean_object* v_upperBound_6738_, lean_object* v_stxs_6739_, lean_object* v_f_6740_, lean_object* v___x_6741_, lean_object* v_a_6742_, lean_object* v_b_6743_, lean_object* v___y_6744_, lean_object* v___y_6745_){
_start:
{
uint8_t v___x_6746_; 
v___x_6746_ = lean_nat_dec_lt(v_a_6742_, v_upperBound_6738_);
if (v___x_6746_ == 0)
{
lean_object* v___x_6747_; 
lean_dec(v_a_6742_);
lean_dec_ref(v_f_6740_);
v___x_6747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6747_, 0, v_b_6743_);
lean_ctor_set(v___x_6747_, 1, v___y_6745_);
return v___x_6747_;
}
else
{
lean_object* v___x_6748_; lean_object* v___x_6749_; 
v___x_6748_ = lean_array_fget_borrowed(v_stxs_6739_, v_a_6742_);
lean_inc_ref(v_f_6740_);
lean_inc_ref(v___y_6744_);
lean_inc(v___x_6748_);
v___x_6749_ = lean_apply_3(v_f_6740_, v___x_6748_, v___y_6744_, v___y_6745_);
if (lean_ptr_tag(v___x_6749_) == 0)
{
lean_object* v_a_6750_; lean_object* v_a_6751_; lean_object* v___x_6752_; lean_object* v___y_6754_; lean_object* v___x_6779_; uint8_t v___x_6780_; 
v_a_6750_ = lean_ctor_get(v___x_6749_, 0);
lean_inc(v_a_6750_);
v_a_6751_ = lean_ctor_get(v___x_6749_, 1);
lean_inc(v_a_6751_);
lean_dec_ref_known(v___x_6749_, 2);
v___x_6752_ = lean_unsigned_to_nat(1u);
v___x_6779_ = lean_nat_sub(v___x_6741_, v___x_6752_);
v___x_6780_ = lean_nat_dec_lt(v_a_6742_, v___x_6779_);
lean_dec(v___x_6779_);
if (v___x_6780_ == 0)
{
lean_object* v___x_6781_; lean_object* v___x_6782_; 
v___x_6781_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_6782_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_6743_, v_a_6750_, v___x_6781_, v___y_6744_, v_a_6751_);
v___y_6754_ = v___x_6782_;
goto v___jp_6753_;
}
else
{
lean_object* v___x_6783_; 
lean_inc(v___x_6748_);
v___x_6783_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v___x_6748_, v___x_6780_, v___y_6744_, v_a_6751_);
if (lean_ptr_tag(v___x_6783_) == 0)
{
lean_object* v_a_6784_; lean_object* v_a_6785_; lean_object* v___x_6786_; 
v_a_6784_ = lean_ctor_get(v___x_6783_, 0);
lean_inc(v_a_6784_);
v_a_6785_ = lean_ctor_get(v___x_6783_, 1);
lean_inc(v_a_6785_);
lean_dec_ref_known(v___x_6783_, 2);
v___x_6786_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_6743_, v_a_6750_, v_a_6784_, v___y_6744_, v_a_6785_);
v___y_6754_ = v___x_6786_;
goto v___jp_6753_;
}
else
{
lean_object* v_a_6787_; lean_object* v_a_6788_; lean_object* v___x_6790_; uint8_t v_isShared_6791_; uint8_t v_isSharedCheck_6795_; 
lean_dec(v_a_6750_);
lean_dec_ref(v_b_6743_);
lean_dec(v_a_6742_);
lean_dec_ref(v_f_6740_);
v_a_6787_ = lean_ctor_get(v___x_6783_, 0);
v_a_6788_ = lean_ctor_get(v___x_6783_, 1);
v_isSharedCheck_6795_ = !lean_is_exclusive(v___x_6783_);
if (v_isSharedCheck_6795_ == 0)
{
v___x_6790_ = v___x_6783_;
v_isShared_6791_ = v_isSharedCheck_6795_;
goto v_resetjp_6789_;
}
else
{
lean_inc(v_a_6788_);
lean_inc(v_a_6787_);
lean_dec(v___x_6783_);
v___x_6790_ = lean_box(0);
v_isShared_6791_ = v_isSharedCheck_6795_;
goto v_resetjp_6789_;
}
v_resetjp_6789_:
{
lean_object* v___x_6793_; 
if (v_isShared_6791_ == 0)
{
v___x_6793_ = v___x_6790_;
goto v_reusejp_6792_;
}
else
{
lean_object* v_reuseFailAlloc_6794_; 
v_reuseFailAlloc_6794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6794_, 0, v_a_6787_);
lean_ctor_set(v_reuseFailAlloc_6794_, 1, v_a_6788_);
v___x_6793_ = v_reuseFailAlloc_6794_;
goto v_reusejp_6792_;
}
v_reusejp_6792_:
{
return v___x_6793_;
}
}
}
}
v___jp_6753_:
{
if (lean_ptr_tag(v___y_6754_) == 0)
{
lean_object* v_a_6755_; 
v_a_6755_ = lean_ctor_get(v___y_6754_, 0);
lean_inc(v_a_6755_);
if (lean_obj_tag(v_a_6755_) == 0)
{
lean_object* v_a_6756_; lean_object* v___x_6758_; uint8_t v_isShared_6759_; uint8_t v_isSharedCheck_6764_; 
lean_dec(v_a_6742_);
lean_dec_ref(v_f_6740_);
v_a_6756_ = lean_ctor_get(v___y_6754_, 1);
v_isSharedCheck_6764_ = !lean_is_exclusive(v___y_6754_);
if (v_isSharedCheck_6764_ == 0)
{
lean_object* v_unused_6765_; 
v_unused_6765_ = lean_ctor_get(v___y_6754_, 0);
lean_dec(v_unused_6765_);
v___x_6758_ = v___y_6754_;
v_isShared_6759_ = v_isSharedCheck_6764_;
goto v_resetjp_6757_;
}
else
{
lean_inc(v_a_6756_);
lean_dec(v___y_6754_);
v___x_6758_ = lean_box(0);
v_isShared_6759_ = v_isSharedCheck_6764_;
goto v_resetjp_6757_;
}
v_resetjp_6757_:
{
lean_object* v_a_6760_; lean_object* v___x_6762_; 
v_a_6760_ = lean_ctor_get(v_a_6755_, 0);
lean_inc(v_a_6760_);
lean_dec_ref_known(v_a_6755_, 1);
if (v_isShared_6759_ == 0)
{
lean_ctor_set(v___x_6758_, 0, v_a_6760_);
v___x_6762_ = v___x_6758_;
goto v_reusejp_6761_;
}
else
{
lean_object* v_reuseFailAlloc_6763_; 
v_reuseFailAlloc_6763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6763_, 0, v_a_6760_);
lean_ctor_set(v_reuseFailAlloc_6763_, 1, v_a_6756_);
v___x_6762_ = v_reuseFailAlloc_6763_;
goto v_reusejp_6761_;
}
v_reusejp_6761_:
{
return v___x_6762_;
}
}
}
else
{
lean_object* v_a_6766_; lean_object* v_a_6767_; lean_object* v___x_6768_; 
v_a_6766_ = lean_ctor_get(v___y_6754_, 1);
lean_inc(v_a_6766_);
lean_dec_ref_known(v___y_6754_, 2);
v_a_6767_ = lean_ctor_get(v_a_6755_, 0);
lean_inc(v_a_6767_);
lean_dec_ref_known(v_a_6755_, 1);
v___x_6768_ = lean_nat_add(v_a_6742_, v___x_6752_);
lean_dec(v_a_6742_);
v_a_6742_ = v___x_6768_;
v_b_6743_ = v_a_6767_;
v___y_6745_ = v_a_6766_;
goto _start;
}
}
else
{
lean_object* v_a_6770_; lean_object* v_a_6771_; lean_object* v___x_6773_; uint8_t v_isShared_6774_; uint8_t v_isSharedCheck_6778_; 
lean_dec(v_a_6742_);
lean_dec_ref(v_f_6740_);
v_a_6770_ = lean_ctor_get(v___y_6754_, 0);
v_a_6771_ = lean_ctor_get(v___y_6754_, 1);
v_isSharedCheck_6778_ = !lean_is_exclusive(v___y_6754_);
if (v_isSharedCheck_6778_ == 0)
{
v___x_6773_ = v___y_6754_;
v_isShared_6774_ = v_isSharedCheck_6778_;
goto v_resetjp_6772_;
}
else
{
lean_inc(v_a_6771_);
lean_inc(v_a_6770_);
lean_dec(v___y_6754_);
v___x_6773_ = lean_box(0);
v_isShared_6774_ = v_isSharedCheck_6778_;
goto v_resetjp_6772_;
}
v_resetjp_6772_:
{
lean_object* v___x_6776_; 
if (v_isShared_6774_ == 0)
{
v___x_6776_ = v___x_6773_;
goto v_reusejp_6775_;
}
else
{
lean_object* v_reuseFailAlloc_6777_; 
v_reuseFailAlloc_6777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6777_, 0, v_a_6770_);
lean_ctor_set(v_reuseFailAlloc_6777_, 1, v_a_6771_);
v___x_6776_ = v_reuseFailAlloc_6777_;
goto v_reusejp_6775_;
}
v_reusejp_6775_:
{
return v___x_6776_;
}
}
}
}
}
else
{
lean_object* v_a_6796_; lean_object* v_a_6797_; lean_object* v___x_6799_; uint8_t v_isShared_6800_; uint8_t v_isSharedCheck_6804_; 
lean_dec_ref(v_b_6743_);
lean_dec(v_a_6742_);
lean_dec_ref(v_f_6740_);
v_a_6796_ = lean_ctor_get(v___x_6749_, 0);
v_a_6797_ = lean_ctor_get(v___x_6749_, 1);
v_isSharedCheck_6804_ = !lean_is_exclusive(v___x_6749_);
if (v_isSharedCheck_6804_ == 0)
{
v___x_6799_ = v___x_6749_;
v_isShared_6800_ = v_isSharedCheck_6804_;
goto v_resetjp_6798_;
}
else
{
lean_inc(v_a_6797_);
lean_inc(v_a_6796_);
lean_dec(v___x_6749_);
v___x_6799_ = lean_box(0);
v_isShared_6800_ = v_isSharedCheck_6804_;
goto v_resetjp_6798_;
}
v_resetjp_6798_:
{
lean_object* v___x_6802_; 
if (v_isShared_6800_ == 0)
{
v___x_6802_ = v___x_6799_;
goto v_reusejp_6801_;
}
else
{
lean_object* v_reuseFailAlloc_6803_; 
v_reuseFailAlloc_6803_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6803_, 0, v_a_6796_);
lean_ctor_set(v_reuseFailAlloc_6803_, 1, v_a_6797_);
v___x_6802_ = v_reuseFailAlloc_6803_;
goto v_reusejp_6801_;
}
v_reusejp_6801_:
{
return v___x_6802_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg___boxed(lean_object* v_upperBound_6805_, lean_object* v_stxs_6806_, lean_object* v_f_6807_, lean_object* v___x_6808_, lean_object* v_a_6809_, lean_object* v_b_6810_, lean_object* v___y_6811_, lean_object* v___y_6812_){
_start:
{
lean_object* v_res_6813_; 
v_res_6813_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v_upperBound_6805_, v_stxs_6806_, v_f_6807_, v___x_6808_, v_a_6809_, v_b_6810_, v___y_6811_, v___y_6812_);
lean_dec_ref(v___y_6811_);
lean_dec(v___x_6808_);
lean_dec_ref(v_stxs_6806_);
lean_dec(v_upperBound_6805_);
return v_res_6813_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(lean_object* v_f_6814_, lean_object* v_stxs_6815_, lean_object* v_a_6816_, lean_object* v_a_6817_){
_start:
{
lean_object* v___x_6818_; lean_object* v___x_6819_; uint8_t v___x_6820_; 
v___x_6818_ = lean_array_get_size(v_stxs_6815_);
v___x_6819_ = lean_unsigned_to_nat(1u);
v___x_6820_ = lean_nat_dec_eq(v___x_6818_, v___x_6819_);
if (v___x_6820_ == 0)
{
lean_object* v___x_6821_; lean_object* v_acc_6822_; lean_object* v___x_6823_; 
v___x_6821_ = lean_unsigned_to_nat(0u);
v_acc_6822_ = ((lean_object*)(l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0));
v___x_6823_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v___x_6818_, v_stxs_6815_, v_f_6814_, v___x_6818_, v___x_6821_, v_acc_6822_, v_a_6816_, v_a_6817_);
if (lean_ptr_tag(v___x_6823_) == 0)
{
lean_object* v_a_6824_; lean_object* v_a_6825_; lean_object* v___x_6827_; uint8_t v_isShared_6828_; uint8_t v_isSharedCheck_6833_; 
v_a_6824_ = lean_ctor_get(v___x_6823_, 0);
v_a_6825_ = lean_ctor_get(v___x_6823_, 1);
v_isSharedCheck_6833_ = !lean_is_exclusive(v___x_6823_);
if (v_isSharedCheck_6833_ == 0)
{
v___x_6827_ = v___x_6823_;
v_isShared_6828_ = v_isSharedCheck_6833_;
goto v_resetjp_6826_;
}
else
{
lean_inc(v_a_6825_);
lean_inc(v_a_6824_);
lean_dec(v___x_6823_);
v___x_6827_ = lean_box(0);
v_isShared_6828_ = v_isSharedCheck_6833_;
goto v_resetjp_6826_;
}
v_resetjp_6826_:
{
lean_object* v___x_6829_; lean_object* v___x_6831_; 
v___x_6829_ = l_Lean_Fmt_TaggedDoc_join(v_a_6824_);
if (v_isShared_6828_ == 0)
{
lean_ctor_set(v___x_6827_, 0, v___x_6829_);
v___x_6831_ = v___x_6827_;
goto v_reusejp_6830_;
}
else
{
lean_object* v_reuseFailAlloc_6832_; 
v_reuseFailAlloc_6832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6832_, 0, v___x_6829_);
lean_ctor_set(v_reuseFailAlloc_6832_, 1, v_a_6825_);
v___x_6831_ = v_reuseFailAlloc_6832_;
goto v_reusejp_6830_;
}
v_reusejp_6830_:
{
return v___x_6831_;
}
}
}
else
{
lean_object* v_a_6834_; lean_object* v_a_6835_; lean_object* v___x_6837_; uint8_t v_isShared_6838_; uint8_t v_isSharedCheck_6842_; 
v_a_6834_ = lean_ctor_get(v___x_6823_, 0);
v_a_6835_ = lean_ctor_get(v___x_6823_, 1);
v_isSharedCheck_6842_ = !lean_is_exclusive(v___x_6823_);
if (v_isSharedCheck_6842_ == 0)
{
v___x_6837_ = v___x_6823_;
v_isShared_6838_ = v_isSharedCheck_6842_;
goto v_resetjp_6836_;
}
else
{
lean_inc(v_a_6835_);
lean_inc(v_a_6834_);
lean_dec(v___x_6823_);
v___x_6837_ = lean_box(0);
v_isShared_6838_ = v_isSharedCheck_6842_;
goto v_resetjp_6836_;
}
v_resetjp_6836_:
{
lean_object* v___x_6840_; 
if (v_isShared_6838_ == 0)
{
v___x_6840_ = v___x_6837_;
goto v_reusejp_6839_;
}
else
{
lean_object* v_reuseFailAlloc_6841_; 
v_reuseFailAlloc_6841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6841_, 0, v_a_6834_);
lean_ctor_set(v_reuseFailAlloc_6841_, 1, v_a_6835_);
v___x_6840_ = v_reuseFailAlloc_6841_;
goto v_reusejp_6839_;
}
v_reusejp_6839_:
{
return v___x_6840_;
}
}
}
}
else
{
lean_object* v___x_6843_; lean_object* v___x_6844_; lean_object* v___x_6845_; lean_object* v___x_6846_; 
v___x_6843_ = lean_box(0);
v___x_6844_ = lean_unsigned_to_nat(0u);
v___x_6845_ = lean_array_get_borrowed(v___x_6843_, v_stxs_6815_, v___x_6844_);
lean_inc_ref(v_a_6816_);
lean_inc(v___x_6845_);
v___x_6846_ = lean_apply_3(v_f_6814_, v___x_6845_, v_a_6816_, v_a_6817_);
return v___x_6846_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith___boxed(lean_object* v_f_6847_, lean_object* v_stxs_6848_, lean_object* v_a_6849_, lean_object* v_a_6850_){
_start:
{
lean_object* v_res_6851_; 
v_res_6851_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(v_f_6847_, v_stxs_6848_, v_a_6849_, v_a_6850_);
lean_dec_ref(v_a_6849_);
lean_dec_ref(v_stxs_6848_);
return v_res_6851_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0(lean_object* v_upperBound_6852_, lean_object* v_stxs_6853_, lean_object* v_f_6854_, lean_object* v___x_6855_, lean_object* v_inst_6856_, lean_object* v_R_6857_, lean_object* v_a_6858_, lean_object* v_b_6859_, lean_object* v_c_6860_, lean_object* v___y_6861_, lean_object* v___y_6862_){
_start:
{
lean_object* v___x_6863_; 
v___x_6863_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v_upperBound_6852_, v_stxs_6853_, v_f_6854_, v___x_6855_, v_a_6858_, v_b_6859_, v___y_6861_, v___y_6862_);
return v___x_6863_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___boxed(lean_object* v_upperBound_6864_, lean_object* v_stxs_6865_, lean_object* v_f_6866_, lean_object* v___x_6867_, lean_object* v_inst_6868_, lean_object* v_R_6869_, lean_object* v_a_6870_, lean_object* v_b_6871_, lean_object* v_c_6872_, lean_object* v___y_6873_, lean_object* v___y_6874_){
_start:
{
lean_object* v_res_6875_; 
v_res_6875_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0(v_upperBound_6864_, v_stxs_6865_, v_f_6866_, v___x_6867_, v_inst_6868_, v_R_6869_, v_a_6870_, v_b_6871_, v_c_6872_, v___y_6873_, v___y_6874_);
lean_dec_ref(v___y_6873_);
lean_dec(v___x_6867_);
lean_dec_ref(v_stxs_6865_);
lean_dec(v_upperBound_6864_);
return v_res_6875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(lean_object* v_stxs_6876_, lean_object* v_a_6877_, lean_object* v_a_6878_){
_start:
{
lean_object* v___x_6879_; lean_object* v___x_6880_; 
v___x_6879_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmt___boxed), 3, 0);
v___x_6880_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(v___x_6879_, v_stxs_6876_, v_a_6877_, v_a_6878_);
return v___x_6880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments___boxed(lean_object* v_stxs_6881_, lean_object* v_a_6882_, lean_object* v_a_6883_){
_start:
{
lean_object* v_res_6884_; 
v_res_6884_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(v_stxs_6881_, v_a_6882_, v_a_6883_);
lean_dec_ref(v_a_6882_);
lean_dec_ref(v_stxs_6881_);
return v_res_6884_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg(lean_object* v_x_6885_){
_start:
{
lean_object* v___x_6886_; 
v___x_6886_ = lean_obj_tag_nat(v_x_6885_);
return v___x_6886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg___boxed(lean_object* v_x_6887_){
_start:
{
lean_object* v_res_6888_; 
v_res_6888_ = l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg(v_x_6887_);
lean_dec_ref(v_x_6887_);
return v_res_6888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl(lean_object* v_sep_6889_, lean_object* v_x_6890_){
_start:
{
lean_object* v___x_6891_; 
v___x_6891_ = lean_obj_tag_nat(v_x_6890_);
return v___x_6891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___boxed(lean_object* v_sep_6892_, lean_object* v_x_6893_){
_start:
{
lean_object* v_res_6894_; 
v_res_6894_ = l_Lean_Fmt_TrailingGroup_ctorIdx___impl(v_sep_6892_, v_x_6893_);
lean_dec_ref(v_x_6893_);
lean_dec_ref(v_sep_6892_);
return v_res_6894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim___redArg(lean_object* v_t_6895_, lean_object* v_k_6896_){
_start:
{
lean_object* v_g_6897_; lean_object* v___x_6898_; 
v_g_6897_ = lean_ctor_get(v_t_6895_, 0);
lean_inc_ref(v_g_6897_);
lean_dec_ref(v_t_6895_);
v___x_6898_ = lean_apply_1(v_k_6896_, v_g_6897_);
return v___x_6898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim(lean_object* v_sep_6899_, lean_object* v_motive_6900_, lean_object* v_ctorIdx_6901_, lean_object* v_t_6902_, lean_object* v_h_6903_, lean_object* v_k_6904_){
_start:
{
lean_object* v___x_6905_; 
v___x_6905_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6902_, v_k_6904_);
return v___x_6905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim___boxed(lean_object* v_sep_6906_, lean_object* v_motive_6907_, lean_object* v_ctorIdx_6908_, lean_object* v_t_6909_, lean_object* v_h_6910_, lean_object* v_k_6911_){
_start:
{
lean_object* v_res_6912_; 
v_res_6912_ = l_Lean_Fmt_TrailingGroup_ctorElim(v_sep_6906_, v_motive_6907_, v_ctorIdx_6908_, v_t_6909_, v_h_6910_, v_k_6911_);
lean_dec(v_ctorIdx_6908_);
lean_dec_ref(v_sep_6906_);
return v_res_6912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim___redArg(lean_object* v_t_6913_, lean_object* v_group_6914_){
_start:
{
lean_object* v___x_6915_; 
v___x_6915_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6913_, v_group_6914_);
return v___x_6915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim(lean_object* v_sep_6916_, lean_object* v_motive_6917_, lean_object* v_t_6918_, lean_object* v_h_6919_, lean_object* v_group_6920_){
_start:
{
lean_object* v___x_6921_; 
v___x_6921_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6918_, v_group_6920_);
return v___x_6921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim___boxed(lean_object* v_sep_6922_, lean_object* v_motive_6923_, lean_object* v_t_6924_, lean_object* v_h_6925_, lean_object* v_group_6926_){
_start:
{
lean_object* v_res_6927_; 
v_res_6927_ = l_Lean_Fmt_TrailingGroup_group_elim(v_sep_6922_, v_motive_6923_, v_t_6924_, v_h_6925_, v_group_6926_);
lean_dec_ref(v_sep_6922_);
return v_res_6927_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim___redArg(lean_object* v_t_6928_, lean_object* v_trailing_6929_){
_start:
{
lean_object* v___x_6930_; 
v___x_6930_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6928_, v_trailing_6929_);
return v___x_6930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim(lean_object* v_sep_6931_, lean_object* v_motive_6932_, lean_object* v_t_6933_, lean_object* v_h_6934_, lean_object* v_trailing_6935_){
_start:
{
lean_object* v___x_6936_; 
v___x_6936_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6933_, v_trailing_6935_);
return v___x_6936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim___boxed(lean_object* v_sep_6937_, lean_object* v_motive_6938_, lean_object* v_t_6939_, lean_object* v_h_6940_, lean_object* v_trailing_6941_){
_start:
{
lean_object* v_res_6942_; 
v_res_6942_ = l_Lean_Fmt_TrailingGroup_trailing_elim(v_sep_6937_, v_motive_6938_, v_t_6939_, v_h_6940_, v_trailing_6941_);
lean_dec_ref(v_sep_6937_);
return v_res_6942_;
}
}
static lean_object* _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_6943_; lean_object* v___x_6944_; 
v___x_6943_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_6944_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6944_, 0, v___x_6943_);
return v___x_6944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg(){
_start:
{
lean_object* v___x_6946_; 
v___x_6946_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0);
return v___x_6946_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___boxed(lean_object* v___dummy_6947_){
_start:
{
lean_object* v_res_6948_; 
v_res_6948_ = l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg();
return v_res_6948_;
}
}
static lean_object* _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0(void){
_start:
{
lean_object* v___x_6949_; 
v___x_6949_ = l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg();
return v___x_6949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default(lean_object* v_sep_6950_){
_start:
{
lean_object* v___x_6951_; 
v___x_6951_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___boxed(lean_object* v_sep_6952_){
_start:
{
lean_object* v_res_6953_; 
v_res_6953_ = l_Lean_Fmt_instInhabitedTrailingGroup_default(v_sep_6952_);
lean_dec_ref(v_sep_6952_);
return v_res_6953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___redArg(){
_start:
{
lean_object* v___x_6955_; 
v___x_6955_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___redArg___boxed(lean_object* v___dummy_6956_){
_start:
{
lean_object* v_res_6957_; 
v_res_6957_ = l_Lean_Fmt_instInhabitedTrailingGroup___redArg();
return v_res_6957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup(lean_object* v_a_6958_){
_start:
{
lean_object* v___x_6959_; 
v___x_6959_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___boxed(lean_object* v_a_6960_){
_start:
{
lean_object* v_res_6961_; 
v_res_6961_ = l_Lean_Fmt_instInhabitedTrailingGroup(v_a_6960_);
lean_dec_ref(v_a_6960_);
return v_res_6961_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(lean_object* v_upperBound_6962_, lean_object* v_elemsAndSeps_6963_, lean_object* v_pendingGroup_6964_, lean_object* v___x_6965_, lean_object* v_a_6966_, lean_object* v_b_6967_, lean_object* v___y_6968_, lean_object* v___y_6969_){
_start:
{
lean_object* v_a_6971_; lean_object* v_a_6972_; uint8_t v___x_6976_; 
v___x_6976_ = lean_nat_dec_lt(v_a_6966_, v_upperBound_6962_);
if (v___x_6976_ == 0)
{
lean_object* v___x_6977_; 
lean_dec(v_a_6966_);
lean_dec_ref(v_pendingGroup_6964_);
v___x_6977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6977_, 0, v_b_6967_);
lean_ctor_set(v___x_6977_, 1, v___y_6969_);
return v___x_6977_;
}
else
{
lean_object* v___x_6978_; lean_object* v___x_6979_; 
v___x_6978_ = lean_array_fget_borrowed(v_elemsAndSeps_6963_, v_a_6966_);
lean_inc(v___x_6978_);
v___x_6979_ = l_Lean_Fmt_fmt(v___x_6978_, v___y_6968_, v___y_6969_);
if (lean_ptr_tag(v___x_6979_) == 0)
{
lean_object* v_a_6980_; lean_object* v_a_6981_; lean_object* v_fst_6982_; lean_object* v_snd_6983_; lean_object* v___x_6985_; uint8_t v_isShared_6986_; uint8_t v_isSharedCheck_7030_; 
v_a_6980_ = lean_ctor_get(v___x_6979_, 0);
lean_inc(v_a_6980_);
v_a_6981_ = lean_ctor_get(v___x_6979_, 1);
lean_inc(v_a_6981_);
lean_dec_ref_known(v___x_6979_, 2);
v_fst_6982_ = lean_ctor_get(v_b_6967_, 0);
v_snd_6983_ = lean_ctor_get(v_b_6967_, 1);
v_isSharedCheck_7030_ = !lean_is_exclusive(v_b_6967_);
if (v_isSharedCheck_7030_ == 0)
{
v___x_6985_ = v_b_6967_;
v_isShared_6986_ = v_isSharedCheck_7030_;
goto v_resetjp_6984_;
}
else
{
lean_inc(v_snd_6983_);
lean_inc(v_fst_6982_);
lean_dec(v_b_6967_);
v___x_6985_ = lean_box(0);
v_isShared_6986_ = v_isSharedCheck_7030_;
goto v_resetjp_6984_;
}
v_resetjp_6984_:
{
lean_object* v___x_6987_; lean_object* v___x_6988_; lean_object* v___x_6989_; lean_object* v___y_6991_; uint8_t v___y_7019_; lean_object* v___x_7026_; lean_object* v___x_7027_; uint8_t v___x_7028_; 
v___x_6987_ = lean_unsigned_to_nat(0u);
v___x_6988_ = lean_box(0);
v___x_6989_ = lean_array_push(v_snd_6983_, v_a_6980_);
v___x_7026_ = lean_unsigned_to_nat(2u);
v___x_7027_ = lean_nat_mod(v_a_6966_, v___x_7026_);
v___x_7028_ = lean_nat_dec_eq(v___x_7027_, v___x_6987_);
lean_dec(v___x_7027_);
if (v___x_7028_ == 0)
{
v___y_7019_ = v___x_6976_;
goto v___jp_7018_;
}
else
{
uint8_t v___x_7029_; 
v___x_7029_ = 0;
v___y_7019_ = v___x_7029_;
goto v___jp_7018_;
}
v___jp_6990_:
{
uint8_t v___x_6992_; lean_object* v___x_6993_; 
v___x_6992_ = 0;
v___x_6993_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v___y_6991_, v___x_6992_, v___y_6968_, v_a_6981_);
if (lean_ptr_tag(v___x_6993_) == 0)
{
lean_object* v_a_6994_; lean_object* v_a_6995_; uint8_t v___x_6996_; 
v_a_6994_ = lean_ctor_get(v___x_6993_, 0);
lean_inc(v_a_6994_);
v_a_6995_ = lean_ctor_get(v___x_6993_, 1);
lean_inc(v_a_6995_);
lean_dec_ref_known(v___x_6993_, 2);
v___x_6996_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_6994_);
if (v___x_6996_ == 0)
{
lean_object* v___x_6997_; lean_object* v___x_6998_; lean_object* v___x_6999_; lean_object* v___x_7000_; lean_object* v___x_7002_; 
v___x_6997_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_6997_, 0, v___x_6989_);
v___x_6998_ = lean_array_push(v_fst_6982_, v___x_6997_);
v___x_6999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6999_, 0, v_a_6994_);
v___x_7000_ = lean_array_push(v___x_6998_, v___x_6999_);
lean_inc_ref(v_pendingGroup_6964_);
if (v_isShared_6986_ == 0)
{
lean_ctor_set(v___x_6985_, 1, v_pendingGroup_6964_);
lean_ctor_set(v___x_6985_, 0, v___x_7000_);
v___x_7002_ = v___x_6985_;
goto v_reusejp_7001_;
}
else
{
lean_object* v_reuseFailAlloc_7003_; 
v_reuseFailAlloc_7003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7003_, 0, v___x_7000_);
lean_ctor_set(v_reuseFailAlloc_7003_, 1, v_pendingGroup_6964_);
v___x_7002_ = v_reuseFailAlloc_7003_;
goto v_reusejp_7001_;
}
v_reusejp_7001_:
{
v_a_6971_ = v___x_7002_;
v_a_6972_ = v_a_6995_;
goto v___jp_6970_;
}
}
else
{
lean_object* v___x_7005_; 
lean_dec(v_a_6994_);
if (v_isShared_6986_ == 0)
{
lean_ctor_set(v___x_6985_, 1, v___x_6989_);
v___x_7005_ = v___x_6985_;
goto v_reusejp_7004_;
}
else
{
lean_object* v_reuseFailAlloc_7006_; 
v_reuseFailAlloc_7006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7006_, 0, v_fst_6982_);
lean_ctor_set(v_reuseFailAlloc_7006_, 1, v___x_6989_);
v___x_7005_ = v_reuseFailAlloc_7006_;
goto v_reusejp_7004_;
}
v_reusejp_7004_:
{
v_a_6971_ = v___x_7005_;
v_a_6972_ = v_a_6995_;
goto v___jp_6970_;
}
}
}
else
{
lean_object* v_a_7007_; lean_object* v_a_7008_; lean_object* v___x_7010_; uint8_t v_isShared_7011_; uint8_t v_isSharedCheck_7015_; 
lean_dec_ref(v___x_6989_);
lean_del_object(v___x_6985_);
lean_dec(v_fst_6982_);
lean_dec(v_a_6966_);
lean_dec_ref(v_pendingGroup_6964_);
v_a_7007_ = lean_ctor_get(v___x_6993_, 0);
v_a_7008_ = lean_ctor_get(v___x_6993_, 1);
v_isSharedCheck_7015_ = !lean_is_exclusive(v___x_6993_);
if (v_isSharedCheck_7015_ == 0)
{
v___x_7010_ = v___x_6993_;
v_isShared_7011_ = v_isSharedCheck_7015_;
goto v_resetjp_7009_;
}
else
{
lean_inc(v_a_7008_);
lean_inc(v_a_7007_);
lean_dec(v___x_6993_);
v___x_7010_ = lean_box(0);
v_isShared_7011_ = v_isSharedCheck_7015_;
goto v_resetjp_7009_;
}
v_resetjp_7009_:
{
lean_object* v___x_7013_; 
if (v_isShared_7011_ == 0)
{
v___x_7013_ = v___x_7010_;
goto v_reusejp_7012_;
}
else
{
lean_object* v_reuseFailAlloc_7014_; 
v_reuseFailAlloc_7014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7014_, 0, v_a_7007_);
lean_ctor_set(v_reuseFailAlloc_7014_, 1, v_a_7008_);
v___x_7013_ = v_reuseFailAlloc_7014_;
goto v_reusejp_7012_;
}
v_reusejp_7012_:
{
return v___x_7013_;
}
}
}
}
v___jp_7016_:
{
lean_object* v___x_7017_; 
v___x_7017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7017_, 0, v_fst_6982_);
lean_ctor_set(v___x_7017_, 1, v___x_6989_);
v_a_6971_ = v___x_7017_;
v_a_6972_ = v_a_6981_;
goto v___jp_6970_;
}
v___jp_7018_:
{
lean_object* v___x_7020_; lean_object* v___x_7021_; uint8_t v___x_7022_; 
v___x_7020_ = lean_unsigned_to_nat(1u);
v___x_7021_ = lean_nat_sub(v___x_6965_, v___x_7020_);
v___x_7022_ = lean_nat_dec_lt(v_a_6966_, v___x_7021_);
lean_dec(v___x_7021_);
if (v___x_7022_ == 0)
{
lean_del_object(v___x_6985_);
goto v___jp_7016_;
}
else
{
if (v___y_7019_ == 0)
{
lean_del_object(v___x_6985_);
goto v___jp_7016_;
}
else
{
uint8_t v___x_7023_; 
lean_inc(v___x_6978_);
v___x_7023_ = l_Lean_Syntax_matchesNull(v___x_6978_, v___x_6987_);
if (v___x_7023_ == 0)
{
lean_inc(v___x_6978_);
v___y_6991_ = v___x_6978_;
goto v___jp_6990_;
}
else
{
lean_object* v___x_7024_; lean_object* v___x_7025_; 
v___x_7024_ = lean_nat_sub(v_a_6966_, v___x_7020_);
v___x_7025_ = lean_array_get_borrowed(v___x_6988_, v_elemsAndSeps_6963_, v___x_7024_);
lean_dec(v___x_7024_);
lean_inc(v___x_7025_);
v___y_6991_ = v___x_7025_;
goto v___jp_6990_;
}
}
}
}
}
}
else
{
lean_object* v_a_7031_; lean_object* v_a_7032_; lean_object* v___x_7034_; uint8_t v_isShared_7035_; uint8_t v_isSharedCheck_7039_; 
lean_dec_ref(v_b_6967_);
lean_dec(v_a_6966_);
lean_dec_ref(v_pendingGroup_6964_);
v_a_7031_ = lean_ctor_get(v___x_6979_, 0);
v_a_7032_ = lean_ctor_get(v___x_6979_, 1);
v_isSharedCheck_7039_ = !lean_is_exclusive(v___x_6979_);
if (v_isSharedCheck_7039_ == 0)
{
v___x_7034_ = v___x_6979_;
v_isShared_7035_ = v_isSharedCheck_7039_;
goto v_resetjp_7033_;
}
else
{
lean_inc(v_a_7032_);
lean_inc(v_a_7031_);
lean_dec(v___x_6979_);
v___x_7034_ = lean_box(0);
v_isShared_7035_ = v_isSharedCheck_7039_;
goto v_resetjp_7033_;
}
v_resetjp_7033_:
{
lean_object* v___x_7037_; 
if (v_isShared_7035_ == 0)
{
v___x_7037_ = v___x_7034_;
goto v_reusejp_7036_;
}
else
{
lean_object* v_reuseFailAlloc_7038_; 
v_reuseFailAlloc_7038_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7038_, 0, v_a_7031_);
lean_ctor_set(v_reuseFailAlloc_7038_, 1, v_a_7032_);
v___x_7037_ = v_reuseFailAlloc_7038_;
goto v_reusejp_7036_;
}
v_reusejp_7036_:
{
return v___x_7037_;
}
}
}
}
v___jp_6970_:
{
lean_object* v___x_6973_; lean_object* v___x_6974_; 
v___x_6973_ = lean_unsigned_to_nat(1u);
v___x_6974_ = lean_nat_add(v_a_6966_, v___x_6973_);
lean_dec(v_a_6966_);
v_a_6966_ = v___x_6974_;
v_b_6967_ = v_a_6971_;
v___y_6969_ = v_a_6972_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg___boxed(lean_object* v_upperBound_7040_, lean_object* v_elemsAndSeps_7041_, lean_object* v_pendingGroup_7042_, lean_object* v___x_7043_, lean_object* v_a_7044_, lean_object* v_b_7045_, lean_object* v___y_7046_, lean_object* v___y_7047_){
_start:
{
lean_object* v_res_7048_; 
v_res_7048_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v_upperBound_7040_, v_elemsAndSeps_7041_, v_pendingGroup_7042_, v___x_7043_, v_a_7044_, v_b_7045_, v___y_7046_, v___y_7047_);
lean_dec_ref(v___y_7046_);
lean_dec(v___x_7043_);
lean_dec_ref(v_elemsAndSeps_7041_);
lean_dec(v_upperBound_7040_);
return v_res_7048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(lean_object* v_sep_7053_, lean_object* v_stxs_7054_, lean_object* v_a_7055_, lean_object* v_a_7056_){
_start:
{
lean_object* v___x_7057_; lean_object* v___x_7058_; lean_object* v_acc_7059_; lean_object* v___x_7060_; lean_object* v___x_7061_; 
v___x_7057_ = lean_unsigned_to_nat(0u);
v___x_7058_ = lean_array_get_size(v_stxs_7054_);
v_acc_7059_ = ((lean_object*)(l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__0));
v___x_7060_ = ((lean_object*)(l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__1));
v___x_7061_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v___x_7058_, v_stxs_7054_, v_acc_7059_, v___x_7058_, v___x_7057_, v___x_7060_, v_a_7055_, v_a_7056_);
if (lean_ptr_tag(v___x_7061_) == 0)
{
lean_object* v_a_7062_; lean_object* v_a_7063_; lean_object* v___x_7065_; uint8_t v_isShared_7066_; uint8_t v_isSharedCheck_7079_; 
v_a_7062_ = lean_ctor_get(v___x_7061_, 0);
v_a_7063_ = lean_ctor_get(v___x_7061_, 1);
v_isSharedCheck_7079_ = !lean_is_exclusive(v___x_7061_);
if (v_isSharedCheck_7079_ == 0)
{
v___x_7065_ = v___x_7061_;
v_isShared_7066_ = v_isSharedCheck_7079_;
goto v_resetjp_7064_;
}
else
{
lean_inc(v_a_7063_);
lean_inc(v_a_7062_);
lean_dec(v___x_7061_);
v___x_7065_ = lean_box(0);
v_isShared_7066_ = v_isSharedCheck_7079_;
goto v_resetjp_7064_;
}
v_resetjp_7064_:
{
lean_object* v_fst_7067_; lean_object* v_snd_7068_; lean_object* v___x_7069_; uint8_t v___x_7070_; 
v_fst_7067_ = lean_ctor_get(v_a_7062_, 0);
lean_inc(v_fst_7067_);
v_snd_7068_ = lean_ctor_get(v_a_7062_, 1);
lean_inc(v_snd_7068_);
lean_dec(v_a_7062_);
v___x_7069_ = lean_array_get_size(v_snd_7068_);
v___x_7070_ = lean_nat_dec_eq(v___x_7069_, v___x_7057_);
if (v___x_7070_ == 0)
{
lean_object* v___x_7071_; lean_object* v___x_7072_; lean_object* v___x_7074_; 
v___x_7071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7071_, 0, v_snd_7068_);
v___x_7072_ = lean_array_push(v_fst_7067_, v___x_7071_);
if (v_isShared_7066_ == 0)
{
lean_ctor_set(v___x_7065_, 0, v___x_7072_);
v___x_7074_ = v___x_7065_;
goto v_reusejp_7073_;
}
else
{
lean_object* v_reuseFailAlloc_7075_; 
v_reuseFailAlloc_7075_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7075_, 0, v___x_7072_);
lean_ctor_set(v_reuseFailAlloc_7075_, 1, v_a_7063_);
v___x_7074_ = v_reuseFailAlloc_7075_;
goto v_reusejp_7073_;
}
v_reusejp_7073_:
{
return v___x_7074_;
}
}
else
{
lean_object* v___x_7077_; 
lean_dec(v_snd_7068_);
if (v_isShared_7066_ == 0)
{
lean_ctor_set(v___x_7065_, 0, v_fst_7067_);
v___x_7077_ = v___x_7065_;
goto v_reusejp_7076_;
}
else
{
lean_object* v_reuseFailAlloc_7078_; 
v_reuseFailAlloc_7078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7078_, 0, v_fst_7067_);
lean_ctor_set(v_reuseFailAlloc_7078_, 1, v_a_7063_);
v___x_7077_ = v_reuseFailAlloc_7078_;
goto v_reusejp_7076_;
}
v_reusejp_7076_:
{
return v___x_7077_;
}
}
}
}
else
{
lean_object* v_a_7080_; lean_object* v_a_7081_; lean_object* v___x_7083_; uint8_t v_isShared_7084_; uint8_t v_isSharedCheck_7088_; 
v_a_7080_ = lean_ctor_get(v___x_7061_, 0);
v_a_7081_ = lean_ctor_get(v___x_7061_, 1);
v_isSharedCheck_7088_ = !lean_is_exclusive(v___x_7061_);
if (v_isSharedCheck_7088_ == 0)
{
v___x_7083_ = v___x_7061_;
v_isShared_7084_ = v_isSharedCheck_7088_;
goto v_resetjp_7082_;
}
else
{
lean_inc(v_a_7081_);
lean_inc(v_a_7080_);
lean_dec(v___x_7061_);
v___x_7083_ = lean_box(0);
v_isShared_7084_ = v_isSharedCheck_7088_;
goto v_resetjp_7082_;
}
v_resetjp_7082_:
{
lean_object* v___x_7086_; 
if (v_isShared_7084_ == 0)
{
v___x_7086_ = v___x_7083_;
goto v_reusejp_7085_;
}
else
{
lean_object* v_reuseFailAlloc_7087_; 
v_reuseFailAlloc_7087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7087_, 0, v_a_7080_);
lean_ctor_set(v_reuseFailAlloc_7087_, 1, v_a_7081_);
v___x_7086_ = v_reuseFailAlloc_7087_;
goto v_reusejp_7085_;
}
v_reusejp_7085_:
{
return v___x_7086_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___boxed(lean_object* v_sep_7089_, lean_object* v_stxs_7090_, lean_object* v_a_7091_, lean_object* v_a_7092_){
_start:
{
lean_object* v_res_7093_; 
v_res_7093_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7089_, v_stxs_7090_, v_a_7091_, v_a_7092_);
lean_dec_ref(v_a_7091_);
lean_dec_ref(v_stxs_7090_);
lean_dec_ref(v_sep_7089_);
return v_res_7093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups(lean_object* v_ks_7094_, lean_object* v_sep_7095_, lean_object* v_stxs_7096_, lean_object* v_a_7097_, lean_object* v_a_7098_){
_start:
{
lean_object* v___x_7099_; 
v___x_7099_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7095_, v_stxs_7096_, v_a_7097_, v_a_7098_);
return v___x_7099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___boxed(lean_object* v_ks_7100_, lean_object* v_sep_7101_, lean_object* v_stxs_7102_, lean_object* v_a_7103_, lean_object* v_a_7104_){
_start:
{
lean_object* v_res_7105_; 
v_res_7105_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups(v_ks_7100_, v_sep_7101_, v_stxs_7102_, v_a_7103_, v_a_7104_);
lean_dec_ref(v_a_7103_);
lean_dec_ref(v_stxs_7102_);
lean_dec_ref(v_sep_7101_);
lean_dec(v_ks_7100_);
return v_res_7105_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0(lean_object* v_upperBound_7106_, lean_object* v_elemsAndSeps_7107_, lean_object* v_sep_7108_, lean_object* v_pendingGroup_7109_, lean_object* v___x_7110_, lean_object* v_inst_7111_, lean_object* v_R_7112_, lean_object* v_a_7113_, lean_object* v_b_7114_, lean_object* v_c_7115_, lean_object* v___y_7116_, lean_object* v___y_7117_){
_start:
{
lean_object* v___x_7118_; 
v___x_7118_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v_upperBound_7106_, v_elemsAndSeps_7107_, v_pendingGroup_7109_, v___x_7110_, v_a_7113_, v_b_7114_, v___y_7116_, v___y_7117_);
return v___x_7118_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___boxed(lean_object* v_upperBound_7119_, lean_object* v_elemsAndSeps_7120_, lean_object* v_sep_7121_, lean_object* v_pendingGroup_7122_, lean_object* v___x_7123_, lean_object* v_inst_7124_, lean_object* v_R_7125_, lean_object* v_a_7126_, lean_object* v_b_7127_, lean_object* v_c_7128_, lean_object* v___y_7129_, lean_object* v___y_7130_){
_start:
{
lean_object* v_res_7131_; 
v_res_7131_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0(v_upperBound_7119_, v_elemsAndSeps_7120_, v_sep_7121_, v_pendingGroup_7122_, v___x_7123_, v_inst_7124_, v_R_7125_, v_a_7126_, v_b_7127_, v_c_7128_, v___y_7129_, v___y_7130_);
lean_dec_ref(v___y_7129_);
lean_dec(v___x_7123_);
lean_dec_ref(v_sep_7121_);
lean_dec_ref(v_elemsAndSeps_7120_);
lean_dec(v_upperBound_7119_);
return v_res_7131_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(lean_object* v_sep_7135_, size_t v_sz_7136_, size_t v_i_7137_, lean_object* v_bs_7138_){
_start:
{
uint8_t v___x_7139_; 
v___x_7139_ = lean_usize_dec_lt(v_i_7137_, v_sz_7136_);
if (v___x_7139_ == 0)
{
lean_dec_ref(v_sep_7135_);
return v_bs_7138_;
}
else
{
lean_object* v_v_7140_; lean_object* v___x_7141_; lean_object* v_bs_x27_7142_; lean_object* v___y_7144_; 
v_v_7140_ = lean_array_uget(v_bs_7138_, v_i_7137_);
v___x_7141_ = lean_unsigned_to_nat(0u);
v_bs_x27_7142_ = lean_array_uset(v_bs_7138_, v_i_7137_, v___x_7141_);
if (lean_obj_tag(v_v_7140_) == 0)
{
lean_object* v_g_7149_; lean_object* v___x_7150_; lean_object* v___x_7151_; 
v_g_7149_ = lean_ctor_get(v_v_7140_, 0);
lean_inc_ref(v_g_7149_);
lean_dec_ref_known(v_v_7140_, 1);
v___x_7150_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___closed__0));
lean_inc_ref(v_sep_7135_);
v___x_7151_ = l_Lean_Fmt_Layouts_sepArray(v_sep_7135_, v_g_7149_, v___x_7150_);
lean_dec_ref(v_g_7149_);
v___y_7144_ = v___x_7151_;
goto v___jp_7143_;
}
else
{
lean_object* v_t_7152_; 
v_t_7152_ = lean_ctor_get(v_v_7140_, 0);
lean_inc_ref(v_t_7152_);
lean_dec_ref_known(v_v_7140_, 1);
v___y_7144_ = v_t_7152_;
goto v___jp_7143_;
}
v___jp_7143_:
{
size_t v___x_7145_; size_t v___x_7146_; lean_object* v___x_7147_; 
v___x_7145_ = ((size_t)1ULL);
v___x_7146_ = lean_usize_add(v_i_7137_, v___x_7145_);
v___x_7147_ = lean_array_uset(v_bs_x27_7142_, v_i_7137_, v___y_7144_);
v_i_7137_ = v___x_7146_;
v_bs_7138_ = v___x_7147_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___boxed(lean_object* v_sep_7153_, lean_object* v_sz_7154_, lean_object* v_i_7155_, lean_object* v_bs_7156_){
_start:
{
size_t v_sz_boxed_7157_; size_t v_i_boxed_7158_; lean_object* v_res_7159_; 
v_sz_boxed_7157_ = lean_unbox_usize(v_sz_7154_);
lean_dec(v_sz_7154_);
v_i_boxed_7158_ = lean_unbox_usize(v_i_7155_);
lean_dec(v_i_7155_);
v_res_7159_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(v_sep_7153_, v_sz_boxed_7157_, v_i_boxed_7158_, v_bs_7156_);
return v_res_7159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(lean_object* v_sep_7160_, lean_object* v_stxs_7161_, lean_object* v_a_7162_, lean_object* v_a_7163_){
_start:
{
lean_object* v___x_7164_; 
v___x_7164_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7160_, v_stxs_7161_, v_a_7162_, v_a_7163_);
if (lean_ptr_tag(v___x_7164_) == 0)
{
lean_object* v_a_7165_; lean_object* v_a_7166_; lean_object* v___x_7168_; uint8_t v_isShared_7169_; uint8_t v_isSharedCheck_7177_; 
v_a_7165_ = lean_ctor_get(v___x_7164_, 0);
v_a_7166_ = lean_ctor_get(v___x_7164_, 1);
v_isSharedCheck_7177_ = !lean_is_exclusive(v___x_7164_);
if (v_isSharedCheck_7177_ == 0)
{
v___x_7168_ = v___x_7164_;
v_isShared_7169_ = v_isSharedCheck_7177_;
goto v_resetjp_7167_;
}
else
{
lean_inc(v_a_7166_);
lean_inc(v_a_7165_);
lean_dec(v___x_7164_);
v___x_7168_ = lean_box(0);
v_isShared_7169_ = v_isSharedCheck_7177_;
goto v_resetjp_7167_;
}
v_resetjp_7167_:
{
size_t v_sz_7170_; size_t v___x_7171_; lean_object* v___x_7172_; lean_object* v___x_7173_; lean_object* v___x_7175_; 
v_sz_7170_ = lean_array_size(v_a_7165_);
v___x_7171_ = ((size_t)0ULL);
v___x_7172_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(v_sep_7160_, v_sz_7170_, v___x_7171_, v_a_7165_);
v___x_7173_ = l_Lean_Fmt_TaggedDoc_join(v___x_7172_);
if (v_isShared_7169_ == 0)
{
lean_ctor_set(v___x_7168_, 0, v___x_7173_);
v___x_7175_ = v___x_7168_;
goto v_reusejp_7174_;
}
else
{
lean_object* v_reuseFailAlloc_7176_; 
v_reuseFailAlloc_7176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7176_, 0, v___x_7173_);
lean_ctor_set(v_reuseFailAlloc_7176_, 1, v_a_7166_);
v___x_7175_ = v_reuseFailAlloc_7176_;
goto v_reusejp_7174_;
}
v_reusejp_7174_:
{
return v___x_7175_;
}
}
}
else
{
lean_object* v_a_7178_; lean_object* v_a_7179_; lean_object* v___x_7181_; uint8_t v_isShared_7182_; uint8_t v_isSharedCheck_7186_; 
lean_dec_ref(v_sep_7160_);
v_a_7178_ = lean_ctor_get(v___x_7164_, 0);
v_a_7179_ = lean_ctor_get(v___x_7164_, 1);
v_isSharedCheck_7186_ = !lean_is_exclusive(v___x_7164_);
if (v_isSharedCheck_7186_ == 0)
{
v___x_7181_ = v___x_7164_;
v_isShared_7182_ = v_isSharedCheck_7186_;
goto v_resetjp_7180_;
}
else
{
lean_inc(v_a_7179_);
lean_inc(v_a_7178_);
lean_dec(v___x_7164_);
v___x_7181_ = lean_box(0);
v_isShared_7182_ = v_isSharedCheck_7186_;
goto v_resetjp_7180_;
}
v_resetjp_7180_:
{
lean_object* v___x_7184_; 
if (v_isShared_7182_ == 0)
{
v___x_7184_ = v___x_7181_;
goto v_reusejp_7183_;
}
else
{
lean_object* v_reuseFailAlloc_7185_; 
v_reuseFailAlloc_7185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7185_, 0, v_a_7178_);
lean_ctor_set(v_reuseFailAlloc_7185_, 1, v_a_7179_);
v___x_7184_ = v_reuseFailAlloc_7185_;
goto v_reusejp_7183_;
}
v_reusejp_7183_:
{
return v___x_7184_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg___boxed(lean_object* v_sep_7187_, lean_object* v_stxs_7188_, lean_object* v_a_7189_, lean_object* v_a_7190_){
_start:
{
lean_object* v_res_7191_; 
v_res_7191_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(v_sep_7187_, v_stxs_7188_, v_a_7189_, v_a_7190_);
lean_dec_ref(v_a_7189_);
lean_dec_ref(v_stxs_7188_);
return v_res_7191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments(lean_object* v_ks_7192_, lean_object* v_sep_7193_, lean_object* v_stxs_7194_, lean_object* v_a_7195_, lean_object* v_a_7196_){
_start:
{
lean_object* v___x_7197_; 
v___x_7197_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(v_sep_7193_, v_stxs_7194_, v_a_7195_, v_a_7196_);
return v___x_7197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___boxed(lean_object* v_ks_7198_, lean_object* v_sep_7199_, lean_object* v_stxs_7200_, lean_object* v_a_7201_, lean_object* v_a_7202_){
_start:
{
lean_object* v_res_7203_; 
v_res_7203_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments(v_ks_7198_, v_sep_7199_, v_stxs_7200_, v_a_7201_, v_a_7202_);
lean_dec_ref(v_a_7201_);
lean_dec_ref(v_stxs_7200_);
lean_dec(v_ks_7198_);
return v_res_7203_;
}
}
lean_object* runtime_initialize_Lean_Fmt_FmtM_Layouts(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_Util_RangeTree(uint8_t builtin);
lean_object* runtime_initialize_Lean_Fmt_FmtM_Comments(uint8_t builtin);
lean_object* runtime_initialize_Init_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Fmt_FmtM_Layouts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_Util_RangeTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_Comments(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Term_Basic(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Fmt_FmtM_Layouts(uint8_t builtin);
lean_object* initialize_Lean_Fmt_Util_RangeTree(uint8_t builtin);
lean_object* initialize_Lean_Fmt_FmtM_Comments(uint8_t builtin);
lean_object* initialize_Lean_Parser_Term_Basic(uint8_t builtin);
lean_object* initialize_Init_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Fmt_FmtM_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Fmt_FmtM_Layouts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_Util_RangeTree(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Fmt_FmtM_Comments(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Term_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Fmt_FmtM_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Fmt_FmtM_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
