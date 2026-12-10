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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Fmt_CommentCollector_Context_trailingComments(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailInfo(lean_object*);
lean_object* l_Lean_SourceInfo_getRange_x3f(uint8_t, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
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
lean_object* l_String_Slice_Pos_get_x3f(lean_object*, lean_object*);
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
lean_object* l_Lean_Fmt_addBuiltinFmtProvider(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x3f(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_TaggedDoc_taggedNode___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Fmt_addBuiltinCommentCollector(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_FmtM_run___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_FmtM_run(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_Fmt_getLineInfo_x21___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__1___boxed(lean_object*, lean_object*);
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
static const lean_closure_object l_Lean_Fmt_getLineInfo_x21___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Fmt_getLineInfo_x21___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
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
static const lean_array_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__0_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "_private.Lean.Fmt.FmtM.Basic.0.Lean.Fmt.quantifierChain"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__1 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__1_value;
static const lean_string_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__2 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__2_value;
static lean_once_cell_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0 = (const lean_object*)&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_();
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
if (lean_obj_tag(v___x_15_) == 0)
{
v_i_8_ = v_n_13_;
goto _start;
}
else
{
lean_dec(v_n_13_);
return v___x_15_;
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
if (lean_obj_tag(v_fst_45_) == 0)
{
return v___x_40_;
}
else
{
lean_object* v_val_46_; 
v_val_46_ = lean_ctor_get(v_fst_45_, 0);
lean_inc(v_val_46_);
lean_dec_ref_known(v_fst_45_, 1);
return v_val_46_;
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
if (lean_obj_tag(v___x_55_) == 1)
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
v___x_57_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_57_, 0, v___x_56_);
lean_ctor_set(v___x_57_, 1, v___x_53_);
return v___x_57_;
}
else
{
lean_object* v___x_58_; size_t v___x_59_; size_t v___x_60_; 
lean_dec(v___x_55_);
v___x_58_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0___closed__0));
v___x_59_ = ((size_t)1ULL);
v___x_60_ = lean_usize_add(v_i_50_, v___x_59_);
v_i_50_ = v___x_60_;
v_b_51_ = v___x_58_;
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
lean_object* v_fst_70_; lean_object* v_snd_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_111_; 
v_fst_70_ = lean_ctor_get(v_a_69_, 0);
v_snd_71_ = lean_ctor_get(v_a_69_, 1);
v_isSharedCheck_111_ = !lean_is_exclusive(v_a_69_);
if (v_isSharedCheck_111_ == 0)
{
v___x_73_ = v_a_69_;
v_isShared_74_ = v_isSharedCheck_111_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_snd_71_);
lean_inc(v_fst_70_);
lean_dec(v_a_69_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_111_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
uint32_t v___y_76_; lean_object* v___x_104_; uint8_t v___x_105_; 
v___x_104_ = lean_unsigned_to_nat(0u);
v___x_105_ = lean_nat_dec_lt(v___x_104_, v_snd_71_);
if (v___x_105_ == 0)
{
lean_object* v___x_106_; 
lean_del_object(v___x_73_);
v___x_106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_106_, 0, v_fst_70_);
lean_ctor_set(v___x_106_, 1, v_snd_71_);
return v___x_106_;
}
else
{
lean_object* v___x_107_; 
v___x_107_ = l_String_Slice_Pos_get_x3f(v_fst_70_, v___x_104_);
if (lean_obj_tag(v___x_107_) == 0)
{
uint32_t v___x_108_; 
v___x_108_ = 65;
v___y_76_ = v___x_108_;
goto v___jp_75_;
}
else
{
lean_object* v_val_109_; uint32_t v___x_110_; 
v_val_109_ = lean_ctor_get(v___x_107_, 0);
lean_inc(v_val_109_);
lean_dec_ref_known(v___x_107_, 1);
v___x_110_ = lean_unbox_uint32(v_val_109_);
lean_dec(v_val_109_);
v___y_76_ = v___x_110_;
goto v___jp_75_;
}
}
v___jp_75_:
{
uint32_t v___x_77_; uint8_t v___x_78_; 
v___x_77_ = 32;
v___x_78_ = lean_uint32_dec_eq(v___y_76_, v___x_77_);
if (v___x_78_ == 0)
{
lean_object* v___x_80_; 
if (v_isShared_74_ == 0)
{
v___x_80_ = v___x_73_;
goto v_reusejp_79_;
}
else
{
lean_object* v_reuseFailAlloc_81_; 
v_reuseFailAlloc_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_81_, 0, v_fst_70_);
lean_ctor_set(v_reuseFailAlloc_81_, 1, v_snd_71_);
v___x_80_ = v_reuseFailAlloc_81_;
goto v_reusejp_79_;
}
v_reusejp_79_:
{
return v___x_80_;
}
}
else
{
lean_object* v_str_82_; lean_object* v_startInclusive_83_; lean_object* v_endExclusive_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_100_; 
v_str_82_ = lean_ctor_get(v_fst_70_, 0);
lean_inc_ref(v_str_82_);
v_startInclusive_83_ = lean_ctor_get(v_fst_70_, 1);
lean_inc(v_startInclusive_83_);
v_endExclusive_84_ = lean_ctor_get(v_fst_70_, 2);
lean_inc(v_endExclusive_84_);
v___x_85_ = lean_unsigned_to_nat(1u);
v___x_86_ = lean_unsigned_to_nat(0u);
v___x_87_ = l_String_Slice_Pos_nextn(v_fst_70_, v___x_86_, v___x_85_);
v_isSharedCheck_100_ = !lean_is_exclusive(v_fst_70_);
if (v_isSharedCheck_100_ == 0)
{
lean_object* v_unused_101_; lean_object* v_unused_102_; lean_object* v_unused_103_; 
v_unused_101_ = lean_ctor_get(v_fst_70_, 2);
lean_dec(v_unused_101_);
v_unused_102_ = lean_ctor_get(v_fst_70_, 1);
lean_dec(v_unused_102_);
v_unused_103_ = lean_ctor_get(v_fst_70_, 0);
lean_dec(v_unused_103_);
v___x_89_ = v_fst_70_;
v_isShared_90_ = v_isSharedCheck_100_;
goto v_resetjp_88_;
}
else
{
lean_dec(v_fst_70_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_100_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v___x_91_; lean_object* v___x_93_; 
v___x_91_ = lean_nat_add(v_startInclusive_83_, v___x_87_);
lean_dec(v___x_87_);
lean_dec(v_startInclusive_83_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 1, v___x_91_);
v___x_93_ = v___x_89_;
goto v_reusejp_92_;
}
else
{
lean_object* v_reuseFailAlloc_99_; 
v_reuseFailAlloc_99_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_99_, 0, v_str_82_);
lean_ctor_set(v_reuseFailAlloc_99_, 1, v___x_91_);
lean_ctor_set(v_reuseFailAlloc_99_, 2, v_endExclusive_84_);
v___x_93_ = v_reuseFailAlloc_99_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
lean_object* v___x_94_; lean_object* v___x_96_; 
v___x_94_ = lean_nat_sub(v_snd_71_, v___x_85_);
lean_dec(v_snd_71_);
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 1, v___x_94_);
lean_ctor_set(v___x_73_, 0, v___x_93_);
v___x_96_ = v___x_73_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_98_, 1, v___x_94_);
v___x_96_ = v_reuseFailAlloc_98_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
v_a_69_ = v___x_96_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces(lean_object* v_line_112_, lean_object* v_numSpaces_113_){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v_fst_116_; 
v___x_114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_114_, 0, v_line_112_);
lean_ctor_set(v___x_114_, 1, v_numSpaces_113_);
v___x_115_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces_spec__0___redArg(v___x_114_);
v_fst_116_ = lean_ctor_get(v___x_115_, 0);
lean_inc(v_fst_116_);
lean_dec_ref(v___x_115_);
return v_fst_116_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces_spec__0(lean_object* v_inst_117_, lean_object* v_a_118_){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces_spec__0___redArg(v_a_118_);
return v___x_119_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__1));
v___x_126_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_125_);
return v___x_126_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__2, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__2_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__2);
v___x_129_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__1));
v___x_130_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
lean_ctor_set(v___x_130_, 1, v___x_128_);
lean_ctor_set(v___x_130_, 2, v___x_127_);
lean_ctor_set(v___x_130_, 3, v___x_127_);
return v___x_130_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_131_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__3, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__3_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__3);
v___x_132_ = lean_unsigned_to_nat(0u);
v___x_133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
lean_ctor_set(v___x_133_, 1, v___x_131_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg(){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__4, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__4_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__4);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___boxed(lean_object* v___dummy_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg();
return v_res_137_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0(void){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg();
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0(lean_object* v_s_139_){
_start:
{
lean_object* v___x_140_; 
v___x_140_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___boxed(lean_object* v_s_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0(v_s_141_);
lean_dec_ref(v_s_141_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(lean_object* v_numSpaces_143_, lean_object* v_s_144_, lean_object* v___x_145_, lean_object* v___x_146_, lean_object* v_a_147_, lean_object* v_b_148_){
_start:
{
lean_object* v_it_150_; lean_object* v_startInclusive_151_; lean_object* v_endExclusive_152_; 
if (lean_obj_tag(v_a_147_) == 0)
{
lean_object* v_currPos_158_; lean_object* v_searcher_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_265_; 
v_currPos_158_ = lean_ctor_get(v_a_147_, 0);
v_searcher_159_ = lean_ctor_get(v_a_147_, 1);
v_isSharedCheck_265_ = !lean_is_exclusive(v_a_147_);
if (v_isSharedCheck_265_ == 0)
{
v___x_161_ = v_a_147_;
v_isShared_162_ = v_isSharedCheck_265_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_searcher_159_);
lean_inc(v_currPos_158_);
lean_dec(v_a_147_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_265_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v_it_164_; lean_object* v_it_170_; lean_object* v_startPos_171_; lean_object* v_endPos_172_; 
switch(lean_obj_tag(v_searcher_159_))
{
case 0:
{
lean_object* v_pos_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_197_; 
lean_del_object(v___x_161_);
v_pos_185_ = lean_ctor_get(v_searcher_159_, 0);
v_isSharedCheck_197_ = !lean_is_exclusive(v_searcher_159_);
if (v_isSharedCheck_197_ == 0)
{
v___x_187_ = v_searcher_159_;
v_isShared_188_ = v_isSharedCheck_197_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_pos_185_);
lean_dec(v_searcher_159_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_197_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v_startInclusive_189_; lean_object* v_endExclusive_190_; lean_object* v___x_191_; uint8_t v_decide_192_; 
v_startInclusive_189_ = lean_ctor_get(v___x_145_, 1);
v_endExclusive_190_ = lean_ctor_get(v___x_145_, 2);
v___x_191_ = lean_nat_sub(v_endExclusive_190_, v_startInclusive_189_);
v_decide_192_ = lean_nat_dec_eq(v_pos_185_, v___x_191_);
lean_dec(v___x_191_);
if (v_decide_192_ == 0)
{
lean_object* v___x_194_; 
lean_inc(v_pos_185_);
if (v_isShared_188_ == 0)
{
lean_ctor_set_tag(v___x_187_, 1);
v___x_194_ = v___x_187_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_pos_185_);
v___x_194_ = v_reuseFailAlloc_195_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
lean_inc(v_pos_185_);
v_it_170_ = v___x_194_;
v_startPos_171_ = v_pos_185_;
v_endPos_172_ = v_pos_185_;
goto v___jp_169_;
}
}
else
{
lean_object* v___x_196_; 
lean_del_object(v___x_187_);
v___x_196_ = lean_box(3);
lean_inc(v_pos_185_);
v_it_170_ = v___x_196_;
v_startPos_171_ = v_pos_185_;
v_endPos_172_ = v_pos_185_;
goto v___jp_169_;
}
}
}
case 1:
{
lean_object* v_pos_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_206_; 
v_pos_198_ = lean_ctor_get(v_searcher_159_, 0);
v_isSharedCheck_206_ = !lean_is_exclusive(v_searcher_159_);
if (v_isSharedCheck_206_ == 0)
{
v___x_200_ = v_searcher_159_;
v_isShared_201_ = v_isSharedCheck_206_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_pos_198_);
lean_dec(v_searcher_159_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_206_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_202_; lean_object* v___x_204_; 
v___x_202_ = lean_string_utf8_next_fast(v_s_144_, v_pos_198_);
lean_dec(v_pos_198_);
if (v_isShared_201_ == 0)
{
lean_ctor_set_tag(v___x_200_, 0);
lean_ctor_set(v___x_200_, 0, v___x_202_);
v___x_204_ = v___x_200_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_202_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
v_it_164_ = v___x_204_;
goto v___jp_163_;
}
}
}
case 2:
{
lean_object* v_needle_207_; lean_object* v_table_208_; lean_object* v_stackPos_209_; lean_object* v_needlePos_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_264_; 
v_needle_207_ = lean_ctor_get(v_searcher_159_, 0);
v_table_208_ = lean_ctor_get(v_searcher_159_, 1);
v_stackPos_209_ = lean_ctor_get(v_searcher_159_, 2);
v_needlePos_210_ = lean_ctor_get(v_searcher_159_, 3);
v_isSharedCheck_264_ = !lean_is_exclusive(v_searcher_159_);
if (v_isSharedCheck_264_ == 0)
{
v___x_212_ = v_searcher_159_;
v_isShared_213_ = v_isSharedCheck_264_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_needlePos_210_);
lean_inc(v_stackPos_209_);
lean_inc(v_table_208_);
lean_inc(v_needle_207_);
lean_dec(v_searcher_159_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_264_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v_str_214_; lean_object* v_startInclusive_215_; lean_object* v_endExclusive_216_; lean_object* v_basePos_217_; lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v___x_220_; 
v_str_214_ = lean_ctor_get(v_needle_207_, 0);
v_startInclusive_215_ = lean_ctor_get(v_needle_207_, 1);
v_endExclusive_216_ = lean_ctor_get(v_needle_207_, 2);
v_basePos_217_ = lean_nat_sub(v_stackPos_209_, v_needlePos_210_);
v___x_218_ = lean_nat_sub(v_endExclusive_216_, v_startInclusive_215_);
v___x_219_ = lean_nat_add(v_basePos_217_, v___x_218_);
v___x_220_ = lean_nat_dec_le(v___x_219_, v___x_146_);
lean_dec(v___x_219_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
lean_dec(v___x_218_);
lean_del_object(v___x_212_);
lean_dec(v_needlePos_210_);
lean_dec(v_stackPos_209_);
lean_dec_ref(v_table_208_);
lean_dec_ref(v_needle_207_);
v___x_221_ = lean_unsigned_to_nat(1u);
v___x_222_ = lean_nat_add(v_basePos_217_, v___x_221_);
lean_dec(v_basePos_217_);
v___x_223_ = lean_nat_dec_le(v___x_222_, v___x_146_);
lean_dec(v___x_222_);
if (v___x_223_ == 0)
{
lean_del_object(v___x_161_);
goto v___jp_183_;
}
else
{
lean_object* v___x_224_; 
v___x_224_ = lean_box(3);
v_it_164_ = v___x_224_;
goto v___jp_163_;
}
}
else
{
uint8_t v_stackByte_225_; lean_object* v___x_226_; uint8_t v_patByte_227_; uint8_t v___x_228_; 
lean_dec(v_basePos_217_);
lean_inc(v_stackPos_209_);
v_stackByte_225_ = lean_string_get_byte_fast(v_s_144_, v_stackPos_209_);
v___x_226_ = lean_nat_add(v_startInclusive_215_, v_needlePos_210_);
v_patByte_227_ = lean_string_get_byte_fast(v_str_214_, v___x_226_);
v___x_228_ = lean_uint8_dec_eq(v_stackByte_225_, v_patByte_227_);
if (v___x_228_ == 0)
{
lean_object* v___x_229_; uint8_t v_decide_230_; 
lean_dec(v___x_218_);
v___x_229_ = lean_unsigned_to_nat(0u);
v_decide_230_ = lean_nat_dec_eq(v_needlePos_210_, v___x_229_);
if (v_decide_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v_newNeedlePos_233_; uint8_t v___x_234_; 
v___x_231_ = lean_unsigned_to_nat(1u);
v___x_232_ = lean_nat_sub(v_needlePos_210_, v___x_231_);
lean_dec(v_needlePos_210_);
v_newNeedlePos_233_ = lean_array_fget_borrowed(v_table_208_, v___x_232_);
lean_dec(v___x_232_);
v___x_234_ = lean_nat_dec_eq(v_newNeedlePos_233_, v___x_229_);
if (v___x_234_ == 0)
{
lean_object* v___x_236_; 
lean_inc(v_newNeedlePos_233_);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 3, v_newNeedlePos_233_);
v___x_236_ = v___x_212_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v_needle_207_);
lean_ctor_set(v_reuseFailAlloc_237_, 1, v_table_208_);
lean_ctor_set(v_reuseFailAlloc_237_, 2, v_stackPos_209_);
lean_ctor_set(v_reuseFailAlloc_237_, 3, v_newNeedlePos_233_);
v___x_236_ = v_reuseFailAlloc_237_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
v_it_164_ = v___x_236_;
goto v___jp_163_;
}
}
else
{
lean_object* v_nextStackPos_238_; lean_object* v___x_240_; 
v_nextStackPos_238_ = l_String_Slice_posGE___redArg(v___x_145_, v_stackPos_209_);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 3, v___x_229_);
lean_ctor_set(v___x_212_, 2, v_nextStackPos_238_);
v___x_240_ = v___x_212_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v_needle_207_);
lean_ctor_set(v_reuseFailAlloc_241_, 1, v_table_208_);
lean_ctor_set(v_reuseFailAlloc_241_, 2, v_nextStackPos_238_);
lean_ctor_set(v_reuseFailAlloc_241_, 3, v___x_229_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
v_it_164_ = v___x_240_;
goto v___jp_163_;
}
}
}
else
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v_nextStackPos_244_; lean_object* v___x_246_; 
lean_dec(v_needlePos_210_);
v___x_242_ = lean_unsigned_to_nat(1u);
v___x_243_ = lean_nat_add(v_stackPos_209_, v___x_242_);
lean_dec(v_stackPos_209_);
v_nextStackPos_244_ = l_String_Slice_posGE___redArg(v___x_145_, v___x_243_);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 3, v___x_229_);
lean_ctor_set(v___x_212_, 2, v_nextStackPos_244_);
v___x_246_ = v___x_212_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v_needle_207_);
lean_ctor_set(v_reuseFailAlloc_247_, 1, v_table_208_);
lean_ctor_set(v_reuseFailAlloc_247_, 2, v_nextStackPos_244_);
lean_ctor_set(v_reuseFailAlloc_247_, 3, v___x_229_);
v___x_246_ = v_reuseFailAlloc_247_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
v_it_164_ = v___x_246_;
goto v___jp_163_;
}
}
}
else
{
lean_object* v___x_248_; lean_object* v_nextStackPos_249_; lean_object* v_nextNeedlePos_250_; uint8_t v_decide_251_; 
lean_del_object(v___x_161_);
v___x_248_ = lean_unsigned_to_nat(1u);
v_nextStackPos_249_ = lean_nat_add(v_stackPos_209_, v___x_248_);
lean_dec(v_stackPos_209_);
v_nextNeedlePos_250_ = lean_nat_add(v_needlePos_210_, v___x_248_);
lean_dec(v_needlePos_210_);
v_decide_251_ = lean_nat_dec_eq(v_nextNeedlePos_250_, v___x_218_);
lean_dec(v___x_218_);
if (v_decide_251_ == 0)
{
lean_object* v___x_253_; 
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 3, v_nextNeedlePos_250_);
lean_ctor_set(v___x_212_, 2, v_nextStackPos_249_);
v___x_253_ = v___x_212_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_needle_207_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v_table_208_);
lean_ctor_set(v_reuseFailAlloc_256_, 2, v_nextStackPos_249_);
lean_ctor_set(v_reuseFailAlloc_256_, 3, v_nextNeedlePos_250_);
v___x_253_ = v_reuseFailAlloc_256_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
lean_object* v___x_254_; 
v___x_254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_254_, 0, v_currPos_158_);
lean_ctor_set(v___x_254_, 1, v___x_253_);
v_a_147_ = v___x_254_;
goto _start;
}
}
else
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_262_; 
v___x_257_ = lean_nat_sub(v_nextStackPos_249_, v_nextNeedlePos_250_);
lean_dec(v_nextNeedlePos_250_);
v___x_258_ = l_String_Slice_pos_x21(v___x_145_, v___x_257_);
lean_dec(v___x_257_);
v___x_259_ = l_String_Slice_pos_x21(v___x_145_, v_nextStackPos_249_);
v___x_260_ = lean_unsigned_to_nat(0u);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 3, v___x_260_);
lean_ctor_set(v___x_212_, 2, v_nextStackPos_249_);
v___x_262_ = v___x_212_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v_needle_207_);
lean_ctor_set(v_reuseFailAlloc_263_, 1, v_table_208_);
lean_ctor_set(v_reuseFailAlloc_263_, 2, v_nextStackPos_249_);
lean_ctor_set(v_reuseFailAlloc_263_, 3, v___x_260_);
v___x_262_ = v_reuseFailAlloc_263_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
v_it_170_ = v___x_262_;
v_startPos_171_ = v___x_258_;
v_endPos_172_ = v___x_259_;
goto v___jp_169_;
}
}
}
}
}
}
default: 
{
lean_del_object(v___x_161_);
goto v___jp_183_;
}
}
v___jp_163_:
{
lean_object* v___x_166_; 
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 1, v_it_164_);
v___x_166_ = v___x_161_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v_currPos_158_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_it_164_);
v___x_166_ = v_reuseFailAlloc_168_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
v_a_147_ = v___x_166_;
goto _start;
}
}
v___jp_169_:
{
lean_object* v_slice_173_; lean_object* v_startInclusive_174_; lean_object* v_endExclusive_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_182_; 
v_slice_173_ = l_String_Slice_subslice_x21(v___x_145_, v_currPos_158_, v_startPos_171_);
v_startInclusive_174_ = lean_ctor_get(v_slice_173_, 0);
v_endExclusive_175_ = lean_ctor_get(v_slice_173_, 1);
v_isSharedCheck_182_ = !lean_is_exclusive(v_slice_173_);
if (v_isSharedCheck_182_ == 0)
{
v___x_177_ = v_slice_173_;
v_isShared_178_ = v_isSharedCheck_182_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_endExclusive_175_);
lean_inc(v_startInclusive_174_);
lean_dec(v_slice_173_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_182_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v_nextIt_180_; 
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 1, v_it_170_);
lean_ctor_set(v___x_177_, 0, v_endPos_172_);
v_nextIt_180_ = v___x_177_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v_endPos_172_);
lean_ctor_set(v_reuseFailAlloc_181_, 1, v_it_170_);
v_nextIt_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
v_it_150_ = v_nextIt_180_;
v_startInclusive_151_ = v_startInclusive_174_;
v_endExclusive_152_ = v_endExclusive_175_;
goto v___jp_149_;
}
}
}
v___jp_183_:
{
lean_object* v___x_184_; 
v___x_184_ = lean_box(1);
lean_inc(v___x_146_);
v_it_150_ = v___x_184_;
v_startInclusive_151_ = v_currPos_158_;
v_endExclusive_152_ = v___x_146_;
goto v___jp_149_;
}
}
}
else
{
lean_dec(v___x_146_);
lean_dec_ref(v_s_144_);
lean_dec(v_numSpaces_143_);
return v_b_148_;
}
v___jp_149_:
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
lean_inc_ref(v_s_144_);
v___x_153_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_153_, 0, v_s_144_);
lean_ctor_set(v___x_153_, 1, v_startInclusive_151_);
lean_ctor_set(v___x_153_, 2, v_endExclusive_152_);
lean_inc(v_numSpaces_143_);
v___x_154_ = l___private_Lean_Fmt_FmtM_Basic_0__String_deindent_dropSpaces(v___x_153_, v_numSpaces_143_);
v___x_155_ = l_String_Slice_toString(v___x_154_);
lean_dec_ref(v___x_154_);
v___x_156_ = lean_array_push(v_b_148_, v___x_155_);
v_a_147_ = v_it_150_;
v_b_148_ = v___x_156_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg___boxed(lean_object* v_numSpaces_266_, lean_object* v_s_267_, lean_object* v___x_268_, lean_object* v___x_269_, lean_object* v_a_270_, lean_object* v_b_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(v_numSpaces_266_, v_s_267_, v___x_268_, v___x_269_, v_a_270_, v_b_271_);
lean_dec_ref(v___x_268_);
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__String_deindent(lean_object* v_s_275_, lean_object* v_numSpaces_276_){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_277_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
v___x_278_ = lean_unsigned_to_nat(0u);
v___x_279_ = lean_string_utf8_byte_size(v_s_275_);
lean_inc_ref(v_s_275_);
v___x_280_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_280_, 0, v_s_275_);
lean_ctor_set(v___x_280_, 1, v___x_278_);
lean_ctor_set(v___x_280_, 2, v___x_279_);
v___x_281_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_282_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__String_deindent___closed__0));
v___x_283_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(v_numSpaces_276_, v_s_275_, v___x_280_, v___x_279_, v___x_281_, v___x_282_);
lean_dec_ref_known(v___x_280_, 3);
v___x_284_ = lean_array_to_list(v___x_283_);
v___x_285_ = l_String_intercalate(v___x_277_, v___x_284_);
return v___x_285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1(lean_object* v_numSpaces_286_, lean_object* v_s_287_, lean_object* v___x_288_, lean_object* v___x_289_, lean_object* v_inst_290_, lean_object* v_R_291_, lean_object* v_a_292_, lean_object* v_b_293_){
_start:
{
lean_object* v___x_294_; 
v___x_294_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(v_numSpaces_286_, v_s_287_, v___x_288_, v___x_289_, v_a_292_, v_b_293_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___boxed(lean_object* v_numSpaces_295_, lean_object* v_s_296_, lean_object* v___x_297_, lean_object* v___x_298_, lean_object* v_inst_299_, lean_object* v_R_300_, lean_object* v_a_301_, lean_object* v_b_302_){
_start:
{
lean_object* v_res_303_; 
v_res_303_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1(v_numSpaces_295_, v_s_296_, v___x_297_, v___x_298_, v_inst_299_, v_R_300_, v_a_301_, v_b_302_);
lean_dec_ref(v___x_297_);
return v_res_303_;
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_Result_ofFinalState___redArg(lean_object* v_value_304_, lean_object* v_s_305_){
_start:
{
lean_object* v___x_306_; 
v___x_306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_306_, 0, v_s_305_);
lean_ctor_set(v___x_306_, 1, v_value_304_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_Result_ofFinalState(lean_object* v_00_u03b1_307_, lean_object* v_value_308_, lean_object* v_s_309_){
_start:
{
lean_object* v___x_310_; 
v___x_310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_310_, 0, v_s_309_);
lean_ctor_set(v___x_310_, 1, v_value_308_);
return v___x_310_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_311_ = lean_box(0);
v___x_312_ = lean_unsigned_to_nat(16u);
v___x_313_ = lean_mk_array(v___x_312_, v___x_311_);
return v___x_313_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; 
v___x_314_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__0, &l_Lean_FmtM_run___redArg___closed__0_once, _init_l_Lean_FmtM_run___redArg___closed__0);
v___x_315_ = lean_unsigned_to_nat(0u);
v___x_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_316_, 0, v___x_315_);
lean_ctor_set(v___x_316_, 1, v___x_314_);
return v___x_316_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; 
v___x_317_ = l_Lean_ShareCommon_objectFactory;
v___x_318_ = l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(v___x_317_);
return v___x_318_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__3(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_319_ = l_Lean_Fmt_firstSyntaxTagId;
v___x_320_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__2, &l_Lean_FmtM_run___redArg___closed__2_once, _init_l_Lean_FmtM_run___redArg___closed__2);
v___x_321_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__1, &l_Lean_FmtM_run___redArg___closed__1_once, _init_l_Lean_FmtM_run___redArg___closed__1);
v___x_322_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
lean_ctor_set(v___x_322_, 1, v___x_320_);
lean_ctor_set(v___x_322_, 2, v___x_319_);
lean_ctor_set(v___x_322_, 3, v___x_321_);
lean_ctor_set(v___x_322_, 4, v___x_321_);
lean_ctor_set(v___x_322_, 5, v___x_321_);
return v___x_322_;
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_run___redArg(lean_object* v_ctx_323_, lean_object* v_act_324_){
_start:
{
lean_object* v___x_325_; lean_object* v_r_326_; 
v___x_325_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__3, &l_Lean_FmtM_run___redArg___closed__3_once, _init_l_Lean_FmtM_run___redArg___closed__3);
v_r_326_ = lean_apply_2(v_act_324_, v_ctx_323_, v___x_325_);
if (lean_obj_tag(v_r_326_) == 0)
{
lean_object* v_a_327_; lean_object* v_a_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_336_; 
v_a_327_ = lean_ctor_get(v_r_326_, 0);
v_a_328_ = lean_ctor_get(v_r_326_, 1);
v_isSharedCheck_336_ = !lean_is_exclusive(v_r_326_);
if (v_isSharedCheck_336_ == 0)
{
v___x_330_ = v_r_326_;
v_isShared_331_ = v_isSharedCheck_336_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_a_328_);
lean_inc(v_a_327_);
lean_dec(v_r_326_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_336_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_333_; 
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 1, v_a_327_);
lean_ctor_set(v___x_330_, 0, v_a_328_);
v___x_333_ = v___x_330_;
goto v_reusejp_332_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_a_328_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_a_327_);
v___x_333_ = v_reuseFailAlloc_335_;
goto v_reusejp_332_;
}
v_reusejp_332_:
{
lean_object* v___x_334_; 
v___x_334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
return v___x_334_;
}
}
}
else
{
lean_object* v_a_337_; lean_object* v___x_338_; 
v_a_337_ = lean_ctor_get(v_r_326_, 0);
lean_inc(v_a_337_);
lean_dec_ref_known(v_r_326_, 2);
v___x_338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_338_, 0, v_a_337_);
return v___x_338_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_run(lean_object* v_00_u03b1_339_, lean_object* v_ctx_340_, lean_object* v_act_341_){
_start:
{
lean_object* v___x_342_; 
v___x_342_ = l_Lean_FmtM_run___redArg(v_ctx_340_, v_act_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0(lean_object* v_00_u03b1_343_, lean_object* v_v_344_, lean_object* v_x_345_, lean_object* v___y_346_){
_start:
{
lean_object* v_toBacktrackableState_347_; lean_object* v_shareCommonState_348_; lean_object* v_freshTagId_349_; lean_object* v_missingFormatters_350_; lean_object* v_partialFormatters_351_; lean_object* v_missingChoiceResolutions_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_370_; 
v_toBacktrackableState_347_ = lean_ctor_get(v___y_346_, 0);
v_shareCommonState_348_ = lean_ctor_get(v___y_346_, 1);
v_freshTagId_349_ = lean_ctor_get(v___y_346_, 2);
v_missingFormatters_350_ = lean_ctor_get(v___y_346_, 3);
v_partialFormatters_351_ = lean_ctor_get(v___y_346_, 4);
v_missingChoiceResolutions_352_ = lean_ctor_get(v___y_346_, 5);
v_isSharedCheck_370_ = !lean_is_exclusive(v___y_346_);
if (v_isSharedCheck_370_ == 0)
{
v___x_354_ = v___y_346_;
v_isShared_355_ = v_isSharedCheck_370_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_missingChoiceResolutions_352_);
lean_inc(v_partialFormatters_351_);
lean_inc(v_missingFormatters_350_);
lean_inc(v_freshTagId_349_);
lean_inc(v_shareCommonState_348_);
lean_inc(v_toBacktrackableState_347_);
lean_dec(v___y_346_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_370_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v_fst_358_; lean_object* v_snd_359_; lean_object* v___x_361_; uint8_t v_isShared_362_; uint8_t v_isSharedCheck_369_; 
v___x_356_ = l_Lean_ShareCommon_objectFactory;
v___x_357_ = lean_state_sharecommon(v___x_356_, v_shareCommonState_348_, v_v_344_);
v_fst_358_ = lean_ctor_get(v___x_357_, 0);
v_snd_359_ = lean_ctor_get(v___x_357_, 1);
v_isSharedCheck_369_ = !lean_is_exclusive(v___x_357_);
if (v_isSharedCheck_369_ == 0)
{
v___x_361_ = v___x_357_;
v_isShared_362_ = v_isSharedCheck_369_;
goto v_resetjp_360_;
}
else
{
lean_inc(v_snd_359_);
lean_inc(v_fst_358_);
lean_dec(v___x_357_);
v___x_361_ = lean_box(0);
v_isShared_362_ = v_isSharedCheck_369_;
goto v_resetjp_360_;
}
v_resetjp_360_:
{
lean_object* v___x_364_; 
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 1, v_snd_359_);
v___x_364_ = v___x_354_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v_toBacktrackableState_347_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v_snd_359_);
lean_ctor_set(v_reuseFailAlloc_368_, 2, v_freshTagId_349_);
lean_ctor_set(v_reuseFailAlloc_368_, 3, v_missingFormatters_350_);
lean_ctor_set(v_reuseFailAlloc_368_, 4, v_partialFormatters_351_);
lean_ctor_set(v_reuseFailAlloc_368_, 5, v_missingChoiceResolutions_352_);
v___x_364_ = v_reuseFailAlloc_368_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
lean_object* v___x_366_; 
if (v_isShared_362_ == 0)
{
lean_ctor_set(v___x_361_, 1, v___x_364_);
v___x_366_ = v___x_361_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_fst_358_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v___x_364_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
return v___x_366_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0___boxed(lean_object* v_00_u03b1_371_, lean_object* v_v_372_, lean_object* v_x_373_, lean_object* v___y_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0(v_00_u03b1_371_, v_v_372_, v_x_373_, v___y_374_);
lean_dec_ref(v_x_373_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_FormattedWhitespace_merge(lean_object* v_t1_378_, lean_object* v_t2_379_){
_start:
{
lean_object* v_formattedLeadingRanges_380_; lean_object* v_formattedTrailingRanges_381_; lean_object* v_formattedLeadingRanges_382_; lean_object* v_formattedTrailingRanges_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_392_; 
v_formattedLeadingRanges_380_ = lean_ctor_get(v_t1_378_, 0);
lean_inc_ref(v_formattedLeadingRanges_380_);
v_formattedTrailingRanges_381_ = lean_ctor_get(v_t1_378_, 1);
lean_inc_ref(v_formattedTrailingRanges_381_);
lean_dec_ref(v_t1_378_);
v_formattedLeadingRanges_382_ = lean_ctor_get(v_t2_379_, 0);
v_formattedTrailingRanges_383_ = lean_ctor_get(v_t2_379_, 1);
v_isSharedCheck_392_ = !lean_is_exclusive(v_t2_379_);
if (v_isSharedCheck_392_ == 0)
{
v___x_385_ = v_t2_379_;
v_isShared_386_ = v_isSharedCheck_392_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_formattedTrailingRanges_383_);
lean_inc(v_formattedLeadingRanges_382_);
lean_dec(v_t2_379_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_392_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_390_; 
v___x_387_ = l_Array_append___redArg(v_formattedLeadingRanges_380_, v_formattedLeadingRanges_382_);
lean_dec_ref(v_formattedLeadingRanges_382_);
v___x_388_ = l_Array_append___redArg(v_formattedTrailingRanges_381_, v_formattedTrailingRanges_383_);
lean_dec_ref(v_formattedTrailingRanges_383_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 1, v___x_388_);
lean_ctor_set(v___x_385_, 0, v___x_387_);
v___x_390_ = v___x_385_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_387_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v___x_388_);
v___x_390_ = v_reuseFailAlloc_391_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
return v___x_390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object* v_stx_393_, lean_object* v_i_394_, lean_object* v_a_395_){
_start:
{
lean_object* v_arg_396_; uint8_t v___x_397_; 
v_arg_396_ = l_Lean_Syntax_getArg(v_stx_393_, v_i_394_);
v___x_397_ = l_Lean_Syntax_isMissing(v_arg_396_);
if (v___x_397_ == 0)
{
lean_object* v___x_398_; 
v___x_398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_398_, 0, v_arg_396_);
lean_ctor_set(v___x_398_, 1, v_a_395_);
return v___x_398_;
}
else
{
lean_object* v___x_399_; lean_object* v___x_400_; 
lean_dec(v_arg_396_);
v___x_399_ = l_Lean_Fmt_Error_partialFormatter;
v___x_400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_400_, 0, v___x_399_);
lean_ctor_set(v___x_400_, 1, v_a_395_);
return v___x_400_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___redArg___boxed(lean_object* v_stx_401_, lean_object* v_i_402_, lean_object* v_a_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_401_, v_i_402_, v_a_403_);
lean_dec(v_i_402_);
lean_dec(v_stx_401_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21(lean_object* v_stx_405_, lean_object* v_i_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_405_, v_i_406_, v_a_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___boxed(lean_object* v_stx_410_, lean_object* v_i_411_, lean_object* v_a_412_, lean_object* v_a_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l_Lean_Fmt_getStxArg_x21(v_stx_410_, v_i_411_, v_a_412_, v_a_413_);
lean_dec_ref(v_a_412_);
lean_dec(v_i_411_);
lean_dec(v_stx_410_);
return v_res_414_;
}
}
static lean_object* _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0(void){
_start:
{
lean_object* v___x_415_; lean_object* v___f_416_; 
v___x_415_ = l_Lean_Fmt_instInhabitedError_default;
v___f_416_ = lean_alloc_closure((void*)(l_EStateM_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_416_, 0, v___x_415_);
return v___f_416_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(lean_object* v_msg_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
lean_object* v___f_420_; lean_object* v___f_421_; lean_object* v___x_703__overap_422_; lean_object* v___x_423_; 
v___f_420_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0);
v___f_421_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_421_, 0, v___f_420_);
v___x_703__overap_422_ = lean_panic_fn_borrowed(v___f_421_, v_msg_417_);
lean_dec_ref(v___f_421_);
lean_inc_ref(v___y_418_);
v___x_423_ = lean_apply_2(v___x_703__overap_422_, v___y_418_, v___y_419_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___boxed(lean_object* v_msg_424_, lean_object* v___y_425_, lean_object* v___y_426_){
_start:
{
lean_object* v_res_427_; 
v_res_427_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(v_msg_424_, v___y_425_, v___y_426_);
lean_dec_ref(v___y_425_);
return v_res_427_;
}
}
static lean_object* _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_428_ = l_Lean_Fmt_instInhabitedSyntaxLineInfo_default;
v___x_429_ = lean_unsigned_to_nat(0u);
v___x_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v___x_428_);
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(lean_object* v_msg_431_){
_start:
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0);
v___x_433_ = lean_panic_fn_borrowed(v___x_432_, v_msg_431_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__0(lean_object* v_x_434_){
_start:
{
lean_object* v_startPos_435_; 
v_startPos_435_ = lean_ctor_get(v_x_434_, 4);
lean_inc(v_startPos_435_);
return v_startPos_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__0___boxed(lean_object* v_x_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Lean_Fmt_getLineInfo_x21___lam__0(v_x_436_);
lean_dec_ref(v_x_436_);
return v_res_437_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_getLineInfo_x21___lam__1(lean_object* v_x1_438_, lean_object* v_x2_439_){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v___x_440_ = lean_unsigned_to_nat(1u);
v___x_441_ = lean_nat_add(v_x1_438_, v___x_440_);
v___x_442_ = lean_nat_dec_le(v___x_441_, v_x2_439_);
lean_dec(v___x_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__1___boxed(lean_object* v_x1_443_, lean_object* v_x2_444_){
_start:
{
uint8_t v_res_445_; lean_object* v_r_446_; 
v_res_445_ = l_Lean_Fmt_getLineInfo_x21___lam__1(v_x1_443_, v_x2_444_);
lean_dec(v_x2_444_);
lean_dec(v_x1_443_);
v_r_446_ = lean_box(v_res_445_);
return v_r_446_;
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfo_x21___closed__3(void){
_start:
{
lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_450_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__2));
v___x_451_ = lean_unsigned_to_nat(2u);
v___x_452_ = lean_unsigned_to_nat(87u);
v___x_453_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__1));
v___x_454_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_455_ = l_mkPanicMessageWithDecl(v___x_454_, v___x_453_, v___x_452_, v___x_451_, v___x_450_);
return v___x_455_;
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfo_x21___closed__9(void){
_start:
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_461_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__8));
v___x_462_ = lean_unsigned_to_nat(14u);
v___x_463_ = lean_unsigned_to_nat(22u);
v___x_464_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__7));
v___x_465_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__6));
v___x_466_ = l_mkPanicMessageWithDecl(v___x_465_, v___x_464_, v___x_463_, v___x_462_, v___x_461_);
return v___x_466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21(lean_object* v_pos_467_, lean_object* v_a_468_, lean_object* v_a_469_){
_start:
{
lean_object* v___y_474_; lean_object* v_lineInfos_488_; lean_object* v___f_489_; lean_object* v___f_490_; lean_object* v___x_491_; 
v_lineInfos_488_ = lean_ctor_get(v_a_468_, 4);
v___f_489_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_490_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
lean_inc(v_pos_467_);
v___x_491_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_488_, v_pos_467_, v___f_489_, v___f_490_);
if (lean_obj_tag(v___x_491_) == 0)
{
lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_492_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_493_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_492_);
v___y_474_ = v___x_493_;
goto v___jp_473_;
}
else
{
lean_object* v_val_494_; 
v_val_494_ = lean_ctor_get(v___x_491_, 0);
lean_inc(v_val_494_);
lean_dec_ref_known(v___x_491_, 1);
v___y_474_ = v_val_494_;
goto v___jp_473_;
}
v___jp_470_:
{
lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_471_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__3, &l_Lean_Fmt_getLineInfo_x21___closed__3_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__3);
v___x_472_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(v___x_471_, v_a_468_, v_a_469_);
return v___x_472_;
}
v___jp_473_:
{
lean_object* v_snd_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_486_; 
v_snd_475_ = lean_ctor_get(v___y_474_, 1);
v_isSharedCheck_486_ = !lean_is_exclusive(v___y_474_);
if (v_isSharedCheck_486_ == 0)
{
lean_object* v_unused_487_; 
v_unused_487_ = lean_ctor_get(v___y_474_, 0);
lean_dec(v_unused_487_);
v___x_477_ = v___y_474_;
v_isShared_478_ = v_isSharedCheck_486_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_snd_475_);
lean_dec(v___y_474_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_486_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v_startPos_479_; lean_object* v_endPos_480_; uint8_t v___x_481_; 
v_startPos_479_ = lean_ctor_get(v_snd_475_, 4);
v_endPos_480_ = lean_ctor_get(v_snd_475_, 5);
v___x_481_ = lean_nat_dec_le(v_startPos_479_, v_pos_467_);
if (v___x_481_ == 0)
{
lean_del_object(v___x_477_);
lean_dec(v_snd_475_);
lean_dec(v_pos_467_);
goto v___jp_470_;
}
else
{
uint8_t v___x_482_; 
v___x_482_ = lean_nat_dec_le(v_pos_467_, v_endPos_480_);
lean_dec(v_pos_467_);
if (v___x_482_ == 0)
{
lean_del_object(v___x_477_);
lean_dec(v_snd_475_);
goto v___jp_470_;
}
else
{
lean_object* v___x_484_; 
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 1, v_a_469_);
lean_ctor_set(v___x_477_, 0, v_snd_475_);
v___x_484_ = v___x_477_;
goto v_reusejp_483_;
}
else
{
lean_object* v_reuseFailAlloc_485_; 
v_reuseFailAlloc_485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_485_, 0, v_snd_475_);
lean_ctor_set(v_reuseFailAlloc_485_, 1, v_a_469_);
v___x_484_ = v_reuseFailAlloc_485_;
goto v_reusejp_483_;
}
v_reusejp_483_:
{
return v___x_484_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___boxed(lean_object* v_pos_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l_Lean_Fmt_getLineInfo_x21(v_pos_495_, v_a_496_, v_a_497_);
lean_dec_ref(v_a_496_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfos_spec__1(lean_object* v_msg_499_, lean_object* v___y_500_, lean_object* v___y_501_){
_start:
{
lean_object* v___f_502_; lean_object* v___f_503_; lean_object* v___x_1262__overap_504_; lean_object* v___x_505_; 
v___f_502_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0);
v___f_503_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_503_, 0, v___f_502_);
v___x_1262__overap_504_ = lean_panic_fn_borrowed(v___f_503_, v_msg_499_);
lean_dec_ref(v___f_503_);
lean_inc_ref(v___y_500_);
v___x_505_ = lean_apply_2(v___x_1262__overap_504_, v___y_500_, v___y_501_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfos_spec__1___boxed(lean_object* v_msg_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_panic___at___00Lean_Fmt_getLineInfos_spec__1(v_msg_506_, v___y_507_, v___y_508_);
lean_dec_ref(v___y_507_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(lean_object* v_a_510_, lean_object* v_b_511_){
_start:
{
lean_object* v_array_512_; lean_object* v_start_513_; lean_object* v_stop_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_527_; 
v_array_512_ = lean_ctor_get(v_a_510_, 0);
v_start_513_ = lean_ctor_get(v_a_510_, 1);
v_stop_514_ = lean_ctor_get(v_a_510_, 2);
v_isSharedCheck_527_ = !lean_is_exclusive(v_a_510_);
if (v_isSharedCheck_527_ == 0)
{
v___x_516_ = v_a_510_;
v_isShared_517_ = v_isSharedCheck_527_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_stop_514_);
lean_inc(v_start_513_);
lean_inc(v_array_512_);
lean_dec(v_a_510_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_527_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
uint8_t v___x_518_; 
v___x_518_ = lean_nat_dec_lt(v_start_513_, v_stop_514_);
if (v___x_518_ == 0)
{
lean_del_object(v___x_516_);
lean_dec(v_stop_514_);
lean_dec(v_start_513_);
lean_dec_ref(v_array_512_);
return v_b_511_;
}
else
{
lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_522_; 
v___x_519_ = lean_unsigned_to_nat(1u);
v___x_520_ = lean_nat_add(v_start_513_, v___x_519_);
lean_inc_ref(v_array_512_);
if (v_isShared_517_ == 0)
{
lean_ctor_set(v___x_516_, 1, v___x_520_);
v___x_522_ = v___x_516_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_array_512_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v___x_520_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_stop_514_);
v___x_522_ = v_reuseFailAlloc_526_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_523_ = lean_array_fget(v_array_512_, v_start_513_);
lean_dec(v_start_513_);
lean_dec_ref(v_array_512_);
v___x_524_ = lean_array_push(v_b_511_, v___x_523_);
v_a_510_ = v___x_522_;
v_b_511_ = v___x_524_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfos___closed__3(void){
_start:
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_532_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__2));
v___x_533_ = lean_unsigned_to_nat(2u);
v___x_534_ = lean_unsigned_to_nat(95u);
v___x_535_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__1));
v___x_536_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_537_ = l_mkPanicMessageWithDecl(v___x_536_, v___x_535_, v___x_534_, v___x_533_, v___x_532_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfos(lean_object* v_pos_538_, lean_object* v_tailPos_539_, lean_object* v_a_540_, lean_object* v_a_541_){
_start:
{
lean_object* v_lineInfos_542_; lean_object* v___y_544_; lean_object* v___y_545_; lean_object* v___f_565_; lean_object* v___f_566_; lean_object* v___y_568_; lean_object* v___x_574_; 
v_lineInfos_542_ = lean_ctor_get(v_a_540_, 4);
v___f_565_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_566_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_574_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_542_, v_pos_538_, v___f_565_, v___f_566_);
if (lean_obj_tag(v___x_574_) == 0)
{
lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_575_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_576_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_575_);
v___y_568_ = v___x_576_;
goto v___jp_567_;
}
else
{
lean_object* v_val_577_; 
v_val_577_ = lean_ctor_get(v___x_574_, 0);
lean_inc(v_val_577_);
lean_dec_ref_known(v___x_574_, 1);
v___y_568_ = v_val_577_;
goto v___jp_567_;
}
v___jp_543_:
{
lean_object* v_fst_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_563_; 
v_fst_546_ = lean_ctor_get(v___y_545_, 0);
v_isSharedCheck_563_ = !lean_is_exclusive(v___y_545_);
if (v_isSharedCheck_563_ == 0)
{
lean_object* v_unused_564_; 
v_unused_564_ = lean_ctor_get(v___y_545_, 1);
lean_dec(v_unused_564_);
v___x_548_ = v___y_545_;
v_isShared_549_ = v_isSharedCheck_563_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_fst_546_);
lean_dec(v___y_545_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_563_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_550_ = lean_unsigned_to_nat(1u);
v___x_551_ = lean_nat_add(v_fst_546_, v___x_550_);
lean_dec(v_fst_546_);
lean_inc_ref(v_lineInfos_542_);
v___x_552_ = l_Array_toSubarray___redArg(v_lineInfos_542_, v___y_544_, v___x_551_);
v___x_553_ = lean_unsigned_to_nat(0u);
v___x_554_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__0));
v___x_555_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v___x_552_, v___x_554_);
v___x_556_ = lean_array_get_size(v___x_555_);
v___x_557_ = lean_nat_dec_eq(v___x_556_, v___x_553_);
if (v___x_557_ == 0)
{
lean_object* v___x_559_; 
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 1, v_a_541_);
lean_ctor_set(v___x_548_, 0, v___x_555_);
v___x_559_ = v___x_548_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_555_);
lean_ctor_set(v_reuseFailAlloc_560_, 1, v_a_541_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
else
{
lean_object* v___x_561_; lean_object* v___x_562_; 
lean_dec_ref(v___x_555_);
lean_del_object(v___x_548_);
v___x_561_ = lean_obj_once(&l_Lean_Fmt_getLineInfos___closed__3, &l_Lean_Fmt_getLineInfos___closed__3_once, _init_l_Lean_Fmt_getLineInfos___closed__3);
v___x_562_ = l_panic___at___00Lean_Fmt_getLineInfos_spec__1(v___x_561_, v_a_540_, v_a_541_);
return v___x_562_;
}
}
}
v___jp_567_:
{
lean_object* v_fst_569_; lean_object* v___x_570_; 
v_fst_569_ = lean_ctor_get(v___y_568_, 0);
lean_inc(v_fst_569_);
lean_dec_ref(v___y_568_);
v___x_570_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_542_, v_tailPos_539_, v___f_565_, v___f_566_);
if (lean_obj_tag(v___x_570_) == 0)
{
lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_571_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_572_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_571_);
v___y_544_ = v_fst_569_;
v___y_545_ = v___x_572_;
goto v___jp_543_;
}
else
{
lean_object* v_val_573_; 
v_val_573_ = lean_ctor_get(v___x_570_, 0);
lean_inc(v_val_573_);
lean_dec_ref_known(v___x_570_, 1);
v___y_544_ = v_fst_569_;
v___y_545_ = v_val_573_;
goto v___jp_543_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfos___boxed(lean_object* v_pos_578_, lean_object* v_tailPos_579_, lean_object* v_a_580_, lean_object* v_a_581_){
_start:
{
lean_object* v_res_582_; 
v_res_582_ = l_Lean_Fmt_getLineInfos(v_pos_578_, v_tailPos_579_, v_a_580_, v_a_581_);
lean_dec_ref(v_a_580_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0(lean_object* v_inst_583_, lean_object* v_R_584_, lean_object* v_a_585_, lean_object* v_b_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v_a_585_, v_b_586_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getNextLineInfo_x3f(lean_object* v_pos_588_, lean_object* v_a_589_, lean_object* v_a_590_){
_start:
{
lean_object* v_lineInfos_591_; lean_object* v___y_593_; lean_object* v___f_613_; lean_object* v___f_614_; lean_object* v___x_615_; 
v_lineInfos_591_ = lean_ctor_get(v_a_589_, 4);
v___f_613_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_614_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_615_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_591_, v_pos_588_, v___f_613_, v___f_614_);
if (lean_obj_tag(v___x_615_) == 0)
{
lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_616_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_617_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_616_);
v___y_593_ = v___x_617_;
goto v___jp_592_;
}
else
{
lean_object* v_val_618_; 
v_val_618_ = lean_ctor_get(v___x_615_, 0);
lean_inc(v_val_618_);
lean_dec_ref_known(v___x_615_, 1);
v___y_593_ = v_val_618_;
goto v___jp_592_;
}
v___jp_592_:
{
lean_object* v_fst_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_611_; 
v_fst_594_ = lean_ctor_get(v___y_593_, 0);
v_isSharedCheck_611_ = !lean_is_exclusive(v___y_593_);
if (v_isSharedCheck_611_ == 0)
{
lean_object* v_unused_612_; 
v_unused_612_ = lean_ctor_get(v___y_593_, 1);
lean_dec(v_unused_612_);
v___x_596_ = v___y_593_;
v_isShared_597_ = v_isSharedCheck_611_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_fst_594_);
lean_dec(v___y_593_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_611_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; uint8_t v___x_601_; 
v___x_598_ = lean_unsigned_to_nat(1u);
v___x_599_ = lean_nat_add(v_fst_594_, v___x_598_);
lean_dec(v_fst_594_);
v___x_600_ = lean_array_get_size(v_lineInfos_591_);
v___x_601_ = lean_nat_dec_lt(v___x_599_, v___x_600_);
if (v___x_601_ == 0)
{
lean_object* v___x_602_; lean_object* v___x_604_; 
lean_dec(v___x_599_);
v___x_602_ = lean_box(0);
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 1, v_a_590_);
lean_ctor_set(v___x_596_, 0, v___x_602_);
v___x_604_ = v___x_596_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_605_; 
v_reuseFailAlloc_605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_605_, 0, v___x_602_);
lean_ctor_set(v_reuseFailAlloc_605_, 1, v_a_590_);
v___x_604_ = v_reuseFailAlloc_605_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
return v___x_604_;
}
}
else
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_609_; 
v___x_606_ = lean_array_fget_borrowed(v_lineInfos_591_, v___x_599_);
lean_dec(v___x_599_);
lean_inc(v___x_606_);
v___x_607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_607_, 0, v___x_606_);
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 1, v_a_590_);
lean_ctor_set(v___x_596_, 0, v___x_607_);
v___x_609_ = v___x_596_;
goto v_reusejp_608_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_607_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_a_590_);
v___x_609_ = v_reuseFailAlloc_610_;
goto v_reusejp_608_;
}
v_reusejp_608_:
{
return v___x_609_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getNextLineInfo_x3f___boxed(lean_object* v_pos_619_, lean_object* v_a_620_, lean_object* v_a_621_){
_start:
{
lean_object* v_res_622_; 
v_res_622_ = l_Lean_Fmt_getNextLineInfo_x3f(v_pos_619_, v_a_620_, v_a_621_);
lean_dec_ref(v_a_620_);
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(size_t v_sz_623_, size_t v_i_624_, lean_object* v_bs_625_, lean_object* v___y_626_){
_start:
{
uint8_t v___x_627_; 
v___x_627_ = lean_usize_dec_lt(v_i_624_, v_sz_623_);
if (v___x_627_ == 0)
{
lean_object* v___x_628_; 
v___x_628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_628_, 0, v_bs_625_);
lean_ctor_set(v___x_628_, 1, v___y_626_);
return v___x_628_;
}
else
{
lean_object* v_v_629_; lean_object* v_fst_630_; lean_object* v_snd_631_; lean_object* v___x_632_; lean_object* v_bs_x27_633_; lean_object* v_a_635_; lean_object* v_a_636_; 
v_v_629_ = lean_array_uget_borrowed(v_bs_625_, v_i_624_);
v_fst_630_ = lean_ctor_get(v_v_629_, 0);
lean_inc(v_fst_630_);
v_snd_631_ = lean_ctor_get(v_v_629_, 1);
lean_inc(v_snd_631_);
v___x_632_ = lean_unsigned_to_nat(0u);
v_bs_x27_633_ = lean_array_uset(v_bs_625_, v_i_624_, v___x_632_);
if (lean_obj_tag(v_snd_631_) == 0)
{
v_a_635_ = v_fst_630_;
v_a_636_ = v___y_626_;
goto v___jp_634_;
}
else
{
lean_object* v_val_641_; lean_object* v_doc_642_; lean_object* v_metaData_643_; lean_object* v___x_644_; 
v_val_641_ = lean_ctor_get(v_snd_631_, 0);
lean_inc(v_val_641_);
lean_dec_ref_known(v_snd_631_, 1);
v_doc_642_ = lean_ctor_get(v_fst_630_, 0);
lean_inc(v_doc_642_);
v_metaData_643_ = lean_ctor_get(v_fst_630_, 1);
lean_inc(v_metaData_643_);
lean_dec(v_fst_630_);
v___x_644_ = l_Lean_Fmt_TaggedDoc_taggedWhitespace___redArg(v_doc_642_, v_val_641_, v___y_626_);
if (lean_obj_tag(v___x_644_) == 0)
{
lean_object* v_a_645_; lean_object* v_a_646_; lean_object* v_doc_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_654_; 
v_a_645_ = lean_ctor_get(v___x_644_, 0);
lean_inc(v_a_645_);
v_a_646_ = lean_ctor_get(v___x_644_, 1);
lean_inc(v_a_646_);
lean_dec_ref_known(v___x_644_, 2);
v_doc_647_ = lean_ctor_get(v_a_645_, 0);
v_isSharedCheck_654_ = !lean_is_exclusive(v_a_645_);
if (v_isSharedCheck_654_ == 0)
{
lean_object* v_unused_655_; 
v_unused_655_ = lean_ctor_get(v_a_645_, 1);
lean_dec(v_unused_655_);
v___x_649_ = v_a_645_;
v_isShared_650_ = v_isSharedCheck_654_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_doc_647_);
lean_dec(v_a_645_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_654_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_652_; 
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 1, v_metaData_643_);
v___x_652_ = v___x_649_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v_doc_647_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v_metaData_643_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
v_a_635_ = v___x_652_;
v_a_636_ = v_a_646_;
goto v___jp_634_;
}
}
}
else
{
lean_object* v_a_656_; lean_object* v_a_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_664_; 
lean_dec(v_metaData_643_);
lean_dec_ref(v_bs_x27_633_);
v_a_656_ = lean_ctor_get(v___x_644_, 0);
v_a_657_ = lean_ctor_get(v___x_644_, 1);
v_isSharedCheck_664_ = !lean_is_exclusive(v___x_644_);
if (v_isSharedCheck_664_ == 0)
{
v___x_659_ = v___x_644_;
v_isShared_660_ = v_isSharedCheck_664_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_a_657_);
lean_inc(v_a_656_);
lean_dec(v___x_644_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_664_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_662_; 
if (v_isShared_660_ == 0)
{
v___x_662_ = v___x_659_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v_a_656_);
lean_ctor_set(v_reuseFailAlloc_663_, 1, v_a_657_);
v___x_662_ = v_reuseFailAlloc_663_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
return v___x_662_;
}
}
}
}
v___jp_634_:
{
size_t v___x_637_; size_t v___x_638_; lean_object* v___x_639_; 
v___x_637_ = ((size_t)1ULL);
v___x_638_ = lean_usize_add(v_i_624_, v___x_637_);
v___x_639_ = lean_array_uset(v_bs_x27_633_, v_i_624_, v_a_635_);
v_i_624_ = v___x_638_;
v_bs_625_ = v___x_639_;
v___y_626_ = v_a_636_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg___boxed(lean_object* v_sz_665_, lean_object* v_i_666_, lean_object* v_bs_667_, lean_object* v___y_668_){
_start:
{
size_t v_sz_boxed_669_; size_t v_i_boxed_670_; lean_object* v_res_671_; 
v_sz_boxed_669_ = lean_unbox_usize(v_sz_665_);
lean_dec(v_sz_665_);
v_i_boxed_670_ = lean_unbox_usize(v_i_666_);
lean_dec(v_i_666_);
v_res_671_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_boxed_669_, v_i_boxed_670_, v_bs_667_, v___y_668_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWhitespace(lean_object* v_stx_672_, lean_object* v_fmtLeading_673_, lean_object* v_a_674_, lean_object* v_a_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f(v_stx_672_);
if (lean_obj_tag(v___x_676_) == 1)
{
lean_object* v_val_677_; lean_object* v___x_678_; 
v_val_677_ = lean_ctor_get(v___x_676_, 0);
lean_inc(v_val_677_);
lean_dec_ref_known(v___x_676_, 1);
v___x_678_ = l_Lean_Syntax_getLeading_x3f(v_val_677_);
if (lean_obj_tag(v___x_678_) == 1)
{
lean_object* v_val_679_; lean_object* v___x_680_; 
v_val_679_ = lean_ctor_get(v___x_678_, 0);
lean_inc(v_val_679_);
lean_dec_ref_known(v___x_678_, 1);
lean_inc_ref(v_a_674_);
v___x_680_ = lean_apply_4(v_fmtLeading_673_, v_val_677_, v_val_679_, v_a_674_, v_a_675_);
if (lean_obj_tag(v___x_680_) == 0)
{
lean_object* v_a_681_; lean_object* v_a_682_; size_t v_sz_683_; size_t v___x_684_; lean_object* v___x_685_; 
v_a_681_ = lean_ctor_get(v___x_680_, 0);
lean_inc(v_a_681_);
v_a_682_ = lean_ctor_get(v___x_680_, 1);
lean_inc(v_a_682_);
lean_dec_ref_known(v___x_680_, 2);
v_sz_683_ = lean_array_size(v_a_681_);
v___x_684_ = ((size_t)0ULL);
v___x_685_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_683_, v___x_684_, v_a_681_, v_a_682_);
if (lean_obj_tag(v___x_685_) == 0)
{
lean_object* v_a_686_; lean_object* v_a_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_695_; 
v_a_686_ = lean_ctor_get(v___x_685_, 0);
v_a_687_ = lean_ctor_get(v___x_685_, 1);
v_isSharedCheck_695_ = !lean_is_exclusive(v___x_685_);
if (v_isSharedCheck_695_ == 0)
{
v___x_689_ = v___x_685_;
v_isShared_690_ = v_isSharedCheck_695_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_a_687_);
lean_inc(v_a_686_);
lean_dec(v___x_685_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_695_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_691_; lean_object* v___x_693_; 
v___x_691_ = l_Lean_Fmt_TaggedDoc_join(v_a_686_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 0, v___x_691_);
v___x_693_ = v___x_689_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v___x_691_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v_a_687_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
}
else
{
lean_object* v_a_696_; lean_object* v_a_697_; lean_object* v___x_699_; uint8_t v_isShared_700_; uint8_t v_isSharedCheck_704_; 
v_a_696_ = lean_ctor_get(v___x_685_, 0);
v_a_697_ = lean_ctor_get(v___x_685_, 1);
v_isSharedCheck_704_ = !lean_is_exclusive(v___x_685_);
if (v_isSharedCheck_704_ == 0)
{
v___x_699_ = v___x_685_;
v_isShared_700_ = v_isSharedCheck_704_;
goto v_resetjp_698_;
}
else
{
lean_inc(v_a_697_);
lean_inc(v_a_696_);
lean_dec(v___x_685_);
v___x_699_ = lean_box(0);
v_isShared_700_ = v_isSharedCheck_704_;
goto v_resetjp_698_;
}
v_resetjp_698_:
{
lean_object* v___x_702_; 
if (v_isShared_700_ == 0)
{
v___x_702_ = v___x_699_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_a_696_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v_a_697_);
v___x_702_ = v_reuseFailAlloc_703_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
return v___x_702_;
}
}
}
}
else
{
lean_object* v_a_705_; lean_object* v_a_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_713_; 
v_a_705_ = lean_ctor_get(v___x_680_, 0);
v_a_706_ = lean_ctor_get(v___x_680_, 1);
v_isSharedCheck_713_ = !lean_is_exclusive(v___x_680_);
if (v_isSharedCheck_713_ == 0)
{
v___x_708_ = v___x_680_;
v_isShared_709_ = v_isSharedCheck_713_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_a_706_);
lean_inc(v_a_705_);
lean_dec(v___x_680_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_713_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_711_; 
if (v_isShared_709_ == 0)
{
v___x_711_ = v___x_708_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v_a_705_);
lean_ctor_set(v_reuseFailAlloc_712_, 1, v_a_706_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
}
}
else
{
lean_object* v___x_714_; lean_object* v___x_715_; 
lean_dec(v___x_678_);
lean_dec(v_val_677_);
lean_dec_ref(v_fmtLeading_673_);
v___x_714_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_714_);
lean_ctor_set(v___x_715_, 1, v_a_675_);
return v___x_715_;
}
}
else
{
lean_object* v___x_716_; lean_object* v___x_717_; 
lean_dec(v___x_676_);
lean_dec_ref(v_fmtLeading_673_);
v___x_716_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_717_, 0, v___x_716_);
lean_ctor_set(v___x_717_, 1, v_a_675_);
return v___x_717_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWhitespace___boxed(lean_object* v_stx_718_, lean_object* v_fmtLeading_719_, lean_object* v_a_720_, lean_object* v_a_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_718_, v_fmtLeading_719_, v_a_720_, v_a_721_);
lean_dec_ref(v_a_720_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0(size_t v_sz_723_, size_t v_i_724_, lean_object* v_bs_725_, lean_object* v___y_726_, lean_object* v___y_727_){
_start:
{
lean_object* v___x_728_; 
v___x_728_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_723_, v_i_724_, v_bs_725_, v___y_727_);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___boxed(lean_object* v_sz_729_, lean_object* v_i_730_, lean_object* v_bs_731_, lean_object* v___y_732_, lean_object* v___y_733_){
_start:
{
size_t v_sz_boxed_734_; size_t v_i_boxed_735_; lean_object* v_res_736_; 
v_sz_boxed_734_ = lean_unbox_usize(v_sz_729_);
lean_dec(v_sz_729_);
v_i_boxed_735_ = lean_unbox_usize(v_i_730_);
lean_dec(v_i_730_);
v_res_736_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0(v_sz_boxed_734_, v_i_boxed_735_, v_bs_731_, v___y_732_, v___y_733_);
lean_dec_ref(v___y_732_);
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWhitespace(lean_object* v_stx_737_, lean_object* v_fmtTrailing_738_, lean_object* v_a_739_, lean_object* v_a_740_){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f(v_stx_737_);
if (lean_obj_tag(v___x_741_) == 1)
{
lean_object* v_val_742_; lean_object* v___x_743_; 
v_val_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc(v_val_742_);
lean_dec_ref_known(v___x_741_, 1);
v___x_743_ = l_Lean_Syntax_getTrailing_x3f(v_val_742_);
if (lean_obj_tag(v___x_743_) == 1)
{
lean_object* v_val_744_; lean_object* v___x_745_; 
v_val_744_ = lean_ctor_get(v___x_743_, 0);
lean_inc(v_val_744_);
lean_dec_ref_known(v___x_743_, 1);
lean_inc_ref(v_a_739_);
v___x_745_ = lean_apply_4(v_fmtTrailing_738_, v_val_742_, v_val_744_, v_a_739_, v_a_740_);
if (lean_obj_tag(v___x_745_) == 0)
{
lean_object* v_a_746_; lean_object* v_a_747_; size_t v_sz_748_; size_t v___x_749_; lean_object* v___x_750_; 
v_a_746_ = lean_ctor_get(v___x_745_, 0);
lean_inc(v_a_746_);
v_a_747_ = lean_ctor_get(v___x_745_, 1);
lean_inc(v_a_747_);
lean_dec_ref_known(v___x_745_, 2);
v_sz_748_ = lean_array_size(v_a_746_);
v___x_749_ = ((size_t)0ULL);
v___x_750_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_748_, v___x_749_, v_a_746_, v_a_747_);
if (lean_obj_tag(v___x_750_) == 0)
{
lean_object* v_a_751_; lean_object* v_a_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_760_; 
v_a_751_ = lean_ctor_get(v___x_750_, 0);
v_a_752_ = lean_ctor_get(v___x_750_, 1);
v_isSharedCheck_760_ = !lean_is_exclusive(v___x_750_);
if (v_isSharedCheck_760_ == 0)
{
v___x_754_ = v___x_750_;
v_isShared_755_ = v_isSharedCheck_760_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_a_752_);
lean_inc(v_a_751_);
lean_dec(v___x_750_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_760_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
lean_object* v___x_756_; lean_object* v___x_758_; 
v___x_756_ = l_Lean_Fmt_TaggedDoc_join(v_a_751_);
if (v_isShared_755_ == 0)
{
lean_ctor_set(v___x_754_, 0, v___x_756_);
v___x_758_ = v___x_754_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v___x_756_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_a_752_);
v___x_758_ = v_reuseFailAlloc_759_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
return v___x_758_;
}
}
}
else
{
lean_object* v_a_761_; lean_object* v_a_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_769_; 
v_a_761_ = lean_ctor_get(v___x_750_, 0);
v_a_762_ = lean_ctor_get(v___x_750_, 1);
v_isSharedCheck_769_ = !lean_is_exclusive(v___x_750_);
if (v_isSharedCheck_769_ == 0)
{
v___x_764_ = v___x_750_;
v_isShared_765_ = v_isSharedCheck_769_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_a_762_);
lean_inc(v_a_761_);
lean_dec(v___x_750_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_769_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
lean_object* v___x_767_; 
if (v_isShared_765_ == 0)
{
v___x_767_ = v___x_764_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_768_; 
v_reuseFailAlloc_768_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_768_, 0, v_a_761_);
lean_ctor_set(v_reuseFailAlloc_768_, 1, v_a_762_);
v___x_767_ = v_reuseFailAlloc_768_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
return v___x_767_;
}
}
}
}
else
{
lean_object* v_a_770_; lean_object* v_a_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_778_; 
v_a_770_ = lean_ctor_get(v___x_745_, 0);
v_a_771_ = lean_ctor_get(v___x_745_, 1);
v_isSharedCheck_778_ = !lean_is_exclusive(v___x_745_);
if (v_isSharedCheck_778_ == 0)
{
v___x_773_ = v___x_745_;
v_isShared_774_ = v_isSharedCheck_778_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_a_771_);
lean_inc(v_a_770_);
lean_dec(v___x_745_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_778_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v___x_776_; 
if (v_isShared_774_ == 0)
{
v___x_776_ = v___x_773_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_777_; 
v_reuseFailAlloc_777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_777_, 0, v_a_770_);
lean_ctor_set(v_reuseFailAlloc_777_, 1, v_a_771_);
v___x_776_ = v_reuseFailAlloc_777_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
return v___x_776_;
}
}
}
}
else
{
lean_object* v___x_779_; lean_object* v___x_780_; 
lean_dec(v___x_743_);
lean_dec(v_val_742_);
lean_dec_ref(v_fmtTrailing_738_);
v___x_779_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_780_, 0, v___x_779_);
lean_ctor_set(v___x_780_, 1, v_a_740_);
return v___x_780_;
}
}
else
{
lean_object* v___x_781_; lean_object* v___x_782_; 
lean_dec(v___x_741_);
lean_dec_ref(v_fmtTrailing_738_);
v___x_781_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_782_, 0, v___x_781_);
lean_ctor_set(v___x_782_, 1, v_a_740_);
return v___x_782_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWhitespace___boxed(lean_object* v_stx_783_, lean_object* v_fmtTrailing_784_, lean_object* v_a_785_, lean_object* v_a_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_783_, v_fmtTrailing_784_, v_a_785_, v_a_786_);
lean_dec_ref(v_a_785_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1(lean_object* v_env_788_, lean_object* v_opts_789_, lean_object* v_kind_790_){
_start:
{
uint8_t v___x_791_; lean_object* v___x_792_; 
v___x_791_ = 1;
v___x_792_ = l_Lean_Environment_evalConst___redArg(v_env_788_, v_opts_789_, v_kind_790_, v___x_791_);
if (lean_obj_tag(v___x_792_) == 0)
{
lean_object* v___x_793_; 
lean_dec_ref_known(v___x_792_, 1);
v___x_793_ = lean_box(0);
return v___x_793_;
}
else
{
lean_object* v_a_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_801_; 
v_a_794_ = lean_ctor_get(v___x_792_, 0);
v_isSharedCheck_801_ = !lean_is_exclusive(v___x_792_);
if (v_isSharedCheck_801_ == 0)
{
v___x_796_ = v___x_792_;
v_isShared_797_ = v_isSharedCheck_801_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_a_794_);
lean_dec(v___x_792_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_801_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v___x_799_; 
if (v_isShared_797_ == 0)
{
v___x_799_ = v___x_796_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_800_; 
v_reuseFailAlloc_800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_800_, 0, v_a_794_);
v___x_799_ = v_reuseFailAlloc_800_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
return v___x_799_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1___boxed(lean_object* v_env_802_, lean_object* v_opts_803_, lean_object* v_kind_804_){
_start:
{
lean_object* v_res_805_; 
v_res_805_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1(v_env_802_, v_opts_803_, v_kind_804_);
lean_dec(v_kind_804_);
lean_dec_ref(v_opts_803_);
lean_dec_ref(v_env_802_);
return v_res_805_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0(void){
_start:
{
lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_806_ = lean_box(0);
v___x_807_ = lean_unsigned_to_nat(16u);
v___x_808_ = lean_mk_array(v___x_807_, v___x_806_);
return v___x_808_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1(void){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_809_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0);
v___x_810_ = lean_unsigned_to_nat(0u);
v___x_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_811_, 0, v___x_810_);
lean_ctor_set(v___x_811_, 1, v___x_809_);
return v___x_811_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(lean_object* v_env_823_, lean_object* v_opts_824_, lean_object* v_kind_825_){
_start:
{
uint8_t v___x_826_; lean_object* v___y_828_; lean_object* v___y_829_; lean_object* v___y_830_; uint8_t v___y_831_; lean_object* v___y_832_; lean_object* v___y_843_; lean_object* v___y_844_; uint8_t v___y_845_; lean_object* v___y_846_; uint8_t v___y_847_; lean_object* v___x_895_; 
v___x_826_ = 0;
lean_inc(v_kind_825_);
lean_inc_ref(v_env_823_);
v___x_895_ = l_Lean_Environment_find_x3f(v_env_823_, v_kind_825_, v___x_826_);
if (lean_obj_tag(v___x_895_) == 0)
{
lean_object* v___x_896_; 
lean_dec(v_kind_825_);
lean_dec_ref(v_env_823_);
v___x_896_ = lean_box(0);
return v___x_896_;
}
else
{
lean_object* v_val_897_; lean_object* v___x_898_; lean_object* v___x_899_; uint8_t v___x_900_; 
v_val_897_ = lean_ctor_get(v___x_895_, 0);
lean_inc(v_val_897_);
lean_dec_ref_known(v___x_895_, 1);
v___x_898_ = l_Lean_ConstantInfo_type(v_val_897_);
lean_dec(v_val_897_);
v___x_899_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_900_ = l_Lean_Expr_isConstOf(v___x_898_, v___x_899_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; uint8_t v___x_902_; 
v___x_901_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8));
v___x_902_ = l_Lean_Expr_isConstOf(v___x_898_, v___x_901_);
lean_dec_ref(v___x_898_);
if (v___x_902_ == 0)
{
lean_object* v___x_903_; 
lean_dec(v_kind_825_);
lean_dec_ref(v_env_823_);
v___x_903_ = lean_box(0);
return v___x_903_;
}
else
{
goto v___jp_860_;
}
}
else
{
lean_dec_ref(v___x_898_);
goto v___jp_860_;
}
}
v___jp_827_:
{
lean_object* v___x_833_; lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_833_ = lean_unsigned_to_nat(1u);
v___x_834_ = lean_nat_add(v___y_832_, v___x_833_);
lean_dec(v___y_832_);
v___x_835_ = lean_nat_dec_eq(v___x_834_, v___y_829_);
lean_dec(v___x_834_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; 
lean_dec(v___y_830_);
lean_dec(v___y_829_);
lean_dec(v___y_828_);
v___x_836_ = lean_box(0);
return v___x_836_;
}
else
{
uint8_t v___x_837_; 
v___x_837_ = lean_nat_dec_eq(v___y_829_, v___y_828_);
lean_dec(v___y_828_);
lean_dec(v___y_829_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; 
lean_dec(v___y_830_);
v___x_838_ = lean_box(0);
return v___x_838_;
}
else
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_839_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_840_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_840_, 0, v___y_830_);
lean_ctor_set(v___x_840_, 1, v___x_839_);
lean_ctor_set_uint8(v___x_840_, sizeof(void*)*2, v___y_831_);
lean_ctor_set_uint8(v___x_840_, sizeof(void*)*2 + 1, v___x_826_);
v___x_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
return v___x_841_;
}
}
}
v___jp_842_:
{
lean_object* v___x_848_; lean_object* v___x_849_; 
lean_inc(v___y_843_);
lean_inc(v___y_844_);
lean_inc(v___y_846_);
v___x_848_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_848_, 0, v___y_846_);
lean_ctor_set(v___x_848_, 1, v___y_844_);
lean_ctor_set(v___x_848_, 2, v___y_843_);
v___x_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
if (v___y_847_ == 0)
{
uint8_t v___x_850_; 
v___x_850_ = lean_nat_dec_eq(v___y_846_, v___y_843_);
if (v___x_850_ == 0)
{
v___y_828_ = v___y_843_;
v___y_829_ = v___y_844_;
v___y_830_ = v___x_849_;
v___y_831_ = v___y_845_;
v___y_832_ = v___y_846_;
goto v___jp_827_;
}
else
{
lean_object* v___x_851_; lean_object* v___x_852_; uint8_t v___x_853_; 
v___x_851_ = lean_unsigned_to_nat(1u);
v___x_852_ = lean_nat_add(v___y_843_, v___x_851_);
v___x_853_ = lean_nat_dec_eq(v___y_844_, v___x_852_);
lean_dec(v___x_852_);
if (v___x_853_ == 0)
{
v___y_828_ = v___y_843_;
v___y_829_ = v___y_844_;
v___y_830_ = v___x_849_;
v___y_831_ = v___y_845_;
v___y_832_ = v___y_846_;
goto v___jp_827_;
}
else
{
lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
lean_dec(v___y_846_);
lean_dec(v___y_844_);
lean_dec(v___y_843_);
v___x_854_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_855_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_855_, 0, v___x_849_);
lean_ctor_set(v___x_855_, 1, v___x_854_);
lean_ctor_set_uint8(v___x_855_, sizeof(void*)*2, v___x_826_);
lean_ctor_set_uint8(v___x_855_, sizeof(void*)*2 + 1, v___x_826_);
v___x_856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_856_, 0, v___x_855_);
return v___x_856_;
}
}
}
else
{
lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
lean_dec(v___y_846_);
lean_dec(v___y_844_);
lean_dec(v___y_843_);
v___x_857_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_858_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_858_, 0, v___x_849_);
lean_ctor_set(v___x_858_, 1, v___x_857_);
lean_ctor_set_uint8(v___x_858_, sizeof(void*)*2, v___x_826_);
lean_ctor_set_uint8(v___x_858_, sizeof(void*)*2 + 1, v___x_826_);
v___x_859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_859_, 0, v___x_858_);
return v___x_859_;
}
}
v___jp_860_:
{
uint8_t v___x_861_; lean_object* v___x_862_; 
v___x_861_ = 1;
v___x_862_ = l_Lean_Environment_evalConst___redArg(v_env_823_, v_opts_824_, v_kind_825_, v___x_861_);
lean_dec(v_kind_825_);
lean_dec_ref(v_env_823_);
if (lean_obj_tag(v___x_862_) == 0)
{
lean_object* v___x_863_; 
lean_dec_ref_known(v___x_862_, 1);
v___x_863_ = lean_box(0);
return v___x_863_;
}
else
{
lean_object* v_a_864_; 
v_a_864_ = lean_ctor_get(v___x_862_, 0);
lean_inc(v_a_864_);
lean_dec_ref_known(v___x_862_, 1);
if (lean_obj_tag(v_a_864_) == 4)
{
lean_object* v_p_865_; 
v_p_865_ = lean_ctor_get(v_a_864_, 3);
lean_inc_ref(v_p_865_);
if (lean_obj_tag(v_p_865_) == 2)
{
lean_object* v_name_866_; 
v_name_866_ = lean_ctor_get(v_p_865_, 0);
lean_inc(v_name_866_);
if (lean_obj_tag(v_name_866_) == 1)
{
lean_object* v_pre_867_; 
v_pre_867_ = lean_ctor_get(v_name_866_, 0);
if (lean_obj_tag(v_pre_867_) == 0)
{
lean_object* v_prec_868_; lean_object* v_lhsPrec_869_; lean_object* v_p_u2081_870_; lean_object* v_p_u2082_871_; lean_object* v_str_872_; lean_object* v___x_873_; uint8_t v___x_874_; 
v_prec_868_ = lean_ctor_get(v_a_864_, 1);
lean_inc(v_prec_868_);
v_lhsPrec_869_ = lean_ctor_get(v_a_864_, 2);
lean_inc(v_lhsPrec_869_);
lean_dec_ref_known(v_a_864_, 4);
v_p_u2081_870_ = lean_ctor_get(v_p_865_, 1);
lean_inc_ref(v_p_u2081_870_);
v_p_u2082_871_ = lean_ctor_get(v_p_865_, 2);
lean_inc_ref(v_p_u2082_871_);
lean_dec_ref_known(v_p_865_, 3);
v_str_872_ = lean_ctor_get(v_name_866_, 1);
lean_inc_ref(v_str_872_);
lean_dec_ref_known(v_name_866_, 2);
v___x_873_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2));
v___x_874_ = lean_string_dec_eq(v_str_872_, v___x_873_);
lean_dec_ref(v_str_872_);
if (v___x_874_ == 0)
{
lean_object* v___x_875_; 
lean_dec_ref(v_p_u2082_871_);
lean_dec_ref(v_p_u2081_870_);
lean_dec(v_lhsPrec_869_);
lean_dec(v_prec_868_);
v___x_875_ = lean_box(0);
return v___x_875_;
}
else
{
if (lean_obj_tag(v_p_u2081_870_) == 5)
{
lean_dec_ref_known(v_p_u2081_870_, 1);
if (lean_obj_tag(v_p_u2082_871_) == 7)
{
lean_object* v_catName_876_; 
v_catName_876_ = lean_ctor_get(v_p_u2082_871_, 0);
lean_inc(v_catName_876_);
if (lean_obj_tag(v_catName_876_) == 1)
{
lean_object* v_pre_877_; 
v_pre_877_ = lean_ctor_get(v_catName_876_, 0);
if (lean_obj_tag(v_pre_877_) == 0)
{
lean_object* v_rbp_878_; lean_object* v_str_879_; lean_object* v___x_880_; uint8_t v___x_881_; 
v_rbp_878_ = lean_ctor_get(v_p_u2082_871_, 1);
lean_inc(v_rbp_878_);
lean_dec_ref_known(v_p_u2082_871_, 2);
v_str_879_ = lean_ctor_get(v_catName_876_, 1);
lean_inc_ref(v_str_879_);
lean_dec_ref_known(v_catName_876_, 2);
v___x_880_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3));
v___x_881_ = lean_string_dec_eq(v_str_879_, v___x_880_);
lean_dec_ref(v_str_879_);
if (v___x_881_ == 0)
{
lean_object* v___x_882_; 
lean_dec(v_rbp_878_);
lean_dec(v_lhsPrec_869_);
lean_dec(v_prec_868_);
v___x_882_ = lean_box(0);
return v___x_882_;
}
else
{
uint8_t v___x_883_; 
v___x_883_ = lean_nat_dec_eq(v_prec_868_, v_lhsPrec_869_);
if (v___x_883_ == 0)
{
v___y_843_ = v_rbp_878_;
v___y_844_ = v_lhsPrec_869_;
v___y_845_ = v___x_881_;
v___y_846_ = v_prec_868_;
v___y_847_ = v___x_826_;
goto v___jp_842_;
}
else
{
lean_object* v___x_884_; lean_object* v___x_885_; uint8_t v___x_886_; 
v___x_884_ = lean_unsigned_to_nat(1u);
v___x_885_ = lean_nat_add(v_lhsPrec_869_, v___x_884_);
v___x_886_ = lean_nat_dec_eq(v___x_885_, v_rbp_878_);
lean_dec(v___x_885_);
v___y_843_ = v_rbp_878_;
v___y_844_ = v_lhsPrec_869_;
v___y_845_ = v___x_881_;
v___y_846_ = v_prec_868_;
v___y_847_ = v___x_886_;
goto v___jp_842_;
}
}
}
else
{
lean_object* v___x_887_; 
lean_dec_ref_known(v_catName_876_, 2);
lean_dec_ref_known(v_p_u2082_871_, 2);
lean_dec(v_lhsPrec_869_);
lean_dec(v_prec_868_);
v___x_887_ = lean_box(0);
return v___x_887_;
}
}
else
{
lean_object* v___x_888_; 
lean_dec_ref_known(v_p_u2082_871_, 2);
lean_dec(v_catName_876_);
lean_dec(v_lhsPrec_869_);
lean_dec(v_prec_868_);
v___x_888_ = lean_box(0);
return v___x_888_;
}
}
else
{
lean_object* v___x_889_; 
lean_dec_ref(v_p_u2082_871_);
lean_dec(v_lhsPrec_869_);
lean_dec(v_prec_868_);
v___x_889_ = lean_box(0);
return v___x_889_;
}
}
else
{
lean_object* v___x_890_; 
lean_dec_ref(v_p_u2082_871_);
lean_dec_ref(v_p_u2081_870_);
lean_dec(v_lhsPrec_869_);
lean_dec(v_prec_868_);
v___x_890_ = lean_box(0);
return v___x_890_;
}
}
}
else
{
lean_object* v___x_891_; 
lean_dec_ref_known(v_name_866_, 2);
lean_dec_ref_known(v_p_865_, 3);
lean_dec_ref_known(v_a_864_, 4);
v___x_891_ = lean_box(0);
return v___x_891_;
}
}
else
{
lean_object* v___x_892_; 
lean_dec_ref_known(v_p_865_, 3);
lean_dec(v_name_866_);
lean_dec_ref_known(v_a_864_, 4);
v___x_892_ = lean_box(0);
return v___x_892_;
}
}
else
{
lean_object* v___x_893_; 
lean_dec_ref(v_p_865_);
lean_dec_ref_known(v_a_864_, 4);
v___x_893_ = lean_box(0);
return v___x_893_;
}
}
else
{
lean_object* v___x_894_; 
lean_dec(v_a_864_);
v___x_894_ = lean_box(0);
return v___x_894_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___boxed(lean_object* v_env_904_, lean_object* v_opts_905_, lean_object* v_kind_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_904_, v_opts_905_, v_kind_906_);
lean_dec_ref(v_opts_905_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(lean_object* v_env_908_, lean_object* v_opts_909_, lean_object* v_kind_910_){
_start:
{
lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_911_ = l_Lean_Fmt_infixFmtAttribute;
lean_inc_ref(v_env_908_);
v___x_912_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_911_, v_env_908_, v_kind_910_);
v___x_913_ = l_List_head_x3f___redArg(v___x_912_);
lean_dec(v___x_912_);
if (lean_obj_tag(v___x_913_) == 0)
{
lean_object* v___x_914_; 
v___x_914_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_908_, v_opts_909_, v_kind_910_);
return v___x_914_;
}
else
{
lean_dec(v_kind_910_);
lean_dec_ref(v_env_908_);
return v___x_913_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f___boxed(lean_object* v_env_915_, lean_object* v_opts_916_, lean_object* v_kind_917_){
_start:
{
lean_object* v_res_918_; 
v_res_918_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_915_, v_opts_916_, v_kind_917_);
lean_dec_ref(v_opts_916_);
return v_res_918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1(lean_object* v_env_919_, lean_object* v_opts_920_, lean_object* v_kind_921_){
_start:
{
uint8_t v___x_922_; lean_object* v___x_923_; 
v___x_922_ = 1;
v___x_923_ = l_Lean_Environment_evalConst___redArg(v_env_919_, v_opts_920_, v_kind_921_, v___x_922_);
if (lean_obj_tag(v___x_923_) == 0)
{
lean_object* v___x_924_; 
lean_dec_ref_known(v___x_923_, 1);
v___x_924_ = lean_box(0);
return v___x_924_;
}
else
{
lean_object* v_a_925_; lean_object* v___x_927_; uint8_t v_isShared_928_; uint8_t v_isSharedCheck_932_; 
v_a_925_ = lean_ctor_get(v___x_923_, 0);
v_isSharedCheck_932_ = !lean_is_exclusive(v___x_923_);
if (v_isSharedCheck_932_ == 0)
{
v___x_927_ = v___x_923_;
v_isShared_928_ = v_isSharedCheck_932_;
goto v_resetjp_926_;
}
else
{
lean_inc(v_a_925_);
lean_dec(v___x_923_);
v___x_927_ = lean_box(0);
v_isShared_928_ = v_isSharedCheck_932_;
goto v_resetjp_926_;
}
v_resetjp_926_:
{
lean_object* v___x_930_; 
if (v_isShared_928_ == 0)
{
v___x_930_ = v___x_927_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v_a_925_);
v___x_930_ = v_reuseFailAlloc_931_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
return v___x_930_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1___boxed(lean_object* v_env_933_, lean_object* v_opts_934_, lean_object* v_kind_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1(v_env_933_, v_opts_934_, v_kind_935_);
lean_dec(v_kind_935_);
lean_dec_ref(v_opts_934_);
lean_dec_ref(v_env_933_);
return v_res_936_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(lean_object* v_env_937_, lean_object* v_opts_938_, lean_object* v_kind_939_){
_start:
{
uint8_t v___x_940_; lean_object* v___x_941_; 
v___x_940_ = 0;
lean_inc(v_kind_939_);
lean_inc_ref(v_env_937_);
v___x_941_ = l_Lean_Environment_find_x3f(v_env_937_, v_kind_939_, v___x_940_);
if (lean_obj_tag(v___x_941_) == 0)
{
lean_dec(v_kind_939_);
lean_dec_ref(v_env_937_);
return v___x_940_;
}
else
{
lean_object* v_val_942_; lean_object* v___x_943_; lean_object* v___x_944_; uint8_t v___x_945_; 
v_val_942_ = lean_ctor_get(v___x_941_, 0);
lean_inc(v_val_942_);
lean_dec_ref_known(v___x_941_, 1);
v___x_943_ = l_Lean_ConstantInfo_type(v_val_942_);
lean_dec(v_val_942_);
v___x_944_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_945_ = l_Lean_Expr_isConstOf(v___x_943_, v___x_944_);
lean_dec_ref(v___x_943_);
if (v___x_945_ == 0)
{
lean_dec(v_kind_939_);
lean_dec_ref(v_env_937_);
return v___x_945_;
}
else
{
lean_object* v___x_946_; 
v___x_946_ = l_Lean_Environment_evalConst___redArg(v_env_937_, v_opts_938_, v_kind_939_, v___x_945_);
lean_dec(v_kind_939_);
lean_dec_ref(v_env_937_);
if (lean_obj_tag(v___x_946_) == 0)
{
lean_dec_ref_known(v___x_946_, 1);
return v___x_940_;
}
else
{
lean_object* v_a_947_; 
v_a_947_ = lean_ctor_get(v___x_946_, 0);
lean_inc(v_a_947_);
lean_dec_ref_known(v___x_946_, 1);
if (lean_obj_tag(v_a_947_) == 3)
{
lean_object* v_p_948_; 
v_p_948_ = lean_ctor_get(v_a_947_, 2);
lean_inc_ref(v_p_948_);
if (lean_obj_tag(v_p_948_) == 2)
{
lean_object* v_name_949_; 
v_name_949_ = lean_ctor_get(v_p_948_, 0);
lean_inc(v_name_949_);
if (lean_obj_tag(v_name_949_) == 1)
{
lean_object* v_pre_950_; 
v_pre_950_ = lean_ctor_get(v_name_949_, 0);
if (lean_obj_tag(v_pre_950_) == 0)
{
lean_object* v_prec_951_; lean_object* v_p_u2081_952_; lean_object* v_p_u2082_953_; lean_object* v_str_954_; lean_object* v___x_955_; uint8_t v___x_956_; 
v_prec_951_ = lean_ctor_get(v_a_947_, 1);
lean_inc(v_prec_951_);
lean_dec_ref_known(v_a_947_, 3);
v_p_u2081_952_ = lean_ctor_get(v_p_948_, 1);
lean_inc_ref(v_p_u2081_952_);
v_p_u2082_953_ = lean_ctor_get(v_p_948_, 2);
lean_inc_ref(v_p_u2082_953_);
lean_dec_ref_known(v_p_948_, 3);
v_str_954_ = lean_ctor_get(v_name_949_, 1);
lean_inc_ref(v_str_954_);
lean_dec_ref_known(v_name_949_, 2);
v___x_955_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2));
v___x_956_ = lean_string_dec_eq(v_str_954_, v___x_955_);
lean_dec_ref(v_str_954_);
if (v___x_956_ == 0)
{
lean_dec_ref(v_p_u2082_953_);
lean_dec_ref(v_p_u2081_952_);
lean_dec(v_prec_951_);
return v___x_956_;
}
else
{
if (lean_obj_tag(v_p_u2081_952_) == 5)
{
lean_dec_ref_known(v_p_u2081_952_, 1);
if (lean_obj_tag(v_p_u2082_953_) == 7)
{
lean_object* v_catName_957_; 
v_catName_957_ = lean_ctor_get(v_p_u2082_953_, 0);
lean_inc(v_catName_957_);
if (lean_obj_tag(v_catName_957_) == 1)
{
lean_object* v_pre_958_; 
v_pre_958_ = lean_ctor_get(v_catName_957_, 0);
if (lean_obj_tag(v_pre_958_) == 0)
{
lean_object* v_rbp_959_; lean_object* v_str_960_; lean_object* v___x_961_; uint8_t v___x_962_; 
v_rbp_959_ = lean_ctor_get(v_p_u2082_953_, 1);
lean_inc(v_rbp_959_);
lean_dec_ref_known(v_p_u2082_953_, 2);
v_str_960_ = lean_ctor_get(v_catName_957_, 1);
lean_inc_ref(v_str_960_);
lean_dec_ref_known(v_catName_957_, 2);
v___x_961_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3));
v___x_962_ = lean_string_dec_eq(v_str_960_, v___x_961_);
lean_dec_ref(v_str_960_);
if (v___x_962_ == 0)
{
lean_dec(v_rbp_959_);
lean_dec(v_prec_951_);
return v___x_962_;
}
else
{
uint8_t v___x_963_; 
v___x_963_ = lean_nat_dec_eq(v_prec_951_, v_rbp_959_);
lean_dec(v_rbp_959_);
lean_dec(v_prec_951_);
return v___x_963_;
}
}
else
{
lean_dec_ref_known(v_catName_957_, 2);
lean_dec_ref_known(v_p_u2082_953_, 2);
lean_dec(v_prec_951_);
return v___x_940_;
}
}
else
{
lean_dec_ref_known(v_p_u2082_953_, 2);
lean_dec(v_catName_957_);
lean_dec(v_prec_951_);
return v___x_940_;
}
}
else
{
lean_dec_ref(v_p_u2082_953_);
lean_dec(v_prec_951_);
return v___x_940_;
}
}
else
{
lean_dec_ref(v_p_u2082_953_);
lean_dec_ref(v_p_u2081_952_);
lean_dec(v_prec_951_);
return v___x_940_;
}
}
}
else
{
lean_dec_ref_known(v_name_949_, 2);
lean_dec_ref_known(v_p_948_, 3);
lean_dec_ref_known(v_a_947_, 3);
return v___x_940_;
}
}
else
{
lean_dec_ref_known(v_p_948_, 3);
lean_dec(v_name_949_);
lean_dec_ref_known(v_a_947_, 3);
return v___x_940_;
}
}
else
{
lean_dec_ref_known(v_a_947_, 3);
lean_dec_ref(v_p_948_);
return v___x_940_;
}
}
else
{
lean_dec(v_a_947_);
return v___x_940_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter___boxed(lean_object* v_env_964_, lean_object* v_opts_965_, lean_object* v_kind_966_){
_start:
{
uint8_t v_res_967_; lean_object* v_r_968_; 
v_res_967_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(v_env_964_, v_opts_965_, v_kind_966_);
lean_dec_ref(v_opts_965_);
v_r_968_ = lean_box(v_res_967_);
return v_r_968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1(lean_object* v_env_969_, lean_object* v_opts_970_, lean_object* v_kind_971_){
_start:
{
uint8_t v___x_972_; lean_object* v___x_973_; 
v___x_972_ = 1;
v___x_973_ = l_Lean_Environment_evalConst___redArg(v_env_969_, v_opts_970_, v_kind_971_, v___x_972_);
if (lean_obj_tag(v___x_973_) == 0)
{
lean_object* v___x_974_; 
lean_dec_ref_known(v___x_973_, 1);
v___x_974_ = lean_box(0);
return v___x_974_;
}
else
{
lean_object* v_a_975_; lean_object* v___x_977_; uint8_t v_isShared_978_; uint8_t v_isSharedCheck_982_; 
v_a_975_ = lean_ctor_get(v___x_973_, 0);
v_isSharedCheck_982_ = !lean_is_exclusive(v___x_973_);
if (v_isSharedCheck_982_ == 0)
{
v___x_977_ = v___x_973_;
v_isShared_978_ = v_isSharedCheck_982_;
goto v_resetjp_976_;
}
else
{
lean_inc(v_a_975_);
lean_dec(v___x_973_);
v___x_977_ = lean_box(0);
v_isShared_978_ = v_isSharedCheck_982_;
goto v_resetjp_976_;
}
v_resetjp_976_:
{
lean_object* v___x_980_; 
if (v_isShared_978_ == 0)
{
v___x_980_ = v___x_977_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v_a_975_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
return v___x_980_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1___boxed(lean_object* v_env_983_, lean_object* v_opts_984_, lean_object* v_kind_985_){
_start:
{
lean_object* v_res_986_; 
v_res_986_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1(v_env_983_, v_opts_984_, v_kind_985_);
lean_dec(v_kind_985_);
lean_dec_ref(v_opts_984_);
lean_dec_ref(v_env_983_);
return v_res_986_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(lean_object* v_env_987_, lean_object* v_opts_988_, lean_object* v_kind_989_){
_start:
{
uint8_t v___x_990_; lean_object* v___x_991_; 
v___x_990_ = 0;
lean_inc(v_kind_989_);
lean_inc_ref(v_env_987_);
v___x_991_ = l_Lean_Environment_find_x3f(v_env_987_, v_kind_989_, v___x_990_);
if (lean_obj_tag(v___x_991_) == 0)
{
lean_dec(v_kind_989_);
lean_dec_ref(v_env_987_);
return v___x_990_;
}
else
{
lean_object* v_val_992_; lean_object* v___x_993_; lean_object* v___x_994_; uint8_t v___x_995_; 
v_val_992_ = lean_ctor_get(v___x_991_, 0);
lean_inc(v_val_992_);
lean_dec_ref_known(v___x_991_, 1);
v___x_993_ = l_Lean_ConstantInfo_type(v_val_992_);
lean_dec(v_val_992_);
v___x_994_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8));
v___x_995_ = l_Lean_Expr_isConstOf(v___x_993_, v___x_994_);
lean_dec_ref(v___x_993_);
if (v___x_995_ == 0)
{
lean_dec(v_kind_989_);
lean_dec_ref(v_env_987_);
return v___x_995_;
}
else
{
lean_object* v___x_996_; 
v___x_996_ = l_Lean_Environment_evalConst___redArg(v_env_987_, v_opts_988_, v_kind_989_, v___x_995_);
lean_dec(v_kind_989_);
lean_dec_ref(v_env_987_);
if (lean_obj_tag(v___x_996_) == 0)
{
lean_dec_ref_known(v___x_996_, 1);
return v___x_990_;
}
else
{
lean_object* v_a_997_; 
v_a_997_ = lean_ctor_get(v___x_996_, 0);
lean_inc(v_a_997_);
lean_dec_ref_known(v___x_996_, 1);
if (lean_obj_tag(v_a_997_) == 4)
{
lean_object* v_p_998_; 
v_p_998_ = lean_ctor_get(v_a_997_, 3);
if (lean_obj_tag(v_p_998_) == 5)
{
lean_object* v_prec_999_; lean_object* v_lhsPrec_1000_; uint8_t v___x_1001_; 
v_prec_999_ = lean_ctor_get(v_a_997_, 1);
lean_inc(v_prec_999_);
v_lhsPrec_1000_ = lean_ctor_get(v_a_997_, 2);
lean_inc(v_lhsPrec_1000_);
lean_dec_ref_known(v_a_997_, 4);
v___x_1001_ = lean_nat_dec_eq(v_prec_999_, v_lhsPrec_1000_);
lean_dec(v_lhsPrec_1000_);
lean_dec(v_prec_999_);
return v___x_1001_;
}
else
{
lean_dec_ref_known(v_a_997_, 4);
return v___x_990_;
}
}
else
{
lean_dec(v_a_997_);
return v___x_990_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter___boxed(lean_object* v_env_1002_, lean_object* v_opts_1003_, lean_object* v_kind_1004_){
_start:
{
uint8_t v_res_1005_; lean_object* v_r_1006_; 
v_res_1005_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(v_env_1002_, v_opts_1003_, v_kind_1004_);
lean_dec_ref(v_opts_1003_);
v_r_1006_ = lean_box(v_res_1005_);
return v_r_1006_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(lean_object* v_a_1133_, lean_object* v_as_1134_, size_t v_i_1135_, size_t v_stop_1136_){
_start:
{
uint8_t v___x_1137_; 
v___x_1137_ = lean_usize_dec_eq(v_i_1135_, v_stop_1136_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; uint8_t v___x_1139_; 
v___x_1138_ = lean_array_uget_borrowed(v_as_1134_, v_i_1135_);
v___x_1139_ = lean_name_eq(v_a_1133_, v___x_1138_);
if (v___x_1139_ == 0)
{
size_t v___x_1140_; size_t v___x_1141_; 
v___x_1140_ = ((size_t)1ULL);
v___x_1141_ = lean_usize_add(v_i_1135_, v___x_1140_);
v_i_1135_ = v___x_1141_;
goto _start;
}
else
{
return v___x_1139_;
}
}
else
{
uint8_t v___x_1143_; 
v___x_1143_ = 0;
return v___x_1143_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0___boxed(lean_object* v_a_1144_, lean_object* v_as_1145_, lean_object* v_i_1146_, lean_object* v_stop_1147_){
_start:
{
size_t v_i_boxed_1148_; size_t v_stop_boxed_1149_; uint8_t v_res_1150_; lean_object* v_r_1151_; 
v_i_boxed_1148_ = lean_unbox_usize(v_i_1146_);
lean_dec(v_i_1146_);
v_stop_boxed_1149_ = lean_unbox_usize(v_stop_1147_);
lean_dec(v_stop_1147_);
v_res_1150_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(v_a_1144_, v_as_1145_, v_i_boxed_1148_, v_stop_boxed_1149_);
lean_dec_ref(v_as_1145_);
lean_dec(v_a_1144_);
v_r_1151_ = lean_box(v_res_1150_);
return v_r_1151_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(lean_object* v_as_1152_, lean_object* v_a_1153_){
_start:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; uint8_t v___x_1156_; 
v___x_1154_ = lean_unsigned_to_nat(0u);
v___x_1155_ = lean_array_get_size(v_as_1152_);
v___x_1156_ = lean_nat_dec_lt(v___x_1154_, v___x_1155_);
if (v___x_1156_ == 0)
{
return v___x_1156_;
}
else
{
size_t v___x_1157_; size_t v___x_1158_; uint8_t v___x_1159_; 
v___x_1157_ = ((size_t)0ULL);
v___x_1158_ = lean_usize_of_nat(v___x_1155_);
v___x_1159_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(v_a_1153_, v_as_1152_, v___x_1157_, v___x_1158_);
return v___x_1159_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0___boxed(lean_object* v_as_1160_, lean_object* v_a_1161_){
_start:
{
uint8_t v_res_1162_; lean_object* v_r_1163_; 
v_res_1162_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v_as_1160_, v_a_1161_);
lean_dec(v_a_1161_);
lean_dec_ref(v_as_1160_);
v_r_1163_ = lean_box(v_res_1162_);
return v_r_1163_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(lean_object* v_x_1169_){
_start:
{
switch(lean_obj_tag(v_x_1169_))
{
case 5:
{
uint8_t v___x_1170_; 
v___x_1170_ = 1;
return v___x_1170_;
}
case 6:
{
uint8_t v___x_1171_; 
v___x_1171_ = 1;
return v___x_1171_;
}
case 12:
{
uint8_t v___x_1172_; 
v___x_1172_ = 1;
return v___x_1172_;
}
case 0:
{
lean_object* v_name_1173_; lean_object* v___x_1174_; uint8_t v___x_1175_; 
v_name_1173_ = lean_ctor_get(v_x_1169_, 0);
v___x_1174_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases));
v___x_1175_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v___x_1174_, v_name_1173_);
return v___x_1175_;
}
case 1:
{
lean_object* v_name_1176_; lean_object* v_p_1177_; lean_object* v___x_1178_; uint8_t v___x_1179_; 
v_name_1176_ = lean_ctor_get(v_x_1169_, 0);
v_p_1177_ = lean_ctor_get(v_x_1169_, 1);
v___x_1178_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases));
v___x_1179_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v___x_1178_, v_name_1176_);
if (v___x_1179_ == 0)
{
return v___x_1179_;
}
else
{
v_x_1169_ = v_p_1177_;
goto _start;
}
}
case 2:
{
lean_object* v_name_1181_; lean_object* v_p_u2081_1182_; lean_object* v_p_u2082_1183_; lean_object* v___x_1187_; uint8_t v___x_1188_; 
v_name_1181_ = lean_ctor_get(v_x_1169_, 0);
v_p_u2081_1182_ = lean_ctor_get(v_x_1169_, 1);
v_p_u2082_1183_ = lean_ctor_get(v_x_1169_, 2);
v___x_1187_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__0));
v___x_1188_ = lean_name_eq(v_name_1181_, v___x_1187_);
if (v___x_1188_ == 0)
{
lean_object* v___x_1189_; uint8_t v___x_1190_; 
v___x_1189_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__2));
v___x_1190_ = lean_name_eq(v_name_1181_, v___x_1189_);
if (v___x_1190_ == 0)
{
return v___x_1190_;
}
else
{
goto v___jp_1184_;
}
}
else
{
goto v___jp_1184_;
}
v___jp_1184_:
{
uint8_t v___x_1185_; 
v___x_1185_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_p_u2081_1182_);
if (v___x_1185_ == 0)
{
return v___x_1185_;
}
else
{
v_x_1169_ = v_p_u2082_1183_;
goto _start;
}
}
}
case 3:
{
lean_object* v_p_1191_; 
v_p_1191_ = lean_ctor_get(v_x_1169_, 2);
v_x_1169_ = v_p_1191_;
goto _start;
}
case 9:
{
lean_object* v_p_1193_; 
v_p_1193_ = lean_ctor_get(v_x_1169_, 2);
v_x_1169_ = v_p_1193_;
goto _start;
}
default: 
{
uint8_t v___x_1195_; 
v___x_1195_ = 0;
return v___x_1195_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___boxed(lean_object* v_x_1196_){
_start:
{
uint8_t v_res_1197_; lean_object* v_r_1198_; 
v_res_1197_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_x_1196_);
lean_dec_ref(v_x_1196_);
v_r_1198_ = lean_box(v_res_1197_);
return v_r_1198_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1(lean_object* v_env_1199_, lean_object* v_opts_1200_, lean_object* v_kind_1201_){
_start:
{
uint8_t v___x_1202_; lean_object* v___x_1203_; 
v___x_1202_ = 1;
v___x_1203_ = l_Lean_Environment_evalConst___redArg(v_env_1199_, v_opts_1200_, v_kind_1201_, v___x_1202_);
if (lean_obj_tag(v___x_1203_) == 0)
{
lean_object* v___x_1204_; 
lean_dec_ref_known(v___x_1203_, 1);
v___x_1204_ = lean_box(0);
return v___x_1204_;
}
else
{
lean_object* v_a_1205_; lean_object* v___x_1207_; uint8_t v_isShared_1208_; uint8_t v_isSharedCheck_1212_; 
v_a_1205_ = lean_ctor_get(v___x_1203_, 0);
v_isSharedCheck_1212_ = !lean_is_exclusive(v___x_1203_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1207_ = v___x_1203_;
v_isShared_1208_ = v_isSharedCheck_1212_;
goto v_resetjp_1206_;
}
else
{
lean_inc(v_a_1205_);
lean_dec(v___x_1203_);
v___x_1207_ = lean_box(0);
v_isShared_1208_ = v_isSharedCheck_1212_;
goto v_resetjp_1206_;
}
v_resetjp_1206_:
{
lean_object* v___x_1210_; 
if (v_isShared_1208_ == 0)
{
v___x_1210_ = v___x_1207_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v_a_1205_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
return v___x_1210_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1___boxed(lean_object* v_env_1213_, lean_object* v_opts_1214_, lean_object* v_kind_1215_){
_start:
{
lean_object* v_res_1216_; 
v_res_1216_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1(v_env_1213_, v_opts_1214_, v_kind_1215_);
lean_dec(v_kind_1215_);
lean_dec_ref(v_opts_1214_);
lean_dec_ref(v_env_1213_);
return v_res_1216_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(lean_object* v_env_1217_, lean_object* v_opts_1218_, lean_object* v_kind_1219_){
_start:
{
uint8_t v___x_1220_; lean_object* v___x_1221_; 
v___x_1220_ = 0;
lean_inc(v_kind_1219_);
lean_inc_ref(v_env_1217_);
v___x_1221_ = l_Lean_Environment_find_x3f(v_env_1217_, v_kind_1219_, v___x_1220_);
if (lean_obj_tag(v___x_1221_) == 0)
{
lean_dec(v_kind_1219_);
lean_dec_ref(v_env_1217_);
return v___x_1220_;
}
else
{
lean_object* v_val_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; uint8_t v___x_1225_; 
v_val_1222_ = lean_ctor_get(v___x_1221_, 0);
lean_inc(v_val_1222_);
lean_dec_ref_known(v___x_1221_, 1);
v___x_1223_ = l_Lean_ConstantInfo_type(v_val_1222_);
lean_dec(v_val_1222_);
v___x_1224_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_1225_ = l_Lean_Expr_isConstOf(v___x_1223_, v___x_1224_);
lean_dec_ref(v___x_1223_);
if (v___x_1225_ == 0)
{
lean_dec(v_kind_1219_);
lean_dec_ref(v_env_1217_);
return v___x_1225_;
}
else
{
lean_object* v___x_1226_; 
v___x_1226_ = l_Lean_Environment_evalConst___redArg(v_env_1217_, v_opts_1218_, v_kind_1219_, v___x_1225_);
lean_dec(v_kind_1219_);
lean_dec_ref(v_env_1217_);
if (lean_obj_tag(v___x_1226_) == 0)
{
lean_dec_ref_known(v___x_1226_, 1);
return v___x_1220_;
}
else
{
lean_object* v_a_1227_; 
v_a_1227_ = lean_ctor_get(v___x_1226_, 0);
lean_inc(v_a_1227_);
lean_dec_ref_known(v___x_1226_, 1);
if (lean_obj_tag(v_a_1227_) == 4)
{
lean_dec_ref_known(v_a_1227_, 4);
return v___x_1220_;
}
else
{
uint8_t v___x_1228_; 
v___x_1228_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_a_1227_);
lean_dec(v_a_1227_);
return v___x_1228_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter___boxed(lean_object* v_env_1229_, lean_object* v_opts_1230_, lean_object* v_kind_1231_){
_start:
{
uint8_t v_res_1232_; lean_object* v_r_1233_; 
v_res_1232_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(v_env_1229_, v_opts_1230_, v_kind_1231_);
lean_dec_ref(v_opts_1230_);
v_r_1233_ = lean_box(v_res_1232_);
return v_r_1233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getConditionalFormatter_x3f(lean_object* v_env_1234_, lean_object* v_kind_1235_){
_start:
{
lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; 
v___x_1236_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_1237_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_1236_, v_env_1234_, v_kind_1235_);
v___x_1238_ = l_List_head_x3f___redArg(v___x_1237_);
lean_dec(v___x_1237_);
return v___x_1238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getConditionalFormatter_x3f___boxed(lean_object* v_env_1239_, lean_object* v_kind_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Lean_Fmt_getConditionalFormatter_x3f(v_env_1239_, v_kind_1240_);
lean_dec(v_kind_1240_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getQuantifierFormatter_x3f(lean_object* v_env_1242_, lean_object* v_kind_1243_){
_start:
{
lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
v___x_1244_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_1245_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_1244_, v_env_1242_, v_kind_1243_);
v___x_1246_ = l_List_head_x3f___redArg(v___x_1245_);
lean_dec(v___x_1245_);
return v___x_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getQuantifierFormatter_x3f___boxed(lean_object* v_env_1247_, lean_object* v_kind_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l_Lean_Fmt_getQuantifierFormatter_x3f(v_env_1247_, v_kind_1248_);
lean_dec(v_kind_1248_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1(lean_object* v_msg_1264_){
_start:
{
lean_object* v___f_1265_; lean_object* v___f_1266_; lean_object* v___f_1267_; lean_object* v___f_1268_; lean_object* v___f_1269_; lean_object* v___f_1270_; lean_object* v___f_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___f_1265_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__0));
v___f_1266_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__1));
v___f_1267_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__2));
v___f_1268_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__3));
v___f_1269_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__4));
v___f_1270_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__5));
v___f_1271_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__6));
v___x_1272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1272_, 0, v___f_1265_);
lean_ctor_set(v___x_1272_, 1, v___f_1266_);
v___x_1273_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1272_);
lean_ctor_set(v___x_1273_, 1, v___f_1267_);
lean_ctor_set(v___x_1273_, 2, v___f_1268_);
lean_ctor_set(v___x_1273_, 3, v___f_1269_);
lean_ctor_set(v___x_1273_, 4, v___f_1270_);
v___x_1274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
lean_ctor_set(v___x_1274_, 1, v___f_1271_);
v___x_1275_ = ((lean_object*)(l_Lean_Fmt_instInhabitedQuantifierChain_default));
v___x_1276_ = l_instInhabitedOfMonad___redArg(v___x_1274_, v___x_1275_);
v___x_1277_ = lean_panic_fn_borrowed(v___x_1276_, v_msg_1264_);
lean_dec(v___x_1276_);
return v___x_1277_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(lean_object* v_env_1278_, lean_object* v_a_1279_){
_start:
{
lean_object* v_snd_1280_; lean_object* v___x_1282_; uint8_t v_isShared_1283_; uint8_t v_isSharedCheck_1343_; 
v_snd_1280_ = lean_ctor_get(v_a_1279_, 1);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_a_1279_);
if (v_isSharedCheck_1343_ == 0)
{
lean_object* v_unused_1344_; 
v_unused_1344_ = lean_ctor_get(v_a_1279_, 0);
lean_dec(v_unused_1344_);
v___x_1282_ = v_a_1279_;
v_isShared_1283_ = v_isSharedCheck_1343_;
goto v_resetjp_1281_;
}
else
{
lean_inc(v_snd_1280_);
lean_dec(v_a_1279_);
v___x_1282_ = lean_box(0);
v_isShared_1283_ = v_isSharedCheck_1343_;
goto v_resetjp_1281_;
}
v_resetjp_1281_:
{
lean_object* v_snd_1284_; lean_object* v_fst_1285_; lean_object* v___x_1287_; uint8_t v_isShared_1288_; uint8_t v_isSharedCheck_1342_; 
v_snd_1284_ = lean_ctor_get(v_snd_1280_, 1);
v_fst_1285_ = lean_ctor_get(v_snd_1280_, 0);
v_isSharedCheck_1342_ = !lean_is_exclusive(v_snd_1280_);
if (v_isSharedCheck_1342_ == 0)
{
v___x_1287_ = v_snd_1280_;
v_isShared_1288_ = v_isSharedCheck_1342_;
goto v_resetjp_1286_;
}
else
{
lean_inc(v_snd_1284_);
lean_inc(v_fst_1285_);
lean_dec(v_snd_1280_);
v___x_1287_ = lean_box(0);
v_isShared_1288_ = v_isSharedCheck_1342_;
goto v_resetjp_1286_;
}
v_resetjp_1286_:
{
if (lean_obj_tag(v_fst_1285_) == 1)
{
lean_object* v_fst_1289_; lean_object* v_snd_1290_; lean_object* v___x_1292_; uint8_t v_isShared_1293_; uint8_t v_isSharedCheck_1324_; 
v_fst_1289_ = lean_ctor_get(v_snd_1284_, 0);
v_snd_1290_ = lean_ctor_get(v_snd_1284_, 1);
v_isSharedCheck_1324_ = !lean_is_exclusive(v_snd_1284_);
if (v_isSharedCheck_1324_ == 0)
{
v___x_1292_ = v_snd_1284_;
v_isShared_1293_ = v_isSharedCheck_1324_;
goto v_resetjp_1291_;
}
else
{
lean_inc(v_snd_1290_);
lean_inc(v_fst_1289_);
lean_dec(v_snd_1284_);
v___x_1292_ = lean_box(0);
v_isShared_1293_ = v_isSharedCheck_1324_;
goto v_resetjp_1291_;
}
v_resetjp_1291_:
{
lean_object* v_val_1294_; lean_object* v___x_1295_; 
v_val_1294_ = lean_ctor_get(v_fst_1285_, 0);
lean_inc(v_val_1294_);
lean_inc(v_fst_1289_);
v___x_1295_ = lean_apply_1(v_val_1294_, v_fst_1289_);
if (lean_obj_tag(v___x_1295_) == 1)
{
lean_object* v_val_1296_; lean_object* v_toQuantifierHeadComponents_1297_; lean_object* v_body_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1304_; 
lean_dec(v_fst_1289_);
lean_dec_ref_known(v_fst_1285_, 1);
v_val_1296_ = lean_ctor_get(v___x_1295_, 0);
lean_inc(v_val_1296_);
lean_dec_ref_known(v___x_1295_, 1);
v_toQuantifierHeadComponents_1297_ = lean_ctor_get(v_val_1296_, 0);
lean_inc_ref(v_toQuantifierHeadComponents_1297_);
v_body_1298_ = lean_ctor_get(v_val_1296_, 1);
lean_inc_n(v_body_1298_, 2);
lean_dec(v_val_1296_);
v___x_1299_ = lean_box(0);
v___x_1300_ = lean_array_push(v_snd_1290_, v_toQuantifierHeadComponents_1297_);
v___x_1301_ = l_Lean_Syntax_getKind(v_body_1298_);
lean_inc_ref(v_env_1278_);
v___x_1302_ = l_Lean_Fmt_getQuantifierFormatter_x3f(v_env_1278_, v___x_1301_);
lean_dec(v___x_1301_);
if (v_isShared_1293_ == 0)
{
lean_ctor_set(v___x_1292_, 1, v___x_1300_);
lean_ctor_set(v___x_1292_, 0, v_body_1298_);
v___x_1304_ = v___x_1292_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v_body_1298_);
lean_ctor_set(v_reuseFailAlloc_1312_, 1, v___x_1300_);
v___x_1304_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
lean_object* v___x_1306_; 
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 1, v___x_1304_);
lean_ctor_set(v___x_1287_, 0, v___x_1302_);
v___x_1306_ = v___x_1287_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v___x_1302_);
lean_ctor_set(v_reuseFailAlloc_1311_, 1, v___x_1304_);
v___x_1306_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___x_1308_; 
if (v_isShared_1283_ == 0)
{
lean_ctor_set(v___x_1282_, 1, v___x_1306_);
lean_ctor_set(v___x_1282_, 0, v___x_1299_);
v___x_1308_ = v___x_1282_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v___x_1299_);
lean_ctor_set(v_reuseFailAlloc_1310_, 1, v___x_1306_);
v___x_1308_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
v_a_1279_ = v___x_1308_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1316_; 
lean_dec(v___x_1295_);
lean_dec_ref(v_env_1278_);
lean_inc(v_fst_1289_);
lean_inc(v_snd_1290_);
v___x_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1313_, 0, v_snd_1290_);
lean_ctor_set(v___x_1313_, 1, v_fst_1289_);
v___x_1314_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1314_, 0, v___x_1313_);
if (v_isShared_1293_ == 0)
{
v___x_1316_ = v___x_1292_;
goto v_reusejp_1315_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_fst_1289_);
lean_ctor_set(v_reuseFailAlloc_1323_, 1, v_snd_1290_);
v___x_1316_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1315_;
}
v_reusejp_1315_:
{
lean_object* v___x_1318_; 
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 1, v___x_1316_);
v___x_1318_ = v___x_1287_;
goto v_reusejp_1317_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v_fst_1285_);
lean_ctor_set(v_reuseFailAlloc_1322_, 1, v___x_1316_);
v___x_1318_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1317_;
}
v_reusejp_1317_:
{
lean_object* v___x_1320_; 
if (v_isShared_1283_ == 0)
{
lean_ctor_set(v___x_1282_, 1, v___x_1318_);
lean_ctor_set(v___x_1282_, 0, v___x_1314_);
v___x_1320_ = v___x_1282_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1321_; 
v_reuseFailAlloc_1321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1321_, 0, v___x_1314_);
lean_ctor_set(v_reuseFailAlloc_1321_, 1, v___x_1318_);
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
}
}
else
{
lean_object* v_fst_1325_; lean_object* v_snd_1326_; lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1341_; 
lean_dec_ref(v_env_1278_);
v_fst_1325_ = lean_ctor_get(v_snd_1284_, 0);
v_snd_1326_ = lean_ctor_get(v_snd_1284_, 1);
v_isSharedCheck_1341_ = !lean_is_exclusive(v_snd_1284_);
if (v_isSharedCheck_1341_ == 0)
{
v___x_1328_ = v_snd_1284_;
v_isShared_1329_ = v_isSharedCheck_1341_;
goto v_resetjp_1327_;
}
else
{
lean_inc(v_snd_1326_);
lean_inc(v_fst_1325_);
lean_dec(v_snd_1284_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1341_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1333_; 
lean_inc(v_fst_1325_);
lean_inc(v_snd_1326_);
v___x_1330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1330_, 0, v_snd_1326_);
lean_ctor_set(v___x_1330_, 1, v_fst_1325_);
v___x_1331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1331_, 0, v___x_1330_);
if (v_isShared_1329_ == 0)
{
v___x_1333_ = v___x_1328_;
goto v_reusejp_1332_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v_fst_1325_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v_snd_1326_);
v___x_1333_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1332_;
}
v_reusejp_1332_:
{
lean_object* v___x_1335_; 
if (v_isShared_1288_ == 0)
{
lean_ctor_set(v___x_1287_, 1, v___x_1333_);
v___x_1335_ = v___x_1287_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v_fst_1285_);
lean_ctor_set(v_reuseFailAlloc_1339_, 1, v___x_1333_);
v___x_1335_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
lean_object* v___x_1337_; 
if (v_isShared_1283_ == 0)
{
lean_ctor_set(v___x_1282_, 1, v___x_1335_);
lean_ctor_set(v___x_1282_, 0, v___x_1331_);
v___x_1337_ = v___x_1282_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v___x_1331_);
lean_ctor_set(v_reuseFailAlloc_1338_, 1, v___x_1335_);
v___x_1337_ = v_reuseFailAlloc_1338_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
return v___x_1337_;
}
}
}
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3(void){
_start:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1349_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__2));
v___x_1350_ = lean_unsigned_to_nat(2u);
v___x_1351_ = lean_unsigned_to_nat(248u);
v___x_1352_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__1));
v___x_1353_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_1354_ = l_mkPanicMessageWithDecl(v___x_1353_, v___x_1352_, v___x_1351_, v___x_1350_, v___x_1349_);
return v___x_1354_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(lean_object* v_env_1355_, lean_object* v_deconstructQuantifier_x3f_1356_, lean_object* v_stx_1357_){
_start:
{
lean_object* v_deconstructQuantifier_x3f_1358_; lean_object* v_quantifiers_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v_fst_1365_; 
v_deconstructQuantifier_x3f_1358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_deconstructQuantifier_x3f_1358_, 0, v_deconstructQuantifier_x3f_1356_);
v_quantifiers_1359_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__0));
v___x_1360_ = lean_box(0);
v___x_1361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1361_, 0, v_stx_1357_);
lean_ctor_set(v___x_1361_, 1, v_quantifiers_1359_);
v___x_1362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1362_, 0, v_deconstructQuantifier_x3f_1358_);
lean_ctor_set(v___x_1362_, 1, v___x_1361_);
v___x_1363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1363_, 0, v___x_1360_);
lean_ctor_set(v___x_1363_, 1, v___x_1362_);
v___x_1364_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1355_, v___x_1363_);
v_fst_1365_ = lean_ctor_get(v___x_1364_, 0);
lean_inc(v_fst_1365_);
lean_dec_ref(v___x_1364_);
if (lean_obj_tag(v_fst_1365_) == 0)
{
lean_object* v___x_1366_; lean_object* v___x_1367_; 
v___x_1366_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3);
v___x_1367_ = l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1(v___x_1366_);
return v___x_1367_;
}
else
{
lean_object* v_val_1368_; 
v_val_1368_ = lean_ctor_get(v_fst_1365_, 0);
lean_inc(v_val_1368_);
lean_dec_ref_known(v_fst_1365_, 1);
return v_val_1368_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0(lean_object* v_env_1369_, lean_object* v_inst_1370_, lean_object* v_a_1371_){
_start:
{
lean_object* v___x_1372_; 
v___x_1372_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1369_, v_a_1371_);
return v___x_1372_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(lean_object* v_x_1373_, lean_object* v_x_1374_){
_start:
{
if (lean_obj_tag(v_x_1373_) == 0)
{
if (lean_obj_tag(v_x_1374_) == 0)
{
uint8_t v___x_1375_; 
v___x_1375_ = 1;
return v___x_1375_;
}
else
{
uint8_t v___x_1376_; 
v___x_1376_ = 0;
return v___x_1376_;
}
}
else
{
if (lean_obj_tag(v_x_1374_) == 0)
{
uint8_t v___x_1377_; 
v___x_1377_ = 0;
return v___x_1377_;
}
else
{
lean_object* v_val_1378_; lean_object* v_val_1379_; uint8_t v___x_1380_; 
v_val_1378_ = lean_ctor_get(v_x_1373_, 0);
v_val_1379_ = lean_ctor_get(v_x_1374_, 0);
v___x_1380_ = l_Lean_Fmt_instBEqInfixOperationPrecs_beq(v_val_1378_, v_val_1379_);
return v___x_1380_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1___boxed(lean_object* v_x_1381_, lean_object* v_x_1382_){
_start:
{
uint8_t v_res_1383_; lean_object* v_r_1384_; 
v_res_1383_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(v_x_1381_, v_x_1382_);
lean_dec(v_x_1382_);
lean_dec(v_x_1381_);
v_r_1384_ = lean_box(v_res_1383_);
return v_r_1384_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(lean_object* v_a_1385_, lean_object* v_x_1386_){
_start:
{
if (lean_obj_tag(v_x_1386_) == 0)
{
uint8_t v___x_1387_; 
v___x_1387_ = 0;
return v___x_1387_;
}
else
{
lean_object* v_key_1388_; lean_object* v_tail_1389_; uint8_t v___x_1390_; 
v_key_1388_ = lean_ctor_get(v_x_1386_, 0);
v_tail_1389_ = lean_ctor_get(v_x_1386_, 2);
v___x_1390_ = lean_name_eq(v_key_1388_, v_a_1385_);
if (v___x_1390_ == 0)
{
v_x_1386_ = v_tail_1389_;
goto _start;
}
else
{
return v___x_1390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg___boxed(lean_object* v_a_1392_, lean_object* v_x_1393_){
_start:
{
uint8_t v_res_1394_; lean_object* v_r_1395_; 
v_res_1394_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1392_, v_x_1393_);
lean_dec(v_x_1393_);
lean_dec(v_a_1392_);
v_r_1395_ = lean_box(v_res_1394_);
return v_r_1395_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(lean_object* v_m_1396_, lean_object* v_a_1397_){
_start:
{
lean_object* v_buckets_1398_; lean_object* v___x_1399_; uint64_t v___y_1401_; 
v_buckets_1398_ = lean_ctor_get(v_m_1396_, 1);
v___x_1399_ = lean_array_get_size(v_buckets_1398_);
if (lean_obj_tag(v_a_1397_) == 0)
{
uint64_t v___x_1415_; 
v___x_1415_ = 1723ULL;
v___y_1401_ = v___x_1415_;
goto v___jp_1400_;
}
else
{
uint64_t v_hash_1416_; 
v_hash_1416_ = lean_ctor_get_uint64(v_a_1397_, sizeof(void*)*2);
v___y_1401_ = v_hash_1416_;
goto v___jp_1400_;
}
v___jp_1400_:
{
uint64_t v___x_1402_; uint64_t v___x_1403_; uint64_t v_fold_1404_; uint64_t v___x_1405_; uint64_t v___x_1406_; uint64_t v___x_1407_; size_t v___x_1408_; size_t v___x_1409_; size_t v___x_1410_; size_t v___x_1411_; size_t v___x_1412_; lean_object* v___x_1413_; uint8_t v___x_1414_; 
v___x_1402_ = 32ULL;
v___x_1403_ = lean_uint64_shift_right(v___y_1401_, v___x_1402_);
v_fold_1404_ = lean_uint64_xor(v___y_1401_, v___x_1403_);
v___x_1405_ = 16ULL;
v___x_1406_ = lean_uint64_shift_right(v_fold_1404_, v___x_1405_);
v___x_1407_ = lean_uint64_xor(v_fold_1404_, v___x_1406_);
v___x_1408_ = lean_uint64_to_usize(v___x_1407_);
v___x_1409_ = lean_usize_of_nat(v___x_1399_);
v___x_1410_ = ((size_t)1ULL);
v___x_1411_ = lean_usize_sub(v___x_1409_, v___x_1410_);
v___x_1412_ = lean_usize_land(v___x_1408_, v___x_1411_);
v___x_1413_ = lean_array_uget_borrowed(v_buckets_1398_, v___x_1412_);
v___x_1414_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1397_, v___x_1413_);
return v___x_1414_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg___boxed(lean_object* v_m_1417_, lean_object* v_a_1418_){
_start:
{
uint8_t v_res_1419_; lean_object* v_r_1420_; 
v_res_1419_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_m_1417_, v_a_1418_);
lean_dec(v_a_1418_);
lean_dec_ref(v_m_1417_);
v_r_1420_ = lean_box(v_res_1419_);
return v_r_1420_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(lean_object* v_env_1421_, lean_object* v_opts_1422_, lean_object* v_op_1423_, lean_object* v_stx_1424_){
_start:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; uint8_t v___x_1443_; 
v___x_1441_ = l_Lean_Syntax_getNumArgs(v_stx_1424_);
v___x_1442_ = lean_unsigned_to_nat(3u);
v___x_1443_ = lean_nat_dec_eq(v___x_1441_, v___x_1442_);
lean_dec(v___x_1441_);
if (v___x_1443_ == 0)
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
lean_dec_ref(v_env_1421_);
v___x_1444_ = lean_unsigned_to_nat(1u);
v___x_1445_ = lean_mk_empty_array_with_capacity(v___x_1444_);
v___x_1446_ = lean_array_push(v___x_1445_, v_stx_1424_);
return v___x_1446_;
}
else
{
lean_object* v_precs_x3f_1447_; lean_object* v_extendedChainKinds_1448_; lean_object* v___x_1449_; 
v_precs_x3f_1447_ = lean_ctor_get(v_op_1423_, 0);
v_extendedChainKinds_1448_ = lean_ctor_get(v_op_1423_, 1);
lean_inc(v_stx_1424_);
v___x_1449_ = l_Lean_Syntax_getKind(v_stx_1424_);
if (lean_obj_tag(v_precs_x3f_1447_) == 0)
{
goto v___jp_1450_;
}
else
{
lean_object* v_op_x27_x3f_1455_; 
lean_inc(v___x_1449_);
lean_inc_ref(v_env_1421_);
v_op_x27_x3f_1455_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_1421_, v_opts_1422_, v___x_1449_);
if (lean_obj_tag(v_op_x27_x3f_1455_) == 0)
{
goto v___jp_1450_;
}
else
{
lean_object* v_val_1456_; lean_object* v_precs_x3f_1457_; uint8_t v___x_1458_; 
v_val_1456_ = lean_ctor_get(v_op_x27_x3f_1455_, 0);
lean_inc(v_val_1456_);
lean_dec_ref_known(v_op_x27_x3f_1455_, 1);
v_precs_x3f_1457_ = lean_ctor_get(v_val_1456_, 0);
lean_inc(v_precs_x3f_1457_);
lean_dec(v_val_1456_);
v___x_1458_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(v_precs_x3f_1457_, v_precs_x3f_1447_);
lean_dec(v_precs_x3f_1457_);
if (v___x_1458_ == 0)
{
goto v___jp_1450_;
}
else
{
lean_dec(v___x_1449_);
goto v___jp_1425_;
}
}
}
v___jp_1450_:
{
uint8_t v___x_1451_; 
v___x_1451_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_extendedChainKinds_1448_, v___x_1449_);
lean_dec(v___x_1449_);
if (v___x_1451_ == 0)
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; 
lean_dec_ref(v_env_1421_);
v___x_1452_ = lean_unsigned_to_nat(1u);
v___x_1453_ = lean_mk_empty_array_with_capacity(v___x_1452_);
v___x_1454_ = lean_array_push(v___x_1453_, v_stx_1424_);
return v___x_1454_;
}
else
{
goto v___jp_1425_;
}
}
}
v___jp_1425_:
{
lean_object* v___x_1426_; lean_object* v_op_1427_; uint8_t v___x_1428_; 
v___x_1426_ = lean_unsigned_to_nat(1u);
v_op_1427_ = l_Lean_Syntax_getArg(v_stx_1424_, v___x_1426_);
v___x_1428_ = l_Lean_Syntax_isAtom(v_op_1427_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
lean_dec(v_op_1427_);
lean_dec_ref(v_env_1421_);
v___x_1429_ = lean_mk_empty_array_with_capacity(v___x_1426_);
v___x_1430_ = lean_array_push(v___x_1429_, v_stx_1424_);
return v___x_1430_;
}
else
{
lean_object* v___x_1431_; lean_object* v_left_1432_; lean_object* v___x_1433_; lean_object* v_right_1434_; lean_object* v_leftChain_1435_; lean_object* v_rightChain_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; 
v___x_1431_ = lean_unsigned_to_nat(0u);
v_left_1432_ = l_Lean_Syntax_getArg(v_stx_1424_, v___x_1431_);
v___x_1433_ = lean_unsigned_to_nat(2u);
v_right_1434_ = l_Lean_Syntax_getArg(v_stx_1424_, v___x_1433_);
lean_dec(v_stx_1424_);
lean_inc_ref(v_env_1421_);
v_leftChain_1435_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1421_, v_opts_1422_, v_op_1423_, v_left_1432_);
v_rightChain_1436_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1421_, v_opts_1422_, v_op_1423_, v_right_1434_);
v___x_1437_ = lean_mk_empty_array_with_capacity(v___x_1426_);
v___x_1438_ = lean_array_push(v___x_1437_, v_op_1427_);
v___x_1439_ = l_Array_append___redArg(v_leftChain_1435_, v___x_1438_);
lean_dec_ref(v___x_1438_);
v___x_1440_ = l_Array_append___redArg(v___x_1439_, v_rightChain_1436_);
lean_dec_ref(v_rightChain_1436_);
return v___x_1440_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain___boxed(lean_object* v_env_1459_, lean_object* v_opts_1460_, lean_object* v_op_1461_, lean_object* v_stx_1462_){
_start:
{
lean_object* v_res_1463_; 
v_res_1463_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1459_, v_opts_1460_, v_op_1461_, v_stx_1462_);
lean_dec_ref(v_op_1461_);
lean_dec_ref(v_opts_1460_);
return v_res_1463_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0(lean_object* v_00_u03b2_1464_, lean_object* v_m_1465_, lean_object* v_a_1466_){
_start:
{
uint8_t v___x_1467_; 
v___x_1467_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_m_1465_, v_a_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___boxed(lean_object* v_00_u03b2_1468_, lean_object* v_m_1469_, lean_object* v_a_1470_){
_start:
{
uint8_t v_res_1471_; lean_object* v_r_1472_; 
v_res_1471_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0(v_00_u03b2_1468_, v_m_1469_, v_a_1470_);
lean_dec(v_a_1470_);
lean_dec_ref(v_m_1469_);
v_r_1472_ = lean_box(v_res_1471_);
return v_r_1472_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0(lean_object* v_00_u03b2_1473_, lean_object* v_a_1474_, lean_object* v_x_1475_){
_start:
{
uint8_t v___x_1476_; 
v___x_1476_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1474_, v_x_1475_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1477_, lean_object* v_a_1478_, lean_object* v_x_1479_){
_start:
{
uint8_t v_res_1480_; lean_object* v_r_1481_; 
v_res_1480_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0(v_00_u03b2_1477_, v_a_1478_, v_x_1479_);
lean_dec(v_x_1479_);
lean_dec(v_a_1478_);
v_r_1481_ = lean_box(v_res_1480_);
return v_r_1481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(lean_object* v___x_1482_, lean_object* v___x_1483_, lean_object* v___x_1484_, lean_object* v_a_1485_, lean_object* v_b_1486_){
_start:
{
lean_object* v_it_1488_; lean_object* v_startInclusive_1489_; lean_object* v_endExclusive_1490_; 
if (lean_obj_tag(v_a_1485_) == 0)
{
lean_object* v_currPos_1496_; lean_object* v_searcher_1497_; lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1603_; 
v_currPos_1496_ = lean_ctor_get(v_a_1485_, 0);
v_searcher_1497_ = lean_ctor_get(v_a_1485_, 1);
v_isSharedCheck_1603_ = !lean_is_exclusive(v_a_1485_);
if (v_isSharedCheck_1603_ == 0)
{
v___x_1499_ = v_a_1485_;
v_isShared_1500_ = v_isSharedCheck_1603_;
goto v_resetjp_1498_;
}
else
{
lean_inc(v_searcher_1497_);
lean_inc(v_currPos_1496_);
lean_dec(v_a_1485_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1603_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
lean_object* v_it_1502_; lean_object* v_it_1508_; lean_object* v_startPos_1509_; lean_object* v_endPos_1510_; 
switch(lean_obj_tag(v_searcher_1497_))
{
case 0:
{
lean_object* v_pos_1523_; lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_1535_; 
lean_del_object(v___x_1499_);
v_pos_1523_ = lean_ctor_get(v_searcher_1497_, 0);
v_isSharedCheck_1535_ = !lean_is_exclusive(v_searcher_1497_);
if (v_isSharedCheck_1535_ == 0)
{
v___x_1525_ = v_searcher_1497_;
v_isShared_1526_ = v_isSharedCheck_1535_;
goto v_resetjp_1524_;
}
else
{
lean_inc(v_pos_1523_);
lean_dec(v_searcher_1497_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_1535_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
lean_object* v_startInclusive_1527_; lean_object* v_endExclusive_1528_; lean_object* v___x_1529_; uint8_t v_decide_1530_; 
v_startInclusive_1527_ = lean_ctor_get(v___x_1483_, 1);
v_endExclusive_1528_ = lean_ctor_get(v___x_1483_, 2);
v___x_1529_ = lean_nat_sub(v_endExclusive_1528_, v_startInclusive_1527_);
v_decide_1530_ = lean_nat_dec_eq(v_pos_1523_, v___x_1529_);
lean_dec(v___x_1529_);
if (v_decide_1530_ == 0)
{
lean_object* v___x_1532_; 
lean_inc(v_pos_1523_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set_tag(v___x_1525_, 1);
v___x_1532_ = v___x_1525_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v_pos_1523_);
v___x_1532_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
lean_inc(v_pos_1523_);
v_it_1508_ = v___x_1532_;
v_startPos_1509_ = v_pos_1523_;
v_endPos_1510_ = v_pos_1523_;
goto v___jp_1507_;
}
}
else
{
lean_object* v___x_1534_; 
lean_del_object(v___x_1525_);
v___x_1534_ = lean_box(3);
lean_inc(v_pos_1523_);
v_it_1508_ = v___x_1534_;
v_startPos_1509_ = v_pos_1523_;
v_endPos_1510_ = v_pos_1523_;
goto v___jp_1507_;
}
}
}
case 1:
{
lean_object* v_pos_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1544_; 
v_pos_1536_ = lean_ctor_get(v_searcher_1497_, 0);
v_isSharedCheck_1544_ = !lean_is_exclusive(v_searcher_1497_);
if (v_isSharedCheck_1544_ == 0)
{
v___x_1538_ = v_searcher_1497_;
v_isShared_1539_ = v_isSharedCheck_1544_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_pos_1536_);
lean_dec(v_searcher_1497_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1544_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v___x_1540_; lean_object* v___x_1542_; 
v___x_1540_ = lean_string_utf8_next_fast(v___x_1482_, v_pos_1536_);
lean_dec(v_pos_1536_);
if (v_isShared_1539_ == 0)
{
lean_ctor_set_tag(v___x_1538_, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1540_);
v___x_1542_ = v___x_1538_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v___x_1540_);
v___x_1542_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
v_it_1502_ = v___x_1542_;
goto v___jp_1501_;
}
}
}
case 2:
{
lean_object* v_needle_1545_; lean_object* v_table_1546_; lean_object* v_stackPos_1547_; lean_object* v_needlePos_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1602_; 
v_needle_1545_ = lean_ctor_get(v_searcher_1497_, 0);
v_table_1546_ = lean_ctor_get(v_searcher_1497_, 1);
v_stackPos_1547_ = lean_ctor_get(v_searcher_1497_, 2);
v_needlePos_1548_ = lean_ctor_get(v_searcher_1497_, 3);
v_isSharedCheck_1602_ = !lean_is_exclusive(v_searcher_1497_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1550_ = v_searcher_1497_;
v_isShared_1551_ = v_isSharedCheck_1602_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_needlePos_1548_);
lean_inc(v_stackPos_1547_);
lean_inc(v_table_1546_);
lean_inc(v_needle_1545_);
lean_dec(v_searcher_1497_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1602_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v_str_1552_; lean_object* v_startInclusive_1553_; lean_object* v_endExclusive_1554_; lean_object* v_basePos_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; uint8_t v___x_1558_; 
v_str_1552_ = lean_ctor_get(v_needle_1545_, 0);
v_startInclusive_1553_ = lean_ctor_get(v_needle_1545_, 1);
v_endExclusive_1554_ = lean_ctor_get(v_needle_1545_, 2);
v_basePos_1555_ = lean_nat_sub(v_stackPos_1547_, v_needlePos_1548_);
v___x_1556_ = lean_nat_sub(v_endExclusive_1554_, v_startInclusive_1553_);
v___x_1557_ = lean_nat_add(v_basePos_1555_, v___x_1556_);
v___x_1558_ = lean_nat_dec_le(v___x_1557_, v___x_1484_);
lean_dec(v___x_1557_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
lean_dec(v___x_1556_);
lean_del_object(v___x_1550_);
lean_dec(v_needlePos_1548_);
lean_dec(v_stackPos_1547_);
lean_dec_ref(v_table_1546_);
lean_dec_ref(v_needle_1545_);
v___x_1559_ = lean_unsigned_to_nat(1u);
v___x_1560_ = lean_nat_add(v_basePos_1555_, v___x_1559_);
lean_dec(v_basePos_1555_);
v___x_1561_ = lean_nat_dec_le(v___x_1560_, v___x_1484_);
lean_dec(v___x_1560_);
if (v___x_1561_ == 0)
{
lean_del_object(v___x_1499_);
goto v___jp_1521_;
}
else
{
lean_object* v___x_1562_; 
v___x_1562_ = lean_box(3);
v_it_1502_ = v___x_1562_;
goto v___jp_1501_;
}
}
else
{
uint8_t v_stackByte_1563_; lean_object* v___x_1564_; uint8_t v_patByte_1565_; uint8_t v___x_1566_; 
lean_dec(v_basePos_1555_);
lean_inc(v_stackPos_1547_);
v_stackByte_1563_ = lean_string_get_byte_fast(v___x_1482_, v_stackPos_1547_);
v___x_1564_ = lean_nat_add(v_startInclusive_1553_, v_needlePos_1548_);
v_patByte_1565_ = lean_string_get_byte_fast(v_str_1552_, v___x_1564_);
v___x_1566_ = lean_uint8_dec_eq(v_stackByte_1563_, v_patByte_1565_);
if (v___x_1566_ == 0)
{
lean_object* v___x_1567_; uint8_t v_decide_1568_; 
lean_dec(v___x_1556_);
v___x_1567_ = lean_unsigned_to_nat(0u);
v_decide_1568_ = lean_nat_dec_eq(v_needlePos_1548_, v___x_1567_);
if (v_decide_1568_ == 0)
{
lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v_newNeedlePos_1571_; uint8_t v___x_1572_; 
v___x_1569_ = lean_unsigned_to_nat(1u);
v___x_1570_ = lean_nat_sub(v_needlePos_1548_, v___x_1569_);
lean_dec(v_needlePos_1548_);
v_newNeedlePos_1571_ = lean_array_fget_borrowed(v_table_1546_, v___x_1570_);
lean_dec(v___x_1570_);
v___x_1572_ = lean_nat_dec_eq(v_newNeedlePos_1571_, v___x_1567_);
if (v___x_1572_ == 0)
{
lean_object* v___x_1574_; 
lean_inc(v_newNeedlePos_1571_);
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 3, v_newNeedlePos_1571_);
v___x_1574_ = v___x_1550_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v_needle_1545_);
lean_ctor_set(v_reuseFailAlloc_1575_, 1, v_table_1546_);
lean_ctor_set(v_reuseFailAlloc_1575_, 2, v_stackPos_1547_);
lean_ctor_set(v_reuseFailAlloc_1575_, 3, v_newNeedlePos_1571_);
v___x_1574_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
v_it_1502_ = v___x_1574_;
goto v___jp_1501_;
}
}
else
{
lean_object* v_nextStackPos_1576_; lean_object* v___x_1578_; 
v_nextStackPos_1576_ = l_String_Slice_posGE___redArg(v___x_1483_, v_stackPos_1547_);
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 3, v___x_1567_);
lean_ctor_set(v___x_1550_, 2, v_nextStackPos_1576_);
v___x_1578_ = v___x_1550_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v_needle_1545_);
lean_ctor_set(v_reuseFailAlloc_1579_, 1, v_table_1546_);
lean_ctor_set(v_reuseFailAlloc_1579_, 2, v_nextStackPos_1576_);
lean_ctor_set(v_reuseFailAlloc_1579_, 3, v___x_1567_);
v___x_1578_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
v_it_1502_ = v___x_1578_;
goto v___jp_1501_;
}
}
}
else
{
lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v_nextStackPos_1582_; lean_object* v___x_1584_; 
lean_dec(v_needlePos_1548_);
v___x_1580_ = lean_unsigned_to_nat(1u);
v___x_1581_ = lean_nat_add(v_stackPos_1547_, v___x_1580_);
lean_dec(v_stackPos_1547_);
v_nextStackPos_1582_ = l_String_Slice_posGE___redArg(v___x_1483_, v___x_1581_);
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 3, v___x_1567_);
lean_ctor_set(v___x_1550_, 2, v_nextStackPos_1582_);
v___x_1584_ = v___x_1550_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_needle_1545_);
lean_ctor_set(v_reuseFailAlloc_1585_, 1, v_table_1546_);
lean_ctor_set(v_reuseFailAlloc_1585_, 2, v_nextStackPos_1582_);
lean_ctor_set(v_reuseFailAlloc_1585_, 3, v___x_1567_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
v_it_1502_ = v___x_1584_;
goto v___jp_1501_;
}
}
}
else
{
lean_object* v___x_1586_; lean_object* v_nextStackPos_1587_; lean_object* v_nextNeedlePos_1588_; uint8_t v_decide_1589_; 
lean_del_object(v___x_1499_);
v___x_1586_ = lean_unsigned_to_nat(1u);
v_nextStackPos_1587_ = lean_nat_add(v_stackPos_1547_, v___x_1586_);
lean_dec(v_stackPos_1547_);
v_nextNeedlePos_1588_ = lean_nat_add(v_needlePos_1548_, v___x_1586_);
lean_dec(v_needlePos_1548_);
v_decide_1589_ = lean_nat_dec_eq(v_nextNeedlePos_1588_, v___x_1556_);
lean_dec(v___x_1556_);
if (v_decide_1589_ == 0)
{
lean_object* v___x_1591_; 
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 3, v_nextNeedlePos_1588_);
lean_ctor_set(v___x_1550_, 2, v_nextStackPos_1587_);
v___x_1591_ = v___x_1550_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v_needle_1545_);
lean_ctor_set(v_reuseFailAlloc_1594_, 1, v_table_1546_);
lean_ctor_set(v_reuseFailAlloc_1594_, 2, v_nextStackPos_1587_);
lean_ctor_set(v_reuseFailAlloc_1594_, 3, v_nextNeedlePos_1588_);
v___x_1591_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
lean_object* v___x_1592_; 
v___x_1592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1592_, 0, v_currPos_1496_);
lean_ctor_set(v___x_1592_, 1, v___x_1591_);
v_a_1485_ = v___x_1592_;
goto _start;
}
}
else
{
lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1600_; 
v___x_1595_ = lean_nat_sub(v_nextStackPos_1587_, v_nextNeedlePos_1588_);
lean_dec(v_nextNeedlePos_1588_);
v___x_1596_ = l_String_Slice_pos_x21(v___x_1483_, v___x_1595_);
lean_dec(v___x_1595_);
v___x_1597_ = l_String_Slice_pos_x21(v___x_1483_, v_nextStackPos_1587_);
v___x_1598_ = lean_unsigned_to_nat(0u);
if (v_isShared_1551_ == 0)
{
lean_ctor_set(v___x_1550_, 3, v___x_1598_);
lean_ctor_set(v___x_1550_, 2, v_nextStackPos_1587_);
v___x_1600_ = v___x_1550_;
goto v_reusejp_1599_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v_needle_1545_);
lean_ctor_set(v_reuseFailAlloc_1601_, 1, v_table_1546_);
lean_ctor_set(v_reuseFailAlloc_1601_, 2, v_nextStackPos_1587_);
lean_ctor_set(v_reuseFailAlloc_1601_, 3, v___x_1598_);
v___x_1600_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1599_;
}
v_reusejp_1599_:
{
v_it_1508_ = v___x_1600_;
v_startPos_1509_ = v___x_1596_;
v_endPos_1510_ = v___x_1597_;
goto v___jp_1507_;
}
}
}
}
}
}
default: 
{
lean_del_object(v___x_1499_);
goto v___jp_1521_;
}
}
v___jp_1501_:
{
lean_object* v___x_1504_; 
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 1, v_it_1502_);
v___x_1504_ = v___x_1499_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1506_; 
v_reuseFailAlloc_1506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1506_, 0, v_currPos_1496_);
lean_ctor_set(v_reuseFailAlloc_1506_, 1, v_it_1502_);
v___x_1504_ = v_reuseFailAlloc_1506_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
v_a_1485_ = v___x_1504_;
goto _start;
}
}
v___jp_1507_:
{
lean_object* v_slice_1511_; lean_object* v_startInclusive_1512_; lean_object* v_endExclusive_1513_; lean_object* v___x_1515_; uint8_t v_isShared_1516_; uint8_t v_isSharedCheck_1520_; 
v_slice_1511_ = l_String_Slice_subslice_x21(v___x_1483_, v_currPos_1496_, v_startPos_1509_);
v_startInclusive_1512_ = lean_ctor_get(v_slice_1511_, 0);
v_endExclusive_1513_ = lean_ctor_get(v_slice_1511_, 1);
v_isSharedCheck_1520_ = !lean_is_exclusive(v_slice_1511_);
if (v_isSharedCheck_1520_ == 0)
{
v___x_1515_ = v_slice_1511_;
v_isShared_1516_ = v_isSharedCheck_1520_;
goto v_resetjp_1514_;
}
else
{
lean_inc(v_endExclusive_1513_);
lean_inc(v_startInclusive_1512_);
lean_dec(v_slice_1511_);
v___x_1515_ = lean_box(0);
v_isShared_1516_ = v_isSharedCheck_1520_;
goto v_resetjp_1514_;
}
v_resetjp_1514_:
{
lean_object* v_nextIt_1518_; 
if (v_isShared_1516_ == 0)
{
lean_ctor_set(v___x_1515_, 1, v_it_1508_);
lean_ctor_set(v___x_1515_, 0, v_endPos_1510_);
v_nextIt_1518_ = v___x_1515_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1519_; 
v_reuseFailAlloc_1519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1519_, 0, v_endPos_1510_);
lean_ctor_set(v_reuseFailAlloc_1519_, 1, v_it_1508_);
v_nextIt_1518_ = v_reuseFailAlloc_1519_;
goto v_reusejp_1517_;
}
v_reusejp_1517_:
{
v_it_1488_ = v_nextIt_1518_;
v_startInclusive_1489_ = v_startInclusive_1512_;
v_endExclusive_1490_ = v_endExclusive_1513_;
goto v___jp_1487_;
}
}
}
v___jp_1521_:
{
lean_object* v___x_1522_; 
v___x_1522_ = lean_box(1);
lean_inc(v___x_1484_);
v_it_1488_ = v___x_1522_;
v_startInclusive_1489_ = v_currPos_1496_;
v_endExclusive_1490_ = v___x_1484_;
goto v___jp_1487_;
}
}
}
else
{
lean_dec(v___x_1484_);
lean_dec_ref(v___x_1482_);
return v_b_1486_;
}
v___jp_1487_:
{
lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; 
lean_inc_ref(v___x_1482_);
v___x_1491_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1482_);
lean_ctor_set(v___x_1491_, 1, v_startInclusive_1489_);
lean_ctor_set(v___x_1491_, 2, v_endExclusive_1490_);
v___x_1492_ = l_String_Slice_toString(v___x_1491_);
lean_dec_ref_known(v___x_1491_, 3);
v___x_1493_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_1492_);
v___x_1494_ = lean_array_push(v_b_1486_, v___x_1493_);
v_a_1485_ = v_it_1488_;
v_b_1486_ = v___x_1494_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg___boxed(lean_object* v___x_1604_, lean_object* v___x_1605_, lean_object* v___x_1606_, lean_object* v_a_1607_, lean_object* v_b_1608_){
_start:
{
lean_object* v_res_1609_; 
v_res_1609_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1604_, v___x_1605_, v___x_1606_, v_a_1607_, v_b_1608_);
lean_dec_ref(v___x_1605_);
return v_res_1609_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtRawAsInSource___closed__3(void){
_start:
{
lean_object* v___x_1614_; 
v___x_1614_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawAsInSource(uint8_t v_isFallback_1616_, lean_object* v_stx_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_){
_start:
{
uint8_t v___x_1620_; lean_object* v___x_1621_; 
v___x_1620_ = 0;
v___x_1621_ = l_Lean_Syntax_getPos_x3f(v_stx_1617_, v___x_1620_);
if (lean_obj_tag(v___x_1621_) == 1)
{
lean_object* v_val_1622_; lean_object* v___x_1623_; 
v_val_1622_ = lean_ctor_get(v___x_1621_, 0);
lean_inc(v_val_1622_);
lean_dec_ref_known(v___x_1621_, 1);
v___x_1623_ = l_Lean_Syntax_getTailPos_x3f(v_stx_1617_, v___x_1620_);
if (lean_obj_tag(v___x_1623_) == 1)
{
lean_object* v_text_1624_; lean_object* v_val_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1675_; 
v_text_1624_ = lean_ctor_get(v_a_1618_, 1);
v_val_1625_ = lean_ctor_get(v___x_1623_, 0);
v_isSharedCheck_1675_ = !lean_is_exclusive(v___x_1623_);
if (v_isSharedCheck_1675_ == 0)
{
v___x_1627_ = v___x_1623_;
v_isShared_1628_ = v_isSharedCheck_1675_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_val_1625_);
lean_dec(v___x_1623_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1675_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v_source_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; 
v_source_1629_ = lean_ctor_get(v_text_1624_, 0);
v___x_1630_ = lean_unsigned_to_nat(0u);
v___x_1631_ = lean_string_utf8_byte_size(v_source_1629_);
lean_inc_ref(v_source_1629_);
v___x_1632_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1632_, 0, v_source_1629_);
lean_ctor_set(v___x_1632_, 1, v___x_1630_);
lean_ctor_set(v___x_1632_, 2, v___x_1631_);
v___x_1633_ = l_String_Slice_pos_x3f(v___x_1632_, v_val_1622_);
if (lean_obj_tag(v___x_1633_) == 0)
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1638_; 
lean_dec_ref_known(v___x_1632_, 3);
lean_dec(v_val_1625_);
v___x_1634_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__0));
v___x_1635_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__1));
v___x_1636_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1636_, 0, v_stx_1617_);
lean_ctor_set(v___x_1636_, 1, v___x_1634_);
lean_ctor_set(v___x_1636_, 2, v___x_1635_);
if (v_isShared_1628_ == 0)
{
lean_ctor_set_tag(v___x_1627_, 2);
lean_ctor_set(v___x_1627_, 0, v___x_1636_);
v___x_1638_ = v___x_1627_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1640_; 
v_reuseFailAlloc_1640_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1640_, 0, v___x_1636_);
v___x_1638_ = v_reuseFailAlloc_1640_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
lean_object* v___x_1639_; 
v___x_1639_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1639_, 0, v___x_1638_);
lean_ctor_set(v___x_1639_, 1, v_a_1619_);
return v___x_1639_;
}
}
else
{
lean_object* v_val_1641_; lean_object* v___x_1643_; uint8_t v_isShared_1644_; uint8_t v_isSharedCheck_1674_; 
lean_del_object(v___x_1627_);
v_val_1641_ = lean_ctor_get(v___x_1633_, 0);
v_isSharedCheck_1674_ = !lean_is_exclusive(v___x_1633_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1643_ = v___x_1633_;
v_isShared_1644_ = v_isSharedCheck_1674_;
goto v_resetjp_1642_;
}
else
{
lean_inc(v_val_1641_);
lean_dec(v___x_1633_);
v___x_1643_ = lean_box(0);
v_isShared_1644_ = v_isSharedCheck_1674_;
goto v_resetjp_1642_;
}
v_resetjp_1642_:
{
lean_object* v___x_1645_; 
v___x_1645_ = l_String_Slice_pos_x3f(v___x_1632_, v_val_1625_);
lean_dec_ref_known(v___x_1632_, 3);
if (lean_obj_tag(v___x_1645_) == 0)
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1650_; 
lean_dec(v_val_1641_);
v___x_1646_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__0));
v___x_1647_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__1));
v___x_1648_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1648_, 0, v_stx_1617_);
lean_ctor_set(v___x_1648_, 1, v___x_1646_);
lean_ctor_set(v___x_1648_, 2, v___x_1647_);
if (v_isShared_1644_ == 0)
{
lean_ctor_set_tag(v___x_1643_, 2);
lean_ctor_set(v___x_1643_, 0, v___x_1648_);
v___x_1650_ = v___x_1643_;
goto v_reusejp_1649_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v___x_1648_);
v___x_1650_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1649_;
}
v_reusejp_1649_:
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1651_, 0, v___x_1650_);
lean_ctor_set(v___x_1651_, 1, v_a_1619_);
return v___x_1651_;
}
}
else
{
lean_object* v_val_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; 
lean_del_object(v___x_1643_);
v_val_1653_ = lean_ctor_get(v___x_1645_, 0);
lean_inc(v_val_1653_);
lean_dec_ref_known(v___x_1645_, 1);
v___x_1654_ = lean_string_utf8_extract_fast(v_source_1629_, v_val_1641_, v_val_1653_);
lean_dec(v_val_1653_);
lean_dec(v_val_1641_);
v___x_1655_ = lean_string_utf8_byte_size(v___x_1654_);
lean_inc_ref(v___x_1654_);
v___x_1656_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1656_, 0, v___x_1654_);
lean_ctor_set(v___x_1656_, 1, v___x_1630_);
lean_ctor_set(v___x_1656_, 2, v___x_1655_);
v___x_1657_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_1658_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v___x_1659_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1654_, v___x_1656_, v___x_1655_, v___x_1657_, v___x_1658_);
lean_dec_ref_known(v___x_1656_, 3);
v___x_1660_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1661_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1660_, v___x_1659_);
v___x_1662_ = l_Lean_Fmt_Doc_unindented___override___redArg(v___x_1620_, v___x_1661_);
v___x_1663_ = l_Lean_Fmt_TaggedDoc_taggedNode___redArg(v___x_1662_, v_stx_1617_, v_a_1619_);
lean_dec(v_stx_1617_);
if (lean_obj_tag(v___x_1663_) == 0)
{
if (v_isFallback_1616_ == 0)
{
return v___x_1663_;
}
else
{
lean_object* v_a_1664_; lean_object* v_a_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1673_; 
v_a_1664_ = lean_ctor_get(v___x_1663_, 0);
v_a_1665_ = lean_ctor_get(v___x_1663_, 1);
v_isSharedCheck_1673_ = !lean_is_exclusive(v___x_1663_);
if (v_isSharedCheck_1673_ == 0)
{
v___x_1667_ = v___x_1663_;
v_isShared_1668_ = v_isSharedCheck_1673_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_a_1665_);
lean_inc(v_a_1664_);
lean_dec(v___x_1663_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1673_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v___x_1669_; lean_object* v___x_1671_; 
v___x_1669_ = l_Lean_Fmt_TaggedDoc_mkRawFallback(v_a_1664_);
if (v_isShared_1668_ == 0)
{
lean_ctor_set(v___x_1667_, 0, v___x_1669_);
v___x_1671_ = v___x_1667_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1672_; 
v_reuseFailAlloc_1672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1672_, 0, v___x_1669_);
lean_ctor_set(v_reuseFailAlloc_1672_, 1, v_a_1665_);
v___x_1671_ = v_reuseFailAlloc_1672_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
return v___x_1671_;
}
}
}
}
else
{
return v___x_1663_;
}
}
}
}
}
}
else
{
lean_object* v___x_1676_; lean_object* v___x_1677_; 
lean_dec(v___x_1623_);
lean_dec(v_val_1622_);
v___x_1676_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_1677_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_1676_, v_stx_1617_, v_a_1619_);
lean_dec(v_stx_1617_);
return v___x_1677_;
}
}
else
{
lean_object* v___x_1678_; lean_object* v___x_1679_; 
lean_dec(v___x_1621_);
v___x_1678_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_1679_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_1678_, v_stx_1617_, v_a_1619_);
lean_dec(v_stx_1617_);
return v___x_1679_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawAsInSource___boxed(lean_object* v_isFallback_1680_, lean_object* v_stx_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_){
_start:
{
uint8_t v_isFallback_boxed_1684_; lean_object* v_res_1685_; 
v_isFallback_boxed_1684_ = lean_unbox(v_isFallback_1680_);
v_res_1685_ = l_Lean_Fmt_fmtRawAsInSource(v_isFallback_boxed_1684_, v_stx_1681_, v_a_1682_, v_a_1683_);
lean_dec_ref(v_a_1682_);
return v_res_1685_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0(lean_object* v___x_1686_, lean_object* v___x_1687_, lean_object* v___x_1688_, lean_object* v_inst_1689_, lean_object* v_R_1690_, lean_object* v_a_1691_, lean_object* v_b_1692_){
_start:
{
lean_object* v___x_1693_; 
v___x_1693_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1686_, v___x_1687_, v___x_1688_, v_a_1691_, v_b_1692_);
return v___x_1693_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___boxed(lean_object* v___x_1694_, lean_object* v___x_1695_, lean_object* v___x_1696_, lean_object* v_inst_1697_, lean_object* v_R_1698_, lean_object* v_a_1699_, lean_object* v_b_1700_){
_start:
{
lean_object* v_res_1701_; 
v_res_1701_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0(v___x_1694_, v___x_1695_, v___x_1696_, v_inst_1697_, v_R_1698_, v_a_1699_, v_b_1700_);
lean_dec_ref(v___x_1695_);
return v_res_1701_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(lean_object* v_token_1702_){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v_lines_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; uint8_t v___x_1711_; 
v___x_1703_ = lean_unsigned_to_nat(0u);
v___x_1704_ = lean_string_utf8_byte_size(v_token_1702_);
lean_inc_ref(v_token_1702_);
v___x_1705_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1705_, 0, v_token_1702_);
lean_ctor_set(v___x_1705_, 1, v___x_1703_);
lean_ctor_set(v___x_1705_, 2, v___x_1704_);
v___x_1706_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_1707_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v_lines_1708_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v_token_1702_, v___x_1705_, v___x_1704_, v___x_1706_, v___x_1707_);
lean_dec_ref_known(v___x_1705_, 3);
v___x_1709_ = lean_array_get_size(v_lines_1708_);
v___x_1710_ = lean_unsigned_to_nat(1u);
v___x_1711_ = lean_nat_dec_eq(v___x_1709_, v___x_1710_);
if (v___x_1711_ == 0)
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v___x_1712_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1713_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1712_, v_lines_1708_);
v___x_1714_ = l_Lean_Fmt_Doc_unindented___override___redArg(v___x_1711_, v___x_1713_);
return v___x_1714_;
}
else
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
v___x_1715_ = lean_box(0);
v___x_1716_ = lean_array_get(v___x_1715_, v_lines_1708_, v___x_1703_);
lean_dec_ref(v_lines_1708_);
return v___x_1716_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(size_t v_sz_1717_, size_t v_i_1718_, lean_object* v_bs_1719_){
_start:
{
uint8_t v___x_1720_; 
v___x_1720_ = lean_usize_dec_lt(v_i_1718_, v_sz_1717_);
if (v___x_1720_ == 0)
{
return v_bs_1719_;
}
else
{
lean_object* v_v_1721_; lean_object* v___x_1722_; lean_object* v_bs_x27_1723_; lean_object* v___x_1724_; size_t v___x_1725_; size_t v___x_1726_; lean_object* v___x_1727_; 
v_v_1721_ = lean_array_uget(v_bs_1719_, v_i_1718_);
v___x_1722_ = lean_unsigned_to_nat(0u);
v_bs_x27_1723_ = lean_array_uset(v_bs_1719_, v_i_1718_, v___x_1722_);
v___x_1724_ = l_Lean_Fmt_Doc_text___override___redArg(v_v_1721_);
v___x_1725_ = ((size_t)1ULL);
v___x_1726_ = lean_usize_add(v_i_1718_, v___x_1725_);
v___x_1727_ = lean_array_uset(v_bs_x27_1723_, v_i_1718_, v___x_1724_);
v_i_1718_ = v___x_1726_;
v_bs_1719_ = v___x_1727_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2___boxed(lean_object* v_sz_1729_, lean_object* v_i_1730_, lean_object* v_bs_1731_){
_start:
{
size_t v_sz_boxed_1732_; size_t v_i_boxed_1733_; lean_object* v_res_1734_; 
v_sz_boxed_1732_ = lean_unbox_usize(v_sz_1729_);
lean_dec(v_sz_1729_);
v_i_boxed_1733_ = lean_unbox_usize(v_i_1730_);
lean_dec(v_i_1730_);
v_res_1734_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_boxed_1732_, v_i_boxed_1733_, v_bs_1731_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(lean_object* v_ctx_1735_, size_t v_sz_1736_, size_t v_i_1737_, lean_object* v_bs_1738_){
_start:
{
uint8_t v___x_1739_; 
v___x_1739_ = lean_usize_dec_lt(v_i_1737_, v_sz_1736_);
if (v___x_1739_ == 0)
{
lean_dec_ref(v_ctx_1735_);
return v_bs_1738_;
}
else
{
lean_object* v_v_1740_; lean_object* v_str_1741_; lean_object* v_startPos_1742_; lean_object* v_stopPos_1743_; lean_object* v_anchorColumnPos_1744_; lean_object* v___x_1745_; lean_object* v_bs_x27_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; size_t v___x_1749_; size_t v___x_1750_; lean_object* v___x_1751_; 
v_v_1740_ = lean_array_uget_borrowed(v_bs_1738_, v_i_1737_);
v_str_1741_ = lean_ctor_get(v_v_1740_, 0);
lean_inc_ref(v_str_1741_);
v_startPos_1742_ = lean_ctor_get(v_v_1740_, 1);
lean_inc(v_startPos_1742_);
v_stopPos_1743_ = lean_ctor_get(v_v_1740_, 2);
lean_inc(v_stopPos_1743_);
v_anchorColumnPos_1744_ = lean_ctor_get(v_ctx_1735_, 0);
v___x_1745_ = lean_unsigned_to_nat(0u);
v_bs_x27_1746_ = lean_array_uset(v_bs_1738_, v_i_1737_, v___x_1745_);
v___x_1747_ = lean_string_utf8_extract(v_str_1741_, v_startPos_1742_, v_stopPos_1743_);
lean_dec(v_stopPos_1743_);
lean_dec(v_startPos_1742_);
lean_dec_ref(v_str_1741_);
lean_inc(v_anchorColumnPos_1744_);
v___x_1748_ = l___private_Lean_Fmt_FmtM_Basic_0__String_deindent(v___x_1747_, v_anchorColumnPos_1744_);
v___x_1749_ = ((size_t)1ULL);
v___x_1750_ = lean_usize_add(v_i_1737_, v___x_1749_);
v___x_1751_ = lean_array_uset(v_bs_x27_1746_, v_i_1737_, v___x_1748_);
v_i_1737_ = v___x_1750_;
v_bs_1738_ = v___x_1751_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1___boxed(lean_object* v_ctx_1753_, lean_object* v_sz_1754_, lean_object* v_i_1755_, lean_object* v_bs_1756_){
_start:
{
size_t v_sz_boxed_1757_; size_t v_i_boxed_1758_; lean_object* v_res_1759_; 
v_sz_boxed_1757_ = lean_unbox_usize(v_sz_1754_);
lean_dec(v_sz_1754_);
v_i_boxed_1758_ = lean_unbox_usize(v_i_1755_);
lean_dec(v_i_1755_);
v_res_1759_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1753_, v_sz_boxed_1757_, v_i_boxed_1758_, v_bs_1756_);
return v_res_1759_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(lean_object* v_a_1760_, lean_object* v_b_1761_){
_start:
{
lean_object* v_array_1762_; lean_object* v_start_1763_; lean_object* v_stop_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1777_; 
v_array_1762_ = lean_ctor_get(v_a_1760_, 0);
v_start_1763_ = lean_ctor_get(v_a_1760_, 1);
v_stop_1764_ = lean_ctor_get(v_a_1760_, 2);
v_isSharedCheck_1777_ = !lean_is_exclusive(v_a_1760_);
if (v_isSharedCheck_1777_ == 0)
{
v___x_1766_ = v_a_1760_;
v_isShared_1767_ = v_isSharedCheck_1777_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_stop_1764_);
lean_inc(v_start_1763_);
lean_inc(v_array_1762_);
lean_dec(v_a_1760_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1777_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
uint8_t v___x_1768_; 
v___x_1768_ = lean_nat_dec_lt(v_start_1763_, v_stop_1764_);
if (v___x_1768_ == 0)
{
lean_del_object(v___x_1766_);
lean_dec(v_stop_1764_);
lean_dec(v_start_1763_);
lean_dec_ref(v_array_1762_);
return v_b_1761_;
}
else
{
lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1772_; 
v___x_1769_ = lean_unsigned_to_nat(1u);
v___x_1770_ = lean_nat_add(v_start_1763_, v___x_1769_);
lean_inc_ref(v_array_1762_);
if (v_isShared_1767_ == 0)
{
lean_ctor_set(v___x_1766_, 1, v___x_1770_);
v___x_1772_ = v___x_1766_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1776_; 
v_reuseFailAlloc_1776_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1776_, 0, v_array_1762_);
lean_ctor_set(v_reuseFailAlloc_1776_, 1, v___x_1770_);
lean_ctor_set(v_reuseFailAlloc_1776_, 2, v_stop_1764_);
v___x_1772_ = v_reuseFailAlloc_1776_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
lean_object* v___x_1773_; lean_object* v___x_1774_; 
v___x_1773_ = lean_array_fget(v_array_1762_, v_start_1763_);
lean_dec(v_start_1763_);
lean_dec_ref(v_array_1762_);
v___x_1774_ = lean_array_push(v_b_1761_, v___x_1773_);
v_a_1760_ = v___x_1772_;
v_b_1761_ = v___x_1774_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg(lean_object* v_ctx_1782_, lean_object* v_trailing_1783_, lean_object* v_a_1784_){
_start:
{
lean_object* v_lastTokenTailPos_1785_; lean_object* v_startPos_1786_; uint8_t v___x_1787_; 
v_lastTokenTailPos_1785_ = lean_ctor_get(v_ctx_1782_, 2);
v_startPos_1786_ = lean_ctor_get(v_trailing_1783_, 1);
v___x_1787_ = lean_nat_dec_le(v_lastTokenTailPos_1785_, v_startPos_1786_);
if (v___x_1787_ == 0)
{
lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v_lines_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v_str_1794_; lean_object* v_startPos_1795_; lean_object* v_stopPos_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; size_t v_sz_1805_; size_t v___x_1806_; lean_object* v___x_1807_; lean_object* v_newLines_1808_; size_t v_sz_1809_; lean_object* v_formatted_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; 
v___x_1788_ = l_instInhabitedRaw__1;
v___x_1789_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
lean_inc_ref(v_trailing_1783_);
v___x_1790_ = l_Substring_Raw_splitOn(v_trailing_1783_, v___x_1789_);
v_lines_1791_ = lean_array_mk(v___x_1790_);
v___x_1792_ = lean_unsigned_to_nat(0u);
v___x_1793_ = lean_array_get_borrowed(v___x_1788_, v_lines_1791_, v___x_1792_);
v_str_1794_ = lean_ctor_get(v___x_1793_, 0);
v_startPos_1795_ = lean_ctor_get(v___x_1793_, 1);
v_stopPos_1796_ = lean_ctor_get(v___x_1793_, 2);
v___x_1797_ = lean_string_utf8_extract(v_str_1794_, v_startPos_1795_, v_stopPos_1796_);
v___x_1798_ = lean_unsigned_to_nat(1u);
v___x_1799_ = lean_mk_empty_array_with_capacity(v___x_1798_);
lean_inc_ref(v___x_1799_);
v___x_1800_ = lean_array_push(v___x_1799_, v___x_1797_);
v___x_1801_ = lean_array_get_size(v_lines_1791_);
v___x_1802_ = l_Array_toSubarray___redArg(v_lines_1791_, v___x_1798_, v___x_1801_);
v___x_1803_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__0));
v___x_1804_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(v___x_1802_, v___x_1803_);
v_sz_1805_ = lean_array_size(v___x_1804_);
v___x_1806_ = ((size_t)0ULL);
v___x_1807_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1782_, v_sz_1805_, v___x_1806_, v___x_1804_);
v_newLines_1808_ = l_Array_append___redArg(v___x_1800_, v___x_1807_);
lean_dec_ref(v___x_1807_);
v_sz_1809_ = lean_array_size(v_newLines_1808_);
v_formatted_1810_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_1809_, v___x_1806_, v_newLines_1808_);
v___x_1811_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1812_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1811_, v_formatted_1810_);
v___x_1813_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1812_);
v___x_1814_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(v_trailing_1783_);
lean_dec_ref(v_trailing_1783_);
v___x_1815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1815_, 0, v___x_1814_);
v___x_1816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1813_);
lean_ctor_set(v___x_1816_, 1, v___x_1815_);
v___x_1817_ = lean_array_push(v___x_1799_, v___x_1816_);
v___x_1818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1818_, 0, v___x_1817_);
lean_ctor_set(v___x_1818_, 1, v_a_1784_);
return v___x_1818_;
}
else
{
lean_object* v___x_1819_; lean_object* v___x_1820_; 
lean_dec_ref(v_trailing_1783_);
lean_dec_ref(v_ctx_1782_);
v___x_1819_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1));
v___x_1820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1820_, 0, v___x_1819_);
lean_ctor_set(v___x_1820_, 1, v_a_1784_);
return v___x_1820_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing(lean_object* v_ctx_1821_, lean_object* v___trailingTk_1822_, lean_object* v_trailing_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_){
_start:
{
lean_object* v___x_1826_; 
v___x_1826_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg(v_ctx_1821_, v_trailing_1823_, v_a_1825_);
return v___x_1826_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___boxed(lean_object* v_ctx_1827_, lean_object* v___trailingTk_1828_, lean_object* v_trailing_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing(v_ctx_1827_, v___trailingTk_1828_, v_trailing_1829_, v_a_1830_, v_a_1831_);
lean_dec_ref(v_a_1830_);
lean_dec(v___trailingTk_1828_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0(lean_object* v_inst_1833_, lean_object* v_R_1834_, lean_object* v_a_1835_, lean_object* v_b_1836_){
_start:
{
lean_object* v___x_1837_; 
v___x_1837_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(v_a_1835_, v_b_1836_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___redArg(lean_object* v_ctx_1838_, lean_object* v_leading_1839_, lean_object* v_a_1840_){
_start:
{
lean_object* v_stopPos_1841_; lean_object* v_firstTokenPos_1842_; uint8_t v___x_1843_; 
v_stopPos_1841_ = lean_ctor_get(v_leading_1839_, 2);
v_firstTokenPos_1842_ = lean_ctor_get(v_ctx_1838_, 1);
v___x_1843_ = lean_nat_dec_le(v_stopPos_1841_, v_firstTokenPos_1842_);
if (v___x_1843_ == 0)
{
lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v_lines_1846_; size_t v_sz_1847_; size_t v___x_1848_; lean_object* v_newLines_1849_; size_t v_sz_1850_; lean_object* v_formatted_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
v___x_1844_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
lean_inc_ref(v_leading_1839_);
v___x_1845_ = l_Substring_Raw_splitOn(v_leading_1839_, v___x_1844_);
v_lines_1846_ = lean_array_mk(v___x_1845_);
v_sz_1847_ = lean_array_size(v_lines_1846_);
v___x_1848_ = ((size_t)0ULL);
v_newLines_1849_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1838_, v_sz_1847_, v___x_1848_, v_lines_1846_);
v_sz_1850_ = lean_array_size(v_newLines_1849_);
v_formatted_1851_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_1850_, v___x_1848_, v_newLines_1849_);
v___x_1852_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1853_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1852_, v_formatted_1851_);
v___x_1854_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1853_);
v___x_1855_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(v_leading_1839_);
lean_dec_ref(v_leading_1839_);
v___x_1856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1855_);
v___x_1857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1854_);
lean_ctor_set(v___x_1857_, 1, v___x_1856_);
v___x_1858_ = lean_unsigned_to_nat(1u);
v___x_1859_ = lean_mk_empty_array_with_capacity(v___x_1858_);
v___x_1860_ = lean_array_push(v___x_1859_, v___x_1857_);
v___x_1861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1860_);
lean_ctor_set(v___x_1861_, 1, v_a_1840_);
return v___x_1861_;
}
else
{
lean_object* v___x_1862_; lean_object* v___x_1863_; 
lean_dec_ref(v_leading_1839_);
lean_dec_ref(v_ctx_1838_);
v___x_1862_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1));
v___x_1863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1863_, 0, v___x_1862_);
lean_ctor_set(v___x_1863_, 1, v_a_1840_);
return v___x_1863_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading(lean_object* v_ctx_1864_, lean_object* v___leadingTk_1865_, lean_object* v_leading_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_){
_start:
{
lean_object* v___x_1869_; 
v___x_1869_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___redArg(v_ctx_1864_, v_leading_1866_, v_a_1868_);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___boxed(lean_object* v_ctx_1870_, lean_object* v___leadingTk_1871_, lean_object* v_leading_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_){
_start:
{
lean_object* v_res_1875_; 
v_res_1875_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading(v_ctx_1870_, v___leadingTk_1871_, v_leading_1872_, v_a_1873_, v_a_1874_);
lean_dec_ref(v_a_1873_);
lean_dec(v___leadingTk_1871_);
return v_res_1875_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(lean_object* v_stx_1876_, lean_object* v_token_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_){
_start:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; 
lean_inc_ref(v_a_1878_);
v___x_1881_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___boxed), 5, 1);
lean_closure_set(v___x_1881_, 0, v_a_1878_);
lean_inc(v_stx_1876_);
v___x_1882_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_1876_, v___x_1881_, v_a_1879_, v_a_1880_);
if (lean_obj_tag(v___x_1882_) == 0)
{
lean_object* v_a_1883_; lean_object* v_a_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v_a_1883_ = lean_ctor_get(v___x_1882_, 0);
lean_inc(v_a_1883_);
v_a_1884_ = lean_ctor_get(v___x_1882_, 1);
lean_inc(v_a_1884_);
lean_dec_ref_known(v___x_1882_, 2);
lean_inc_ref(v_a_1878_);
v___x_1885_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___boxed), 5, 1);
lean_closure_set(v___x_1885_, 0, v_a_1878_);
lean_inc(v_stx_1876_);
v___x_1886_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_1876_, v___x_1885_, v_a_1879_, v_a_1884_);
if (lean_obj_tag(v___x_1886_) == 0)
{
lean_object* v_a_1887_; lean_object* v_a_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; 
v_a_1887_ = lean_ctor_get(v___x_1886_, 0);
lean_inc(v_a_1887_);
v_a_1888_ = lean_ctor_get(v___x_1886_, 1);
lean_inc(v_a_1888_);
lean_dec_ref_known(v___x_1886_, 2);
v___x_1889_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(v_token_1877_);
v___x_1890_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_1889_, v_stx_1876_, v_a_1888_);
lean_dec(v_stx_1876_);
if (lean_obj_tag(v___x_1890_) == 0)
{
lean_object* v_a_1891_; lean_object* v_a_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1933_; 
v_a_1891_ = lean_ctor_get(v___x_1890_, 0);
v_a_1892_ = lean_ctor_get(v___x_1890_, 1);
v_isSharedCheck_1933_ = !lean_is_exclusive(v___x_1890_);
if (v_isSharedCheck_1933_ == 0)
{
v___x_1894_ = v___x_1890_;
v_isShared_1895_ = v_isSharedCheck_1933_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_a_1892_);
lean_inc(v_a_1891_);
lean_dec(v___x_1890_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1933_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___y_1897_; uint8_t v___x_1923_; 
v___x_1923_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1883_);
if (v___x_1923_ == 0)
{
uint8_t v___x_1924_; 
v___x_1924_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1891_);
if (v___x_1924_ == 0)
{
lean_object* v_doc_1925_; lean_object* v_doc_1926_; uint8_t v___x_1927_; 
v_doc_1925_ = lean_ctor_get(v_a_1883_, 0);
lean_inc(v_doc_1925_);
lean_dec(v_a_1883_);
v_doc_1926_ = lean_ctor_get(v_a_1891_, 0);
lean_inc(v_doc_1926_);
lean_dec(v_a_1891_);
v___x_1927_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1925_);
if (v___x_1927_ == 0)
{
uint8_t v___x_1928_; 
v___x_1928_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1926_);
if (v___x_1928_ == 0)
{
lean_object* v___x_1929_; lean_object* v___x_1930_; 
v___x_1929_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1925_, v_doc_1926_);
v___x_1930_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1929_);
v___y_1897_ = v___x_1930_;
goto v___jp_1896_;
}
else
{
lean_object* v___x_1931_; 
lean_dec(v_doc_1926_);
v___x_1931_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1925_);
v___y_1897_ = v___x_1931_;
goto v___jp_1896_;
}
}
else
{
lean_object* v___x_1932_; 
lean_dec(v_doc_1925_);
v___x_1932_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1926_);
v___y_1897_ = v___x_1932_;
goto v___jp_1896_;
}
}
else
{
lean_dec(v_a_1891_);
v___y_1897_ = v_a_1883_;
goto v___jp_1896_;
}
}
else
{
lean_dec(v_a_1883_);
v___y_1897_ = v_a_1891_;
goto v___jp_1896_;
}
v___jp_1896_:
{
uint8_t v___x_1898_; 
v___x_1898_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_1897_);
if (v___x_1898_ == 0)
{
uint8_t v___x_1899_; 
v___x_1899_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1887_);
if (v___x_1899_ == 0)
{
lean_object* v_doc_1900_; lean_object* v_doc_1901_; uint8_t v___x_1902_; 
v_doc_1900_ = lean_ctor_get(v___y_1897_, 0);
lean_inc(v_doc_1900_);
lean_dec_ref(v___y_1897_);
v_doc_1901_ = lean_ctor_get(v_a_1887_, 0);
lean_inc(v_doc_1901_);
lean_dec(v_a_1887_);
v___x_1902_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1900_);
if (v___x_1902_ == 0)
{
uint8_t v___x_1903_; 
v___x_1903_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1901_);
if (v___x_1903_ == 0)
{
lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1907_; 
v___x_1904_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1900_, v_doc_1901_);
v___x_1905_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1904_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v___x_1905_);
v___x_1907_ = v___x_1894_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v___x_1905_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_a_1892_);
v___x_1907_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
return v___x_1907_;
}
}
else
{
lean_object* v___x_1909_; lean_object* v___x_1911_; 
lean_dec(v_doc_1901_);
v___x_1909_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1900_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v___x_1909_);
v___x_1911_ = v___x_1894_;
goto v_reusejp_1910_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v___x_1909_);
lean_ctor_set(v_reuseFailAlloc_1912_, 1, v_a_1892_);
v___x_1911_ = v_reuseFailAlloc_1912_;
goto v_reusejp_1910_;
}
v_reusejp_1910_:
{
return v___x_1911_;
}
}
}
else
{
lean_object* v___x_1913_; lean_object* v___x_1915_; 
lean_dec(v_doc_1900_);
v___x_1913_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1901_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v___x_1913_);
v___x_1915_ = v___x_1894_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1916_; 
v_reuseFailAlloc_1916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1916_, 0, v___x_1913_);
lean_ctor_set(v_reuseFailAlloc_1916_, 1, v_a_1892_);
v___x_1915_ = v_reuseFailAlloc_1916_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
return v___x_1915_;
}
}
}
else
{
lean_object* v___x_1918_; 
lean_dec(v_a_1887_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v___y_1897_);
v___x_1918_ = v___x_1894_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v___y_1897_);
lean_ctor_set(v_reuseFailAlloc_1919_, 1, v_a_1892_);
v___x_1918_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
return v___x_1918_;
}
}
}
else
{
lean_object* v___x_1921_; 
lean_dec_ref(v___y_1897_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 0, v_a_1887_);
v___x_1921_ = v___x_1894_;
goto v_reusejp_1920_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_a_1887_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v_a_1892_);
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
else
{
lean_dec(v_a_1887_);
lean_dec(v_a_1883_);
return v___x_1890_;
}
}
else
{
lean_dec(v_a_1883_);
lean_dec_ref(v_token_1877_);
lean_dec(v_stx_1876_);
return v___x_1886_;
}
}
else
{
lean_dec_ref(v_token_1877_);
lean_dec(v_stx_1876_);
return v___x_1882_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken___boxed(lean_object* v_stx_1934_, lean_object* v_token_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_){
_start:
{
lean_object* v_res_1939_; 
v_res_1939_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1934_, v_token_1935_, v_a_1936_, v_a_1937_, v_a_1938_);
lean_dec_ref(v_a_1937_);
lean_dec_ref(v_a_1936_);
return v_res_1939_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(lean_object* v_stx_1943_, uint8_t v_isRoot_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_){
_start:
{
switch(lean_obj_tag(v_stx_1943_))
{
case 0:
{
lean_object* v___x_1948_; lean_object* v___x_1949_; 
v___x_1948_ = l_Lean_Fmt_TaggedDoc_failure;
v___x_1949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1949_, 0, v___x_1948_);
lean_ctor_set(v___x_1949_, 1, v_a_1947_);
return v___x_1949_;
}
case 1:
{
lean_object* v_kind_1950_; lean_object* v_args_1951_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v___x_1999_; uint8_t v___x_2000_; 
v_kind_1950_ = lean_ctor_get(v_stx_1943_, 1);
v_args_1951_ = lean_ctor_get(v_stx_1943_, 2);
v___x_1999_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_2000_ = lean_name_eq(v_kind_1950_, v___x_1999_);
if (v___x_2000_ == 0)
{
v___y_1953_ = v_a_1945_;
v___y_1954_ = v_a_1946_;
v___y_1955_ = v_a_1947_;
goto v___jp_1952_;
}
else
{
lean_object* v___x_2001_; lean_object* v___x_2002_; uint8_t v___x_2003_; 
v___x_2001_ = lean_unsigned_to_nat(0u);
v___x_2002_ = lean_array_get_size(v_args_1951_);
v___x_2003_ = lean_nat_dec_lt(v___x_2001_, v___x_2002_);
if (v___x_2003_ == 0)
{
v___y_1953_ = v_a_1945_;
v___y_1954_ = v_a_1946_;
v___y_1955_ = v_a_1947_;
goto v___jp_1952_;
}
else
{
lean_object* v___x_2004_; 
lean_inc_ref(v_args_1951_);
lean_dec_ref_known(v_stx_1943_, 3);
v___x_2004_ = lean_array_fget(v_args_1951_, v___x_2001_);
lean_dec_ref(v_args_1951_);
v_stx_1943_ = v___x_2004_;
goto _start;
}
}
v___jp_1952_:
{
size_t v_sz_1956_; size_t v___x_1957_; lean_object* v___x_1958_; 
v_sz_1956_ = lean_array_size(v_args_1951_);
v___x_1957_ = ((size_t)0ULL);
lean_inc_ref(v_args_1951_);
v___x_1958_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(v_sz_1956_, v___x_1957_, v_args_1951_, v___y_1953_, v___y_1954_, v___y_1955_);
if (lean_obj_tag(v___x_1958_) == 0)
{
lean_object* v_a_1959_; lean_object* v_a_1960_; lean_object* v___x_1962_; uint8_t v_isShared_1963_; uint8_t v_isSharedCheck_1989_; 
v_a_1959_ = lean_ctor_get(v___x_1958_, 0);
v_a_1960_ = lean_ctor_get(v___x_1958_, 1);
v_isSharedCheck_1989_ = !lean_is_exclusive(v___x_1958_);
if (v_isSharedCheck_1989_ == 0)
{
v___x_1962_ = v___x_1958_;
v_isShared_1963_ = v_isSharedCheck_1989_;
goto v_resetjp_1961_;
}
else
{
lean_inc(v_a_1960_);
lean_inc(v_a_1959_);
lean_dec(v___x_1958_);
v___x_1962_ = lean_box(0);
v_isShared_1963_ = v_isSharedCheck_1989_;
goto v_resetjp_1961_;
}
v_resetjp_1961_:
{
lean_object* v___x_1964_; 
v___x_1964_ = l_Lean_Fmt_TaggedDoc_join(v_a_1959_);
if (v_isRoot_1944_ == 0)
{
lean_object* v_doc_1965_; lean_object* v_metaData_1966_; lean_object* v___x_1967_; 
lean_del_object(v___x_1962_);
v_doc_1965_ = lean_ctor_get(v___x_1964_, 0);
lean_inc(v_doc_1965_);
v_metaData_1966_ = lean_ctor_get(v___x_1964_, 1);
lean_inc(v_metaData_1966_);
lean_dec_ref(v___x_1964_);
v___x_1967_ = l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(v_doc_1965_, v_stx_1943_, v_a_1960_);
lean_dec_ref_known(v_stx_1943_, 3);
if (lean_obj_tag(v___x_1967_) == 0)
{
lean_object* v_a_1968_; lean_object* v_a_1969_; lean_object* v___x_1971_; uint8_t v_isShared_1972_; uint8_t v_isSharedCheck_1985_; 
v_a_1968_ = lean_ctor_get(v___x_1967_, 0);
v_a_1969_ = lean_ctor_get(v___x_1967_, 1);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1967_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1971_ = v___x_1967_;
v_isShared_1972_ = v_isSharedCheck_1985_;
goto v_resetjp_1970_;
}
else
{
lean_inc(v_a_1969_);
lean_inc(v_a_1968_);
lean_dec(v___x_1967_);
v___x_1971_ = lean_box(0);
v_isShared_1972_ = v_isSharedCheck_1985_;
goto v_resetjp_1970_;
}
v_resetjp_1970_:
{
lean_object* v_doc_1973_; lean_object* v___x_1975_; uint8_t v_isShared_1976_; uint8_t v_isSharedCheck_1983_; 
v_doc_1973_ = lean_ctor_get(v_a_1968_, 0);
v_isSharedCheck_1983_ = !lean_is_exclusive(v_a_1968_);
if (v_isSharedCheck_1983_ == 0)
{
lean_object* v_unused_1984_; 
v_unused_1984_ = lean_ctor_get(v_a_1968_, 1);
lean_dec(v_unused_1984_);
v___x_1975_ = v_a_1968_;
v_isShared_1976_ = v_isSharedCheck_1983_;
goto v_resetjp_1974_;
}
else
{
lean_inc(v_doc_1973_);
lean_dec(v_a_1968_);
v___x_1975_ = lean_box(0);
v_isShared_1976_ = v_isSharedCheck_1983_;
goto v_resetjp_1974_;
}
v_resetjp_1974_:
{
lean_object* v___x_1978_; 
if (v_isShared_1976_ == 0)
{
lean_ctor_set(v___x_1975_, 1, v_metaData_1966_);
v___x_1978_ = v___x_1975_;
goto v_reusejp_1977_;
}
else
{
lean_object* v_reuseFailAlloc_1982_; 
v_reuseFailAlloc_1982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1982_, 0, v_doc_1973_);
lean_ctor_set(v_reuseFailAlloc_1982_, 1, v_metaData_1966_);
v___x_1978_ = v_reuseFailAlloc_1982_;
goto v_reusejp_1977_;
}
v_reusejp_1977_:
{
lean_object* v___x_1980_; 
if (v_isShared_1972_ == 0)
{
lean_ctor_set(v___x_1971_, 0, v___x_1978_);
v___x_1980_ = v___x_1971_;
goto v_reusejp_1979_;
}
else
{
lean_object* v_reuseFailAlloc_1981_; 
v_reuseFailAlloc_1981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1981_, 0, v___x_1978_);
lean_ctor_set(v_reuseFailAlloc_1981_, 1, v_a_1969_);
v___x_1980_ = v_reuseFailAlloc_1981_;
goto v_reusejp_1979_;
}
v_reusejp_1979_:
{
return v___x_1980_;
}
}
}
}
}
else
{
lean_dec(v_metaData_1966_);
return v___x_1967_;
}
}
else
{
lean_object* v___x_1987_; 
lean_dec_ref_known(v_stx_1943_, 3);
if (v_isShared_1963_ == 0)
{
lean_ctor_set(v___x_1962_, 0, v___x_1964_);
v___x_1987_ = v___x_1962_;
goto v_reusejp_1986_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v___x_1964_);
lean_ctor_set(v_reuseFailAlloc_1988_, 1, v_a_1960_);
v___x_1987_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1986_;
}
v_reusejp_1986_:
{
return v___x_1987_;
}
}
}
}
else
{
lean_object* v_a_1990_; lean_object* v_a_1991_; lean_object* v___x_1993_; uint8_t v_isShared_1994_; uint8_t v_isSharedCheck_1998_; 
lean_dec_ref_known(v_stx_1943_, 3);
v_a_1990_ = lean_ctor_get(v___x_1958_, 0);
v_a_1991_ = lean_ctor_get(v___x_1958_, 1);
v_isSharedCheck_1998_ = !lean_is_exclusive(v___x_1958_);
if (v_isSharedCheck_1998_ == 0)
{
v___x_1993_ = v___x_1958_;
v_isShared_1994_ = v_isSharedCheck_1998_;
goto v_resetjp_1992_;
}
else
{
lean_inc(v_a_1991_);
lean_inc(v_a_1990_);
lean_dec(v___x_1958_);
v___x_1993_ = lean_box(0);
v_isShared_1994_ = v_isSharedCheck_1998_;
goto v_resetjp_1992_;
}
v_resetjp_1992_:
{
lean_object* v___x_1996_; 
if (v_isShared_1994_ == 0)
{
v___x_1996_ = v___x_1993_;
goto v_reusejp_1995_;
}
else
{
lean_object* v_reuseFailAlloc_1997_; 
v_reuseFailAlloc_1997_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1997_, 0, v_a_1990_);
lean_ctor_set(v_reuseFailAlloc_1997_, 1, v_a_1991_);
v___x_1996_ = v_reuseFailAlloc_1997_;
goto v_reusejp_1995_;
}
v_reusejp_1995_:
{
return v___x_1996_;
}
}
}
}
}
case 2:
{
lean_object* v_val_2006_; lean_object* v___x_2007_; 
v_val_2006_ = lean_ctor_get(v_stx_1943_, 1);
lean_inc_ref(v_val_2006_);
v___x_2007_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1943_, v_val_2006_, v_a_1945_, v_a_1946_, v_a_1947_);
return v___x_2007_;
}
default: 
{
lean_object* v_rawVal_2008_; lean_object* v_str_2009_; lean_object* v_startPos_2010_; lean_object* v_stopPos_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; 
v_rawVal_2008_ = lean_ctor_get(v_stx_1943_, 1);
v_str_2009_ = lean_ctor_get(v_rawVal_2008_, 0);
v_startPos_2010_ = lean_ctor_get(v_rawVal_2008_, 1);
v_stopPos_2011_ = lean_ctor_get(v_rawVal_2008_, 2);
v___x_2012_ = lean_string_utf8_extract(v_str_2009_, v_startPos_2010_, v_stopPos_2011_);
v___x_2013_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1943_, v___x_2012_, v_a_1945_, v_a_1946_, v_a_1947_);
return v___x_2013_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(size_t v_sz_2014_, size_t v_i_2015_, lean_object* v_bs_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
uint8_t v___x_2020_; 
v___x_2020_ = lean_usize_dec_lt(v_i_2015_, v_sz_2014_);
if (v___x_2020_ == 0)
{
lean_object* v___x_2021_; 
v___x_2021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2021_, 0, v_bs_2016_);
lean_ctor_set(v___x_2021_, 1, v___y_2019_);
return v___x_2021_;
}
else
{
lean_object* v_v_2022_; uint8_t v___x_2023_; lean_object* v___x_2024_; 
v_v_2022_ = lean_array_uget_borrowed(v_bs_2016_, v_i_2015_);
v___x_2023_ = 0;
lean_inc(v_v_2022_);
v___x_2024_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_v_2022_, v___x_2023_, v___y_2017_, v___y_2018_, v___y_2019_);
if (lean_obj_tag(v___x_2024_) == 0)
{
lean_object* v_a_2025_; lean_object* v_a_2026_; lean_object* v___x_2027_; lean_object* v_bs_x27_2028_; size_t v___x_2029_; size_t v___x_2030_; lean_object* v___x_2031_; 
v_a_2025_ = lean_ctor_get(v___x_2024_, 0);
lean_inc(v_a_2025_);
v_a_2026_ = lean_ctor_get(v___x_2024_, 1);
lean_inc(v_a_2026_);
lean_dec_ref_known(v___x_2024_, 2);
v___x_2027_ = lean_unsigned_to_nat(0u);
v_bs_x27_2028_ = lean_array_uset(v_bs_2016_, v_i_2015_, v___x_2027_);
v___x_2029_ = ((size_t)1ULL);
v___x_2030_ = lean_usize_add(v_i_2015_, v___x_2029_);
v___x_2031_ = lean_array_uset(v_bs_x27_2028_, v_i_2015_, v_a_2025_);
v_i_2015_ = v___x_2030_;
v_bs_2016_ = v___x_2031_;
v___y_2019_ = v_a_2026_;
goto _start;
}
else
{
lean_object* v_a_2033_; lean_object* v_a_2034_; lean_object* v___x_2036_; uint8_t v_isShared_2037_; uint8_t v_isSharedCheck_2041_; 
lean_dec_ref(v_bs_2016_);
v_a_2033_ = lean_ctor_get(v___x_2024_, 0);
v_a_2034_ = lean_ctor_get(v___x_2024_, 1);
v_isSharedCheck_2041_ = !lean_is_exclusive(v___x_2024_);
if (v_isSharedCheck_2041_ == 0)
{
v___x_2036_ = v___x_2024_;
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
else
{
lean_inc(v_a_2034_);
lean_inc(v_a_2033_);
lean_dec(v___x_2024_);
v___x_2036_ = lean_box(0);
v_isShared_2037_ = v_isSharedCheck_2041_;
goto v_resetjp_2035_;
}
v_resetjp_2035_:
{
lean_object* v___x_2039_; 
if (v_isShared_2037_ == 0)
{
v___x_2039_ = v___x_2036_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2040_; 
v_reuseFailAlloc_2040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2040_, 0, v_a_2033_);
lean_ctor_set(v_reuseFailAlloc_2040_, 1, v_a_2034_);
v___x_2039_ = v_reuseFailAlloc_2040_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
return v___x_2039_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0___boxed(lean_object* v_sz_2042_, lean_object* v_i_2043_, lean_object* v_bs_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_){
_start:
{
size_t v_sz_boxed_2048_; size_t v_i_boxed_2049_; lean_object* v_res_2050_; 
v_sz_boxed_2048_ = lean_unbox_usize(v_sz_2042_);
lean_dec(v_sz_2042_);
v_i_boxed_2049_ = lean_unbox_usize(v_i_2043_);
lean_dec(v_i_2043_);
v_res_2050_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(v_sz_boxed_2048_, v_i_boxed_2049_, v_bs_2044_, v___y_2045_, v___y_2046_, v___y_2047_);
lean_dec_ref(v___y_2046_);
lean_dec_ref(v___y_2045_);
return v_res_2050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___boxed(lean_object* v_stx_2051_, lean_object* v_isRoot_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_){
_start:
{
uint8_t v_isRoot_boxed_2056_; lean_object* v_res_2057_; 
v_isRoot_boxed_2056_ = lean_unbox(v_isRoot_2052_);
v_res_2057_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_stx_2051_, v_isRoot_boxed_2056_, v_a_2053_, v_a_2054_, v_a_2055_);
lean_dec_ref(v_a_2054_);
lean_dec_ref(v_a_2053_);
return v_res_2057_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(lean_object* v_stx_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_){
_start:
{
uint8_t v___x_2061_; lean_object* v___x_2062_; 
v___x_2061_ = 0;
v___x_2062_ = l_Lean_Syntax_getPos_x3f(v_stx_2058_, v___x_2061_);
if (lean_obj_tag(v___x_2062_) == 1)
{
lean_object* v_val_2063_; lean_object* v___x_2064_; 
v_val_2063_ = lean_ctor_get(v___x_2062_, 0);
lean_inc(v_val_2063_);
lean_dec_ref_known(v___x_2062_, 1);
v___x_2064_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2058_, v___x_2061_);
if (lean_obj_tag(v___x_2064_) == 1)
{
lean_object* v_val_2065_; lean_object* v___x_2066_; 
v_val_2065_ = lean_ctor_get(v___x_2064_, 0);
lean_inc(v_val_2065_);
lean_dec_ref_known(v___x_2064_, 1);
v___x_2066_ = l_Lean_Fmt_getLineInfos(v_val_2063_, v_val_2065_, v_a_2059_, v_a_2060_);
if (lean_obj_tag(v___x_2066_) == 0)
{
lean_object* v_a_2067_; lean_object* v_a_2068_; lean_object* v___x_2070_; uint8_t v_isShared_2071_; uint8_t v_isSharedCheck_2079_; 
v_a_2067_ = lean_ctor_get(v___x_2066_, 0);
v_a_2068_ = lean_ctor_get(v___x_2066_, 1);
v_isSharedCheck_2079_ = !lean_is_exclusive(v___x_2066_);
if (v_isSharedCheck_2079_ == 0)
{
v___x_2070_ = v___x_2066_;
v_isShared_2071_ = v_isSharedCheck_2079_;
goto v_resetjp_2069_;
}
else
{
lean_inc(v_a_2068_);
lean_inc(v_a_2067_);
lean_dec(v___x_2066_);
v___x_2070_ = lean_box(0);
v_isShared_2071_ = v_isSharedCheck_2079_;
goto v_resetjp_2069_;
}
v_resetjp_2069_:
{
lean_object* v___x_2072_; lean_object* v___x_2073_; uint8_t v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2077_; 
v___x_2072_ = lean_unsigned_to_nat(1u);
v___x_2073_ = lean_array_get_size(v_a_2067_);
lean_dec(v_a_2067_);
v___x_2074_ = lean_nat_dec_lt(v___x_2072_, v___x_2073_);
v___x_2075_ = lean_box(v___x_2074_);
if (v_isShared_2071_ == 0)
{
lean_ctor_set(v___x_2070_, 0, v___x_2075_);
v___x_2077_ = v___x_2070_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v___x_2075_);
lean_ctor_set(v_reuseFailAlloc_2078_, 1, v_a_2068_);
v___x_2077_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
return v___x_2077_;
}
}
}
else
{
lean_object* v_a_2080_; lean_object* v_a_2081_; lean_object* v___x_2083_; uint8_t v_isShared_2084_; uint8_t v_isSharedCheck_2088_; 
v_a_2080_ = lean_ctor_get(v___x_2066_, 0);
v_a_2081_ = lean_ctor_get(v___x_2066_, 1);
v_isSharedCheck_2088_ = !lean_is_exclusive(v___x_2066_);
if (v_isSharedCheck_2088_ == 0)
{
v___x_2083_ = v___x_2066_;
v_isShared_2084_ = v_isSharedCheck_2088_;
goto v_resetjp_2082_;
}
else
{
lean_inc(v_a_2081_);
lean_inc(v_a_2080_);
lean_dec(v___x_2066_);
v___x_2083_ = lean_box(0);
v_isShared_2084_ = v_isSharedCheck_2088_;
goto v_resetjp_2082_;
}
v_resetjp_2082_:
{
lean_object* v___x_2086_; 
if (v_isShared_2084_ == 0)
{
v___x_2086_ = v___x_2083_;
goto v_reusejp_2085_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v_a_2080_);
lean_ctor_set(v_reuseFailAlloc_2087_, 1, v_a_2081_);
v___x_2086_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2085_;
}
v_reusejp_2085_:
{
return v___x_2086_;
}
}
}
}
else
{
lean_object* v___x_2089_; lean_object* v___x_2090_; 
lean_dec(v___x_2064_);
lean_dec(v_val_2063_);
v___x_2089_ = lean_box(v___x_2061_);
v___x_2090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2089_);
lean_ctor_set(v___x_2090_, 1, v_a_2060_);
return v___x_2090_;
}
}
else
{
lean_object* v___x_2091_; lean_object* v___x_2092_; 
lean_dec(v___x_2062_);
v___x_2091_ = lean_box(v___x_2061_);
v___x_2092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2091_);
lean_ctor_set(v___x_2092_, 1, v_a_2060_);
return v___x_2092_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline___boxed(lean_object* v_stx_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_){
_start:
{
lean_object* v_res_2096_; 
v_res_2096_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(v_stx_2093_, v_a_2094_, v_a_2095_);
lean_dec_ref(v_a_2094_);
lean_dec(v_stx_2093_);
return v_res_2096_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_fmtRaw_spec__4(lean_object* v_msg_2097_){
_start:
{
lean_object* v___x_2098_; lean_object* v___x_2099_; 
v___x_2098_ = lean_unsigned_to_nat(0u);
v___x_2099_ = lean_panic_fn_borrowed(v___x_2098_, v_msg_2097_);
return v___x_2099_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(lean_object* v_x2_2100_, lean_object* v_as_2101_, size_t v_i_2102_, size_t v_stop_2103_){
_start:
{
uint8_t v___x_2104_; 
v___x_2104_ = lean_usize_dec_eq(v_i_2102_, v_stop_2103_);
if (v___x_2104_ == 0)
{
lean_object* v_startPos_2105_; lean_object* v___x_2106_; lean_object* v_start_2107_; uint8_t v___x_2108_; 
v_startPos_2105_ = lean_ctor_get(v_x2_2100_, 4);
v___x_2106_ = lean_array_uget_borrowed(v_as_2101_, v_i_2102_);
v_start_2107_ = lean_ctor_get(v___x_2106_, 0);
v___x_2108_ = lean_nat_dec_le(v_startPos_2105_, v_start_2107_);
if (v___x_2108_ == 0)
{
uint8_t v___x_2109_; 
v___x_2109_ = 1;
return v___x_2109_;
}
else
{
size_t v___x_2110_; size_t v___x_2111_; 
v___x_2110_ = ((size_t)1ULL);
v___x_2111_ = lean_usize_add(v_i_2102_, v___x_2110_);
v_i_2102_ = v___x_2111_;
goto _start;
}
}
else
{
uint8_t v___x_2113_; 
v___x_2113_ = 0;
return v___x_2113_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0___boxed(lean_object* v_x2_2114_, lean_object* v_as_2115_, lean_object* v_i_2116_, lean_object* v_stop_2117_){
_start:
{
size_t v_i_boxed_2118_; size_t v_stop_boxed_2119_; uint8_t v_res_2120_; lean_object* v_r_2121_; 
v_i_boxed_2118_ = lean_unbox_usize(v_i_2116_);
lean_dec(v_i_2116_);
v_stop_boxed_2119_ = lean_unbox_usize(v_stop_2117_);
lean_dec(v_stop_2117_);
v_res_2120_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(v_x2_2114_, v_as_2115_, v_i_boxed_2118_, v_stop_boxed_2119_);
lean_dec_ref(v_as_2115_);
lean_dec_ref(v_x2_2114_);
v_r_2121_ = lean_box(v_res_2120_);
return v_r_2121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(lean_object* v_as_2122_, size_t v_i_2123_, size_t v_stop_2124_, lean_object* v_b_2125_){
_start:
{
lean_object* v___y_2127_; uint8_t v___x_2131_; 
v___x_2131_ = lean_usize_dec_eq(v_i_2123_, v_stop_2124_);
if (v___x_2131_ == 0)
{
lean_object* v___x_2132_; lean_object* v_length_2133_; lean_object* v_indentation_2134_; lean_object* v_tokenRanges_2135_; lean_object* v___x_2139_; lean_object* v___x_2140_; uint8_t v___x_2141_; 
v___x_2132_ = lean_array_uget_borrowed(v_as_2122_, v_i_2123_);
v_length_2133_ = lean_ctor_get(v___x_2132_, 0);
v_indentation_2134_ = lean_ctor_get(v___x_2132_, 1);
v_tokenRanges_2135_ = lean_ctor_get(v___x_2132_, 3);
v___x_2139_ = lean_unsigned_to_nat(0u);
v___x_2140_ = lean_array_get_size(v_tokenRanges_2135_);
v___x_2141_ = lean_nat_dec_lt(v___x_2139_, v___x_2140_);
if (v___x_2141_ == 0)
{
goto v___jp_2136_;
}
else
{
if (v___x_2141_ == 0)
{
goto v___jp_2136_;
}
else
{
size_t v___x_2142_; size_t v___x_2143_; uint8_t v___x_2144_; 
v___x_2142_ = ((size_t)0ULL);
v___x_2143_ = lean_usize_of_nat(v___x_2140_);
v___x_2144_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(v___x_2132_, v_tokenRanges_2135_, v___x_2142_, v___x_2143_);
if (v___x_2144_ == 0)
{
goto v___jp_2136_;
}
else
{
v___y_2127_ = v_b_2125_;
goto v___jp_2126_;
}
}
}
v___jp_2136_:
{
uint8_t v___x_2137_; 
v___x_2137_ = lean_nat_dec_lt(v_indentation_2134_, v_length_2133_);
if (v___x_2137_ == 0)
{
v___y_2127_ = v_b_2125_;
goto v___jp_2126_;
}
else
{
lean_object* v___x_2138_; 
lean_inc(v___x_2132_);
v___x_2138_ = lean_array_push(v_b_2125_, v___x_2132_);
v___y_2127_ = v___x_2138_;
goto v___jp_2126_;
}
}
}
else
{
return v_b_2125_;
}
v___jp_2126_:
{
size_t v___x_2128_; size_t v___x_2129_; 
v___x_2128_ = ((size_t)1ULL);
v___x_2129_ = lean_usize_add(v_i_2123_, v___x_2128_);
v_i_2123_ = v___x_2129_;
v_b_2125_ = v___y_2127_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5___boxed(lean_object* v_as_2145_, lean_object* v_i_2146_, lean_object* v_stop_2147_, lean_object* v_b_2148_){
_start:
{
size_t v_i_boxed_2149_; size_t v_stop_boxed_2150_; lean_object* v_res_2151_; 
v_i_boxed_2149_ = lean_unbox_usize(v_i_2146_);
lean_dec(v_i_2146_);
v_stop_boxed_2150_ = lean_unbox_usize(v_stop_2147_);
lean_dec(v_stop_2147_);
v_res_2151_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(v_as_2145_, v_i_boxed_2149_, v_stop_boxed_2150_, v_b_2148_);
lean_dec_ref(v_as_2145_);
return v_res_2151_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(lean_object* v___x_2152_, lean_object* v___x_2153_, lean_object* v___x_2154_, lean_object* v_as_2155_, size_t v_i_2156_, size_t v_stop_2157_){
_start:
{
uint8_t v___x_2158_; 
v___x_2158_ = lean_usize_dec_eq(v_i_2156_, v_stop_2157_);
if (v___x_2158_ == 0)
{
uint8_t v___x_2159_; uint8_t v___y_2161_; lean_object* v___x_2165_; uint8_t v___x_2166_; 
v___x_2159_ = 1;
v___x_2165_ = lean_array_uget_borrowed(v_as_2155_, v_i_2156_);
v___x_2166_ = lean_nat_dec_le(v___x_2152_, v___x_2165_);
if (v___x_2166_ == 0)
{
lean_object* v___x_2167_; uint8_t v___x_2168_; 
v___x_2167_ = lean_unsigned_to_nat(1u);
v___x_2168_ = lean_nat_dec_lt(v___x_2167_, v___x_2153_);
v___y_2161_ = v___x_2168_;
goto v___jp_2160_;
}
else
{
uint8_t v___x_2169_; 
v___x_2169_ = lean_nat_dec_le(v___x_2152_, v___x_2154_);
v___y_2161_ = v___x_2169_;
goto v___jp_2160_;
}
v___jp_2160_:
{
if (v___y_2161_ == 0)
{
size_t v___x_2162_; size_t v___x_2163_; 
v___x_2162_ = ((size_t)1ULL);
v___x_2163_ = lean_usize_add(v_i_2156_, v___x_2162_);
v_i_2156_ = v___x_2163_;
goto _start;
}
else
{
return v___x_2159_;
}
}
}
else
{
uint8_t v___x_2170_; 
v___x_2170_ = 0;
return v___x_2170_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2___boxed(lean_object* v___x_2171_, lean_object* v___x_2172_, lean_object* v___x_2173_, lean_object* v_as_2174_, lean_object* v_i_2175_, lean_object* v_stop_2176_){
_start:
{
size_t v_i_boxed_2177_; size_t v_stop_boxed_2178_; uint8_t v_res_2179_; lean_object* v_r_2180_; 
v_i_boxed_2177_ = lean_unbox_usize(v_i_2175_);
lean_dec(v_i_2175_);
v_stop_boxed_2178_ = lean_unbox_usize(v_stop_2176_);
lean_dec(v_stop_2176_);
v_res_2179_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(v___x_2171_, v___x_2172_, v___x_2173_, v_as_2174_, v_i_boxed_2177_, v_stop_boxed_2178_);
lean_dec_ref(v_as_2174_);
lean_dec(v___x_2173_);
lean_dec(v___x_2172_);
lean_dec(v___x_2171_);
v_r_2180_ = lean_box(v_res_2179_);
return v_r_2180_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(size_t v_sz_2181_, size_t v_i_2182_, lean_object* v_bs_2183_){
_start:
{
uint8_t v___x_2184_; 
v___x_2184_ = lean_usize_dec_lt(v_i_2182_, v_sz_2181_);
if (v___x_2184_ == 0)
{
return v_bs_2183_;
}
else
{
lean_object* v_v_2185_; lean_object* v_indentation_2186_; lean_object* v___x_2187_; lean_object* v_bs_x27_2188_; size_t v___x_2189_; size_t v___x_2190_; lean_object* v___x_2191_; 
v_v_2185_ = lean_array_uget_borrowed(v_bs_2183_, v_i_2182_);
v_indentation_2186_ = lean_ctor_get(v_v_2185_, 1);
lean_inc(v_indentation_2186_);
v___x_2187_ = lean_unsigned_to_nat(0u);
v_bs_x27_2188_ = lean_array_uset(v_bs_2183_, v_i_2182_, v___x_2187_);
v___x_2189_ = ((size_t)1ULL);
v___x_2190_ = lean_usize_add(v_i_2182_, v___x_2189_);
v___x_2191_ = lean_array_uset(v_bs_x27_2188_, v_i_2182_, v_indentation_2186_);
v_i_2182_ = v___x_2190_;
v_bs_2183_ = v___x_2191_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1___boxed(lean_object* v_sz_2193_, lean_object* v_i_2194_, lean_object* v_bs_2195_){
_start:
{
size_t v_sz_boxed_2196_; size_t v_i_boxed_2197_; lean_object* v_res_2198_; 
v_sz_boxed_2196_ = lean_unbox_usize(v_sz_2193_);
lean_dec(v_sz_2193_);
v_i_boxed_2197_ = lean_unbox_usize(v_i_2194_);
lean_dec(v_i_2194_);
v_res_2198_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(v_sz_boxed_2196_, v_i_boxed_2197_, v_bs_2195_);
return v_res_2198_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(lean_object* v_as_2199_, size_t v_i_2200_, size_t v_stop_2201_, lean_object* v_b_2202_){
_start:
{
lean_object* v___y_2204_; uint8_t v___x_2208_; 
v___x_2208_ = lean_usize_dec_eq(v_i_2200_, v_stop_2201_);
if (v___x_2208_ == 0)
{
lean_object* v___x_2209_; uint8_t v___x_2210_; 
v___x_2209_ = lean_array_uget_borrowed(v_as_2199_, v_i_2200_);
v___x_2210_ = lean_nat_dec_le(v_b_2202_, v___x_2209_);
if (v___x_2210_ == 0)
{
v___y_2204_ = v___x_2209_;
goto v___jp_2203_;
}
else
{
v___y_2204_ = v_b_2202_;
goto v___jp_2203_;
}
}
else
{
lean_inc(v_b_2202_);
return v_b_2202_;
}
v___jp_2203_:
{
size_t v___x_2205_; size_t v___x_2206_; 
v___x_2205_ = ((size_t)1ULL);
v___x_2206_ = lean_usize_add(v_i_2200_, v___x_2205_);
v_i_2200_ = v___x_2206_;
v_b_2202_ = v___y_2204_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5___boxed(lean_object* v_as_2211_, lean_object* v_i_2212_, lean_object* v_stop_2213_, lean_object* v_b_2214_){
_start:
{
size_t v_i_boxed_2215_; size_t v_stop_boxed_2216_; lean_object* v_res_2217_; 
v_i_boxed_2215_ = lean_unbox_usize(v_i_2212_);
lean_dec(v_i_2212_);
v_stop_boxed_2216_ = lean_unbox_usize(v_stop_2213_);
lean_dec(v_stop_2213_);
v_res_2217_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(v_as_2211_, v_i_boxed_2215_, v_stop_boxed_2216_, v_b_2214_);
lean_dec(v_b_2214_);
lean_dec_ref(v_as_2211_);
return v_res_2217_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(lean_object* v_arr_2218_){
_start:
{
lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; uint8_t v___x_2223_; 
v___x_2219_ = lean_unsigned_to_nat(0u);
v___x_2220_ = lean_array_fget_borrowed(v_arr_2218_, v___x_2219_);
v___x_2221_ = lean_unsigned_to_nat(1u);
v___x_2222_ = lean_array_get_size(v_arr_2218_);
v___x_2223_ = lean_nat_dec_lt(v___x_2221_, v___x_2222_);
if (v___x_2223_ == 0)
{
lean_inc(v___x_2220_);
return v___x_2220_;
}
else
{
size_t v___x_2224_; size_t v___x_2225_; lean_object* v___x_2226_; 
v___x_2224_ = ((size_t)1ULL);
v___x_2225_ = lean_usize_of_nat(v___x_2222_);
v___x_2226_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(v_arr_2218_, v___x_2224_, v___x_2225_, v___x_2220_);
return v___x_2226_;
}
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg___boxed(lean_object* v_arr_2227_){
_start:
{
lean_object* v_res_2228_; 
v_res_2228_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2227_);
lean_dec_ref(v_arr_2227_);
return v_res_2228_;
}
}
LEAN_EXPORT lean_object* l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(lean_object* v_arr_2229_){
_start:
{
lean_object* v___x_2230_; lean_object* v___x_2231_; uint8_t v___x_2232_; 
v___x_2230_ = lean_array_get_size(v_arr_2229_);
v___x_2231_ = lean_unsigned_to_nat(0u);
v___x_2232_ = lean_nat_dec_eq(v___x_2230_, v___x_2231_);
if (v___x_2232_ == 0)
{
lean_object* v___x_2233_; lean_object* v___x_2234_; 
v___x_2233_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2229_);
v___x_2234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2234_, 0, v___x_2233_);
return v___x_2234_;
}
else
{
lean_object* v___x_2235_; 
v___x_2235_ = lean_box(0);
return v___x_2235_;
}
}
}
LEAN_EXPORT lean_object* l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3___boxed(lean_object* v_arr_2236_){
_start:
{
lean_object* v_res_2237_; 
v_res_2237_ = l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(v_arr_2236_);
lean_dec_ref(v_arr_2236_);
return v_res_2237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRaw(uint8_t v_isFallback_2238_, lean_object* v_stx_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_){
_start:
{
lean_object* v_rawDoc_2243_; lean_object* v___y_2244_; uint8_t v___y_2249_; lean_object* v_rawDoc_2250_; lean_object* v___y_2251_; lean_object* v___y_2268_; uint8_t v___y_2269_; lean_object* v___y_2270_; lean_object* v___y_2273_; uint8_t v___y_2274_; lean_object* v___y_2275_; uint8_t v___x_2279_; lean_object* v___x_2280_; 
v___x_2279_ = 0;
v___x_2280_ = l_Lean_Syntax_getPos_x3f(v_stx_2239_, v___x_2279_);
if (lean_obj_tag(v___x_2280_) == 1)
{
lean_object* v_val_2281_; lean_object* v___x_2282_; 
v_val_2281_ = lean_ctor_get(v___x_2280_, 0);
lean_inc(v_val_2281_);
lean_dec_ref_known(v___x_2280_, 1);
v___x_2282_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2239_, v___x_2279_);
if (lean_obj_tag(v___x_2282_) == 1)
{
lean_object* v_val_2283_; lean_object* v___x_2284_; 
v_val_2283_ = lean_ctor_get(v___x_2282_, 0);
lean_inc_n(v_val_2283_, 2);
lean_dec_ref_known(v___x_2282_, 1);
lean_inc(v_val_2281_);
v___x_2284_ = l_Lean_Fmt_getLineInfos(v_val_2281_, v_val_2283_, v_a_2240_, v_a_2241_);
if (lean_obj_tag(v___x_2284_) == 0)
{
lean_object* v_a_2285_; lean_object* v_a_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v_indentation_2290_; lean_object* v_line_2291_; lean_object* v_startPos_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; size_t v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2299_; lean_object* v___y_2313_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; uint8_t v___x_2329_; 
v_a_2285_ = lean_ctor_get(v___x_2284_, 0);
lean_inc_n(v_a_2285_, 2);
v_a_2286_ = lean_ctor_get(v___x_2284_, 1);
lean_inc(v_a_2286_);
lean_dec_ref_known(v___x_2284_, 2);
v___x_2287_ = l_Lean_Fmt_instInhabitedSyntaxLineInfo_default;
v___x_2288_ = lean_unsigned_to_nat(0u);
v___x_2289_ = lean_array_get_borrowed(v___x_2287_, v_a_2285_, v___x_2288_);
v_indentation_2290_ = lean_ctor_get(v___x_2289_, 1);
lean_inc(v_indentation_2290_);
v_line_2291_ = lean_ctor_get(v___x_2289_, 2);
v_startPos_2292_ = lean_ctor_get(v___x_2289_, 4);
v___x_2293_ = lean_nat_sub(v_val_2281_, v_startPos_2292_);
v___x_2294_ = l_String_Pos_Raw_offsetOfPosAux(v_line_2291_, v___x_2293_, v___x_2288_, v___x_2288_);
lean_dec(v___x_2293_);
v___x_2295_ = lean_unsigned_to_nat(1u);
v___x_2324_ = lean_array_get_size(v_a_2285_);
v___x_2325_ = l_Array_toSubarray___redArg(v_a_2285_, v___x_2295_, v___x_2324_);
v___x_2326_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__0));
v___x_2327_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v___x_2325_, v___x_2326_);
v___x_2328_ = lean_array_get_size(v___x_2327_);
v___x_2329_ = lean_nat_dec_lt(v___x_2288_, v___x_2328_);
if (v___x_2329_ == 0)
{
lean_dec_ref(v___x_2327_);
v___y_2313_ = v___x_2326_;
goto v___jp_2312_;
}
else
{
size_t v___x_2330_; size_t v___x_2331_; lean_object* v___x_2332_; 
v___x_2330_ = ((size_t)0ULL);
v___x_2331_ = lean_usize_of_nat(v___x_2328_);
v___x_2332_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(v___x_2327_, v___x_2330_, v___x_2331_, v___x_2326_);
lean_dec_ref(v___x_2327_);
v___y_2313_ = v___x_2332_;
goto v___jp_2312_;
}
v___jp_2296_:
{
uint8_t v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; 
v___x_2300_ = 1;
v___x_2301_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2301_, 0, v___y_2299_);
lean_ctor_set(v___x_2301_, 1, v_val_2281_);
lean_ctor_set(v___x_2301_, 2, v_val_2283_);
lean_inc(v_stx_2239_);
v___x_2302_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_stx_2239_, v___x_2300_, v___x_2301_, v_a_2240_, v_a_2286_);
lean_dec_ref_known(v___x_2301_, 3);
if (lean_obj_tag(v___x_2302_) == 0)
{
lean_object* v_a_2303_; lean_object* v_a_2304_; lean_object* v___x_2305_; uint8_t v___x_2306_; 
v_a_2303_ = lean_ctor_get(v___x_2302_, 0);
lean_inc(v_a_2303_);
v_a_2304_ = lean_ctor_get(v___x_2302_, 1);
lean_inc(v_a_2304_);
lean_dec_ref_known(v___x_2302_, 2);
v___x_2305_ = lean_array_get_size(v_a_2285_);
lean_dec(v_a_2285_);
v___x_2306_ = lean_nat_dec_lt(v___x_2295_, v___x_2305_);
if (v___x_2306_ == 0)
{
lean_dec_ref(v___y_2298_);
lean_dec(v___x_2294_);
lean_dec(v_indentation_2290_);
v___y_2268_ = v_a_2304_;
v___y_2269_ = v___x_2306_;
v___y_2270_ = v_a_2303_;
goto v___jp_2267_;
}
else
{
uint8_t v___x_2307_; 
v___x_2307_ = lean_nat_dec_le(v___x_2294_, v_indentation_2290_);
if (v___x_2307_ == 0)
{
lean_object* v___x_2308_; uint8_t v___x_2309_; 
v___x_2308_ = lean_array_get_size(v___y_2298_);
v___x_2309_ = lean_nat_dec_lt(v___x_2288_, v___x_2308_);
if (v___x_2309_ == 0)
{
lean_dec_ref(v___y_2298_);
lean_dec(v___x_2294_);
lean_dec(v_indentation_2290_);
v___y_2273_ = v_a_2304_;
v___y_2274_ = v___x_2306_;
v___y_2275_ = v_a_2303_;
goto v___jp_2272_;
}
else
{
if (v___x_2309_ == 0)
{
lean_dec_ref(v___y_2298_);
lean_dec(v___x_2294_);
lean_dec(v_indentation_2290_);
v___y_2273_ = v_a_2304_;
v___y_2274_ = v___x_2306_;
v___y_2275_ = v_a_2303_;
goto v___jp_2272_;
}
else
{
size_t v___x_2310_; uint8_t v___x_2311_; 
v___x_2310_ = lean_usize_of_nat(v___x_2308_);
v___x_2311_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(v___x_2294_, v___x_2305_, v_indentation_2290_, v___y_2298_, v___y_2297_, v___x_2310_);
lean_dec_ref(v___y_2298_);
lean_dec(v_indentation_2290_);
lean_dec(v___x_2294_);
if (v___x_2311_ == 0)
{
v___y_2273_ = v_a_2304_;
v___y_2274_ = v___x_2306_;
v___y_2275_ = v_a_2303_;
goto v___jp_2272_;
}
else
{
v___y_2268_ = v_a_2304_;
v___y_2269_ = v___x_2306_;
v___y_2270_ = v_a_2303_;
goto v___jp_2267_;
}
}
}
}
else
{
lean_dec_ref(v___y_2298_);
lean_dec(v___x_2294_);
lean_dec(v_indentation_2290_);
v___y_2273_ = v_a_2304_;
v___y_2274_ = v___x_2306_;
v___y_2275_ = v_a_2303_;
goto v___jp_2272_;
}
}
}
else
{
lean_dec_ref(v___y_2298_);
lean_dec(v___x_2294_);
lean_dec(v_indentation_2290_);
lean_dec(v_a_2285_);
lean_dec(v_stx_2239_);
return v___x_2302_;
}
}
v___jp_2312_:
{
lean_object* v___x_2314_; lean_object* v___x_2315_; size_t v_sz_2316_; size_t v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; 
v___x_2314_ = lean_mk_empty_array_with_capacity(v___x_2295_);
lean_inc(v___x_2294_);
v___x_2315_ = lean_array_push(v___x_2314_, v___x_2294_);
v_sz_2316_ = lean_array_size(v___y_2313_);
v___x_2317_ = ((size_t)0ULL);
v___x_2318_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(v_sz_2316_, v___x_2317_, v___y_2313_);
v___x_2319_ = l_Array_append___redArg(v___x_2315_, v___x_2318_);
v___x_2320_ = l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(v___x_2319_);
lean_dec_ref(v___x_2319_);
if (lean_obj_tag(v___x_2320_) == 0)
{
lean_object* v___x_2321_; lean_object* v___x_2322_; 
v___x_2321_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_2322_ = l_panic___at___00Lean_Fmt_fmtRaw_spec__4(v___x_2321_);
v___y_2297_ = v___x_2317_;
v___y_2298_ = v___x_2318_;
v___y_2299_ = v___x_2322_;
goto v___jp_2296_;
}
else
{
lean_object* v_val_2323_; 
v_val_2323_ = lean_ctor_get(v___x_2320_, 0);
lean_inc(v_val_2323_);
lean_dec_ref_known(v___x_2320_, 1);
v___y_2297_ = v___x_2317_;
v___y_2298_ = v___x_2318_;
v___y_2299_ = v_val_2323_;
goto v___jp_2296_;
}
}
}
else
{
lean_object* v_a_2333_; lean_object* v_a_2334_; lean_object* v___x_2336_; uint8_t v_isShared_2337_; uint8_t v_isSharedCheck_2341_; 
lean_dec(v_val_2283_);
lean_dec(v_val_2281_);
lean_dec(v_stx_2239_);
v_a_2333_ = lean_ctor_get(v___x_2284_, 0);
v_a_2334_ = lean_ctor_get(v___x_2284_, 1);
v_isSharedCheck_2341_ = !lean_is_exclusive(v___x_2284_);
if (v_isSharedCheck_2341_ == 0)
{
v___x_2336_ = v___x_2284_;
v_isShared_2337_ = v_isSharedCheck_2341_;
goto v_resetjp_2335_;
}
else
{
lean_inc(v_a_2334_);
lean_inc(v_a_2333_);
lean_dec(v___x_2284_);
v___x_2336_ = lean_box(0);
v_isShared_2337_ = v_isSharedCheck_2341_;
goto v_resetjp_2335_;
}
v_resetjp_2335_:
{
lean_object* v___x_2339_; 
if (v_isShared_2337_ == 0)
{
v___x_2339_ = v___x_2336_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2340_; 
v_reuseFailAlloc_2340_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2340_, 0, v_a_2333_);
lean_ctor_set(v_reuseFailAlloc_2340_, 1, v_a_2334_);
v___x_2339_ = v_reuseFailAlloc_2340_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
return v___x_2339_;
}
}
}
}
else
{
lean_object* v___x_2342_; lean_object* v___x_2343_; 
lean_dec(v___x_2282_);
lean_dec(v_val_2281_);
v___x_2342_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_2343_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_2342_, v_stx_2239_, v_a_2241_);
lean_dec(v_stx_2239_);
return v___x_2343_;
}
}
else
{
lean_object* v___x_2344_; lean_object* v___x_2345_; 
lean_dec(v___x_2280_);
v___x_2344_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_2345_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_2344_, v_stx_2239_, v_a_2241_);
lean_dec(v_stx_2239_);
return v___x_2345_;
}
v___jp_2242_:
{
if (v_isFallback_2238_ == 0)
{
lean_object* v___x_2245_; 
v___x_2245_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2245_, 0, v_rawDoc_2243_);
lean_ctor_set(v___x_2245_, 1, v___y_2244_);
return v___x_2245_;
}
else
{
lean_object* v___x_2246_; lean_object* v___x_2247_; 
v___x_2246_ = l_Lean_Fmt_TaggedDoc_mkRawFallback(v_rawDoc_2243_);
v___x_2247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2247_, 0, v___x_2246_);
lean_ctor_set(v___x_2247_, 1, v___y_2244_);
return v___x_2247_;
}
}
v___jp_2248_:
{
lean_object* v_doc_2252_; lean_object* v_metaData_2253_; lean_object* v___x_2254_; 
v_doc_2252_ = lean_ctor_get(v_rawDoc_2250_, 0);
lean_inc(v_doc_2252_);
v_metaData_2253_ = lean_ctor_get(v_rawDoc_2250_, 1);
lean_inc(v_metaData_2253_);
lean_dec_ref(v_rawDoc_2250_);
v___x_2254_ = l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(v_doc_2252_, v_stx_2239_, v___y_2251_);
lean_dec(v_stx_2239_);
if (lean_obj_tag(v___x_2254_) == 0)
{
lean_object* v_a_2255_; lean_object* v_a_2256_; lean_object* v_doc_2257_; lean_object* v___x_2259_; uint8_t v_isShared_2260_; uint8_t v_isSharedCheck_2265_; 
v_a_2255_ = lean_ctor_get(v___x_2254_, 0);
lean_inc(v_a_2255_);
v_a_2256_ = lean_ctor_get(v___x_2254_, 1);
lean_inc(v_a_2256_);
lean_dec_ref_known(v___x_2254_, 2);
v_doc_2257_ = lean_ctor_get(v_a_2255_, 0);
v_isSharedCheck_2265_ = !lean_is_exclusive(v_a_2255_);
if (v_isSharedCheck_2265_ == 0)
{
lean_object* v_unused_2266_; 
v_unused_2266_ = lean_ctor_get(v_a_2255_, 1);
lean_dec(v_unused_2266_);
v___x_2259_ = v_a_2255_;
v_isShared_2260_ = v_isSharedCheck_2265_;
goto v_resetjp_2258_;
}
else
{
lean_inc(v_doc_2257_);
lean_dec(v_a_2255_);
v___x_2259_ = lean_box(0);
v_isShared_2260_ = v_isSharedCheck_2265_;
goto v_resetjp_2258_;
}
v_resetjp_2258_:
{
lean_object* v___x_2262_; 
if (v_isShared_2260_ == 0)
{
lean_ctor_set(v___x_2259_, 1, v_metaData_2253_);
v___x_2262_ = v___x_2259_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v_doc_2257_);
lean_ctor_set(v_reuseFailAlloc_2264_, 1, v_metaData_2253_);
v___x_2262_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
if (v___y_2249_ == 0)
{
v_rawDoc_2243_ = v___x_2262_;
v___y_2244_ = v_a_2256_;
goto v___jp_2242_;
}
else
{
lean_object* v___x_2263_; 
v___x_2263_ = l_Lean_Fmt_TaggedDoc_markMultiLineRaw(v___x_2262_);
v_rawDoc_2243_ = v___x_2263_;
v___y_2244_ = v_a_2256_;
goto v___jp_2242_;
}
}
}
}
else
{
lean_dec(v_metaData_2253_);
return v___x_2254_;
}
}
v___jp_2267_:
{
lean_object* v___x_2271_; 
v___x_2271_ = l_Lean_Fmt_TaggedDoc_nested(v___y_2270_);
v___y_2249_ = v___y_2269_;
v_rawDoc_2250_ = v___x_2271_;
v___y_2251_ = v___y_2268_;
goto v___jp_2248_;
}
v___jp_2272_:
{
lean_object* v_doc_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; 
v_doc_2276_ = lean_ctor_get(v___y_2275_, 0);
lean_inc(v_doc_2276_);
lean_dec_ref(v___y_2275_);
v___x_2277_ = l_Lean_Fmt_Doc_aligned___override___redArg(v_doc_2276_);
v___x_2278_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2277_);
v___y_2249_ = v___y_2274_;
v_rawDoc_2250_ = v___x_2278_;
v___y_2251_ = v___y_2273_;
goto v___jp_2248_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRaw___boxed(lean_object* v_isFallback_2346_, lean_object* v_stx_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_){
_start:
{
uint8_t v_isFallback_boxed_2350_; lean_object* v_res_2351_; 
v_isFallback_boxed_2350_ = lean_unbox(v_isFallback_2346_);
v_res_2351_ = l_Lean_Fmt_fmtRaw(v_isFallback_boxed_2350_, v_stx_2347_, v_a_2348_, v_a_2349_);
lean_dec_ref(v_a_2348_);
return v_res_2351_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3(lean_object* v_arr_2352_, lean_object* v_h_2353_){
_start:
{
lean_object* v___x_2354_; 
v___x_2354_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2352_);
return v___x_2354_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___boxed(lean_object* v_arr_2355_, lean_object* v_h_2356_){
_start:
{
lean_object* v_res_2357_; 
v_res_2357_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3(v_arr_2355_, v_h_2356_);
lean_dec_ref(v_arr_2355_);
return v_res_2357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___lam__0(lean_object* v_a_2358_, lean_object* v_____r_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_){
_start:
{
lean_object* v___x_2362_; lean_object* v___x_2363_; 
v___x_2362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2362_, 0, v_a_2358_);
v___x_2363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2363_, 0, v___x_2362_);
lean_ctor_set(v___x_2363_, 1, v___y_2361_);
return v___x_2363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___lam__0___boxed(lean_object* v_a_2364_, lean_object* v_____r_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_){
_start:
{
lean_object* v_res_2368_; 
v_res_2368_ = l_Lean_Fmt_fmtWith___lam__0(v_a_2364_, v_____r_2365_, v___y_2366_, v___y_2367_);
lean_dec_ref(v___y_2366_);
return v_res_2368_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(lean_object* v_a_2369_, lean_object* v_b_2370_, lean_object* v_x_2371_){
_start:
{
if (lean_obj_tag(v_x_2371_) == 0)
{
lean_dec(v_b_2370_);
lean_dec_ref(v_a_2369_);
return v_x_2371_;
}
else
{
lean_object* v_key_2372_; lean_object* v_value_2373_; lean_object* v_tail_2374_; lean_object* v___x_2376_; uint8_t v_isShared_2377_; uint8_t v_isSharedCheck_2386_; 
v_key_2372_ = lean_ctor_get(v_x_2371_, 0);
v_value_2373_ = lean_ctor_get(v_x_2371_, 1);
v_tail_2374_ = lean_ctor_get(v_x_2371_, 2);
v_isSharedCheck_2386_ = !lean_is_exclusive(v_x_2371_);
if (v_isSharedCheck_2386_ == 0)
{
v___x_2376_ = v_x_2371_;
v_isShared_2377_ = v_isSharedCheck_2386_;
goto v_resetjp_2375_;
}
else
{
lean_inc(v_tail_2374_);
lean_inc(v_value_2373_);
lean_inc(v_key_2372_);
lean_dec(v_x_2371_);
v___x_2376_ = lean_box(0);
v_isShared_2377_ = v_isSharedCheck_2386_;
goto v_resetjp_2375_;
}
v_resetjp_2375_:
{
uint8_t v___x_2378_; 
v___x_2378_ = l_Lean_Syntax_instBEqRange_beq(v_key_2372_, v_a_2369_);
if (v___x_2378_ == 0)
{
lean_object* v___x_2379_; lean_object* v___x_2381_; 
v___x_2379_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(v_a_2369_, v_b_2370_, v_tail_2374_);
if (v_isShared_2377_ == 0)
{
lean_ctor_set(v___x_2376_, 2, v___x_2379_);
v___x_2381_ = v___x_2376_;
goto v_reusejp_2380_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v_key_2372_);
lean_ctor_set(v_reuseFailAlloc_2382_, 1, v_value_2373_);
lean_ctor_set(v_reuseFailAlloc_2382_, 2, v___x_2379_);
v___x_2381_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2380_;
}
v_reusejp_2380_:
{
return v___x_2381_;
}
}
else
{
lean_object* v___x_2384_; 
lean_dec(v_value_2373_);
lean_dec(v_key_2372_);
if (v_isShared_2377_ == 0)
{
lean_ctor_set(v___x_2376_, 1, v_b_2370_);
lean_ctor_set(v___x_2376_, 0, v_a_2369_);
v___x_2384_ = v___x_2376_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2385_; 
v_reuseFailAlloc_2385_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2385_, 0, v_a_2369_);
lean_ctor_set(v_reuseFailAlloc_2385_, 1, v_b_2370_);
lean_ctor_set(v_reuseFailAlloc_2385_, 2, v_tail_2374_);
v___x_2384_ = v_reuseFailAlloc_2385_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
return v___x_2384_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_2387_, lean_object* v_x_2388_){
_start:
{
if (lean_obj_tag(v_x_2388_) == 0)
{
return v_x_2387_;
}
else
{
lean_object* v_key_2389_; lean_object* v_value_2390_; lean_object* v_tail_2391_; lean_object* v___x_2393_; uint8_t v_isShared_2394_; uint8_t v_isSharedCheck_2414_; 
v_key_2389_ = lean_ctor_get(v_x_2388_, 0);
v_value_2390_ = lean_ctor_get(v_x_2388_, 1);
v_tail_2391_ = lean_ctor_get(v_x_2388_, 2);
v_isSharedCheck_2414_ = !lean_is_exclusive(v_x_2388_);
if (v_isSharedCheck_2414_ == 0)
{
v___x_2393_ = v_x_2388_;
v_isShared_2394_ = v_isSharedCheck_2414_;
goto v_resetjp_2392_;
}
else
{
lean_inc(v_tail_2391_);
lean_inc(v_value_2390_);
lean_inc(v_key_2389_);
lean_dec(v_x_2388_);
v___x_2393_ = lean_box(0);
v_isShared_2394_ = v_isSharedCheck_2414_;
goto v_resetjp_2392_;
}
v_resetjp_2392_:
{
lean_object* v___x_2395_; uint64_t v___x_2396_; uint64_t v___x_2397_; uint64_t v___x_2398_; uint64_t v_fold_2399_; uint64_t v___x_2400_; uint64_t v___x_2401_; uint64_t v___x_2402_; size_t v___x_2403_; size_t v___x_2404_; size_t v___x_2405_; size_t v___x_2406_; size_t v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2410_; 
v___x_2395_ = lean_array_get_size(v_x_2387_);
v___x_2396_ = l_Lean_Syntax_instHashableRange_hash(v_key_2389_);
v___x_2397_ = 32ULL;
v___x_2398_ = lean_uint64_shift_right(v___x_2396_, v___x_2397_);
v_fold_2399_ = lean_uint64_xor(v___x_2396_, v___x_2398_);
v___x_2400_ = 16ULL;
v___x_2401_ = lean_uint64_shift_right(v_fold_2399_, v___x_2400_);
v___x_2402_ = lean_uint64_xor(v_fold_2399_, v___x_2401_);
v___x_2403_ = lean_uint64_to_usize(v___x_2402_);
v___x_2404_ = lean_usize_of_nat(v___x_2395_);
v___x_2405_ = ((size_t)1ULL);
v___x_2406_ = lean_usize_sub(v___x_2404_, v___x_2405_);
v___x_2407_ = lean_usize_land(v___x_2403_, v___x_2406_);
v___x_2408_ = lean_array_uget_borrowed(v_x_2387_, v___x_2407_);
lean_inc(v___x_2408_);
if (v_isShared_2394_ == 0)
{
lean_ctor_set(v___x_2393_, 2, v___x_2408_);
v___x_2410_ = v___x_2393_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v_key_2389_);
lean_ctor_set(v_reuseFailAlloc_2413_, 1, v_value_2390_);
lean_ctor_set(v_reuseFailAlloc_2413_, 2, v___x_2408_);
v___x_2410_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
lean_object* v___x_2411_; 
v___x_2411_ = lean_array_uset(v_x_2387_, v___x_2407_, v___x_2410_);
v_x_2387_ = v___x_2411_;
v_x_2388_ = v_tail_2391_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2415_, lean_object* v_source_2416_, lean_object* v_target_2417_){
_start:
{
lean_object* v___x_2418_; uint8_t v___x_2419_; 
v___x_2418_ = lean_array_get_size(v_source_2416_);
v___x_2419_ = lean_nat_dec_lt(v_i_2415_, v___x_2418_);
if (v___x_2419_ == 0)
{
lean_dec_ref(v_source_2416_);
lean_dec(v_i_2415_);
return v_target_2417_;
}
else
{
lean_object* v_es_2420_; lean_object* v___x_2421_; lean_object* v_source_2422_; lean_object* v_target_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; 
v_es_2420_ = lean_array_fget(v_source_2416_, v_i_2415_);
v___x_2421_ = lean_box(0);
v_source_2422_ = lean_array_fset(v_source_2416_, v_i_2415_, v___x_2421_);
v_target_2423_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(v_target_2417_, v_es_2420_);
v___x_2424_ = lean_unsigned_to_nat(1u);
v___x_2425_ = lean_nat_add(v_i_2415_, v___x_2424_);
lean_dec(v_i_2415_);
v_i_2415_ = v___x_2425_;
v_source_2416_ = v_source_2422_;
v_target_2417_ = v_target_2423_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1___redArg(lean_object* v_data_2427_){
_start:
{
lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v_nbuckets_2430_; lean_object* v___x_2431_; lean_object* v___x_2432_; lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; 
v___x_2428_ = lean_array_get_size(v_data_2427_);
v___x_2429_ = lean_unsigned_to_nat(2u);
v_nbuckets_2430_ = lean_nat_mul(v___x_2428_, v___x_2429_);
v___x_2431_ = lean_unsigned_to_nat(0u);
v___x_2432_ = lean_box(0);
v___x_2433_ = lean_mk_array(v_nbuckets_2430_, v___x_2432_);
v___x_2434_ = lean_array_propagate_mark(v_data_2427_, v___x_2433_);
v___x_2435_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(v___x_2431_, v_data_2427_, v___x_2434_);
return v___x_2435_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(lean_object* v_a_2436_, lean_object* v_x_2437_){
_start:
{
if (lean_obj_tag(v_x_2437_) == 0)
{
uint8_t v___x_2438_; 
v___x_2438_ = 0;
return v___x_2438_;
}
else
{
lean_object* v_key_2439_; lean_object* v_tail_2440_; uint8_t v___x_2441_; 
v_key_2439_ = lean_ctor_get(v_x_2437_, 0);
v_tail_2440_ = lean_ctor_get(v_x_2437_, 2);
v___x_2441_ = l_Lean_Syntax_instBEqRange_beq(v_key_2439_, v_a_2436_);
if (v___x_2441_ == 0)
{
v_x_2437_ = v_tail_2440_;
goto _start;
}
else
{
return v___x_2441_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg___boxed(lean_object* v_a_2443_, lean_object* v_x_2444_){
_start:
{
uint8_t v_res_2445_; lean_object* v_r_2446_; 
v_res_2445_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(v_a_2443_, v_x_2444_);
lean_dec(v_x_2444_);
lean_dec_ref(v_a_2443_);
v_r_2446_ = lean_box(v_res_2445_);
return v_r_2446_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(lean_object* v_m_2447_, lean_object* v_a_2448_, lean_object* v_b_2449_){
_start:
{
lean_object* v_size_2450_; lean_object* v_buckets_2451_; lean_object* v___x_2453_; uint8_t v_isShared_2454_; uint8_t v_isSharedCheck_2494_; 
v_size_2450_ = lean_ctor_get(v_m_2447_, 0);
v_buckets_2451_ = lean_ctor_get(v_m_2447_, 1);
v_isSharedCheck_2494_ = !lean_is_exclusive(v_m_2447_);
if (v_isSharedCheck_2494_ == 0)
{
v___x_2453_ = v_m_2447_;
v_isShared_2454_ = v_isSharedCheck_2494_;
goto v_resetjp_2452_;
}
else
{
lean_inc(v_buckets_2451_);
lean_inc(v_size_2450_);
lean_dec(v_m_2447_);
v___x_2453_ = lean_box(0);
v_isShared_2454_ = v_isSharedCheck_2494_;
goto v_resetjp_2452_;
}
v_resetjp_2452_:
{
lean_object* v___x_2455_; uint64_t v___x_2456_; uint64_t v___x_2457_; uint64_t v___x_2458_; uint64_t v_fold_2459_; uint64_t v___x_2460_; uint64_t v___x_2461_; uint64_t v___x_2462_; size_t v___x_2463_; size_t v___x_2464_; size_t v___x_2465_; size_t v___x_2466_; size_t v___x_2467_; lean_object* v_bkt_2468_; uint8_t v___x_2469_; 
v___x_2455_ = lean_array_get_size(v_buckets_2451_);
v___x_2456_ = l_Lean_Syntax_instHashableRange_hash(v_a_2448_);
v___x_2457_ = 32ULL;
v___x_2458_ = lean_uint64_shift_right(v___x_2456_, v___x_2457_);
v_fold_2459_ = lean_uint64_xor(v___x_2456_, v___x_2458_);
v___x_2460_ = 16ULL;
v___x_2461_ = lean_uint64_shift_right(v_fold_2459_, v___x_2460_);
v___x_2462_ = lean_uint64_xor(v_fold_2459_, v___x_2461_);
v___x_2463_ = lean_uint64_to_usize(v___x_2462_);
v___x_2464_ = lean_usize_of_nat(v___x_2455_);
v___x_2465_ = ((size_t)1ULL);
v___x_2466_ = lean_usize_sub(v___x_2464_, v___x_2465_);
v___x_2467_ = lean_usize_land(v___x_2463_, v___x_2466_);
v_bkt_2468_ = lean_array_uget_borrowed(v_buckets_2451_, v___x_2467_);
v___x_2469_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(v_a_2448_, v_bkt_2468_);
if (v___x_2469_ == 0)
{
lean_object* v___x_2470_; lean_object* v_size_x27_2471_; lean_object* v___x_2472_; lean_object* v_buckets_x27_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; uint8_t v___x_2479_; 
v___x_2470_ = lean_unsigned_to_nat(1u);
v_size_x27_2471_ = lean_nat_add(v_size_2450_, v___x_2470_);
lean_dec(v_size_2450_);
lean_inc(v_bkt_2468_);
v___x_2472_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2472_, 0, v_a_2448_);
lean_ctor_set(v___x_2472_, 1, v_b_2449_);
lean_ctor_set(v___x_2472_, 2, v_bkt_2468_);
v_buckets_x27_2473_ = lean_array_uset(v_buckets_2451_, v___x_2467_, v___x_2472_);
v___x_2474_ = lean_unsigned_to_nat(4u);
v___x_2475_ = lean_nat_mul(v_size_x27_2471_, v___x_2474_);
v___x_2476_ = lean_unsigned_to_nat(3u);
v___x_2477_ = lean_nat_div(v___x_2475_, v___x_2476_);
lean_dec(v___x_2475_);
v___x_2478_ = lean_array_get_size(v_buckets_x27_2473_);
v___x_2479_ = lean_nat_dec_le(v___x_2477_, v___x_2478_);
lean_dec(v___x_2477_);
if (v___x_2479_ == 0)
{
lean_object* v_val_2480_; lean_object* v___x_2482_; 
v_val_2480_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1___redArg(v_buckets_x27_2473_);
if (v_isShared_2454_ == 0)
{
lean_ctor_set(v___x_2453_, 1, v_val_2480_);
lean_ctor_set(v___x_2453_, 0, v_size_x27_2471_);
v___x_2482_ = v___x_2453_;
goto v_reusejp_2481_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v_size_x27_2471_);
lean_ctor_set(v_reuseFailAlloc_2483_, 1, v_val_2480_);
v___x_2482_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2481_;
}
v_reusejp_2481_:
{
return v___x_2482_;
}
}
else
{
lean_object* v___x_2485_; 
if (v_isShared_2454_ == 0)
{
lean_ctor_set(v___x_2453_, 1, v_buckets_x27_2473_);
lean_ctor_set(v___x_2453_, 0, v_size_x27_2471_);
v___x_2485_ = v___x_2453_;
goto v_reusejp_2484_;
}
else
{
lean_object* v_reuseFailAlloc_2486_; 
v_reuseFailAlloc_2486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2486_, 0, v_size_x27_2471_);
lean_ctor_set(v_reuseFailAlloc_2486_, 1, v_buckets_x27_2473_);
v___x_2485_ = v_reuseFailAlloc_2486_;
goto v_reusejp_2484_;
}
v_reusejp_2484_:
{
return v___x_2485_;
}
}
}
else
{
lean_object* v___x_2487_; lean_object* v_buckets_x27_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2492_; 
lean_inc(v_bkt_2468_);
v___x_2487_ = lean_box(0);
v_buckets_x27_2488_ = lean_array_uset(v_buckets_2451_, v___x_2467_, v___x_2487_);
v___x_2489_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(v_a_2448_, v_b_2449_, v_bkt_2468_);
v___x_2490_ = lean_array_uset(v_buckets_x27_2488_, v___x_2467_, v___x_2489_);
if (v_isShared_2454_ == 0)
{
lean_ctor_set(v___x_2453_, 1, v___x_2490_);
v___x_2492_ = v___x_2453_;
goto v_reusejp_2491_;
}
else
{
lean_object* v_reuseFailAlloc_2493_; 
v_reuseFailAlloc_2493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2493_, 0, v_size_2450_);
lean_ctor_set(v_reuseFailAlloc_2493_, 1, v___x_2490_);
v___x_2492_ = v_reuseFailAlloc_2493_;
goto v_reusejp_2491_;
}
v_reusejp_2491_:
{
return v___x_2492_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith(lean_object* v_f_2495_, lean_object* v_formatterName_2496_, lean_object* v_stx_2497_, lean_object* v_a_2498_, lean_object* v_a_2499_){
_start:
{
lean_object* v___y_2501_; lean_object* v_a_2513_; lean_object* v_a_2514_; lean_object* v___x_2550_; 
lean_inc_ref(v_a_2498_);
lean_inc(v_stx_2497_);
v___x_2550_ = lean_apply_3(v_f_2495_, v_stx_2497_, v_a_2498_, v_a_2499_);
if (lean_obj_tag(v___x_2550_) == 0)
{
lean_object* v_a_2551_; lean_object* v_a_2552_; lean_object* v___x_2553_; 
v_a_2551_ = lean_ctor_get(v___x_2550_, 0);
lean_inc(v_a_2551_);
v_a_2552_ = lean_ctor_get(v___x_2550_, 1);
lean_inc(v_a_2552_);
lean_dec_ref_known(v___x_2550_, 2);
v___x_2553_ = l_Lean_Fmt_TaggedDoc_tag___redArg(v_a_2551_, v_stx_2497_, v_a_2552_);
if (lean_obj_tag(v___x_2553_) == 0)
{
lean_object* v_a_2554_; lean_object* v_a_2555_; lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_2579_; 
lean_dec(v_stx_2497_);
lean_dec(v_formatterName_2496_);
v_a_2554_ = lean_ctor_get(v___x_2553_, 1);
v_a_2555_ = lean_ctor_get(v___x_2553_, 0);
v_isSharedCheck_2579_ = !lean_is_exclusive(v___x_2553_);
if (v_isSharedCheck_2579_ == 0)
{
v___x_2557_ = v___x_2553_;
v_isShared_2558_ = v_isSharedCheck_2579_;
goto v_resetjp_2556_;
}
else
{
lean_inc(v_a_2554_);
lean_inc(v_a_2555_);
lean_dec(v___x_2553_);
v___x_2557_ = lean_box(0);
v_isShared_2558_ = v_isSharedCheck_2579_;
goto v_resetjp_2556_;
}
v_resetjp_2556_:
{
lean_object* v_toBacktrackableState_2559_; lean_object* v_shareCommonState_2560_; lean_object* v_freshTagId_2561_; lean_object* v_missingFormatters_2562_; lean_object* v_partialFormatters_2563_; lean_object* v_missingChoiceResolutions_2564_; lean_object* v___x_2566_; uint8_t v_isShared_2567_; uint8_t v_isSharedCheck_2578_; 
v_toBacktrackableState_2559_ = lean_ctor_get(v_a_2554_, 0);
v_shareCommonState_2560_ = lean_ctor_get(v_a_2554_, 1);
v_freshTagId_2561_ = lean_ctor_get(v_a_2554_, 2);
v_missingFormatters_2562_ = lean_ctor_get(v_a_2554_, 3);
v_partialFormatters_2563_ = lean_ctor_get(v_a_2554_, 4);
v_missingChoiceResolutions_2564_ = lean_ctor_get(v_a_2554_, 5);
v_isSharedCheck_2578_ = !lean_is_exclusive(v_a_2554_);
if (v_isSharedCheck_2578_ == 0)
{
v___x_2566_ = v_a_2554_;
v_isShared_2567_ = v_isSharedCheck_2578_;
goto v_resetjp_2565_;
}
else
{
lean_inc(v_missingChoiceResolutions_2564_);
lean_inc(v_partialFormatters_2563_);
lean_inc(v_missingFormatters_2562_);
lean_inc(v_freshTagId_2561_);
lean_inc(v_shareCommonState_2560_);
lean_inc(v_toBacktrackableState_2559_);
lean_dec(v_a_2554_);
v___x_2566_ = lean_box(0);
v_isShared_2567_ = v_isSharedCheck_2578_;
goto v_resetjp_2565_;
}
v_resetjp_2565_:
{
lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v_fst_2570_; lean_object* v_snd_2571_; lean_object* v___x_2573_; 
v___x_2568_ = l_Lean_ShareCommon_objectFactory;
v___x_2569_ = lean_state_sharecommon(v___x_2568_, v_shareCommonState_2560_, v_a_2555_);
v_fst_2570_ = lean_ctor_get(v___x_2569_, 0);
lean_inc(v_fst_2570_);
v_snd_2571_ = lean_ctor_get(v___x_2569_, 1);
lean_inc(v_snd_2571_);
lean_dec_ref(v___x_2569_);
if (v_isShared_2567_ == 0)
{
lean_ctor_set(v___x_2566_, 1, v_snd_2571_);
v___x_2573_ = v___x_2566_;
goto v_reusejp_2572_;
}
else
{
lean_object* v_reuseFailAlloc_2577_; 
v_reuseFailAlloc_2577_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2577_, 0, v_toBacktrackableState_2559_);
lean_ctor_set(v_reuseFailAlloc_2577_, 1, v_snd_2571_);
lean_ctor_set(v_reuseFailAlloc_2577_, 2, v_freshTagId_2561_);
lean_ctor_set(v_reuseFailAlloc_2577_, 3, v_missingFormatters_2562_);
lean_ctor_set(v_reuseFailAlloc_2577_, 4, v_partialFormatters_2563_);
lean_ctor_set(v_reuseFailAlloc_2577_, 5, v_missingChoiceResolutions_2564_);
v___x_2573_ = v_reuseFailAlloc_2577_;
goto v_reusejp_2572_;
}
v_reusejp_2572_:
{
lean_object* v___x_2575_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 1, v___x_2573_);
lean_ctor_set(v___x_2557_, 0, v_fst_2570_);
v___x_2575_ = v___x_2557_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2576_; 
v_reuseFailAlloc_2576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2576_, 0, v_fst_2570_);
lean_ctor_set(v_reuseFailAlloc_2576_, 1, v___x_2573_);
v___x_2575_ = v_reuseFailAlloc_2576_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
return v___x_2575_;
}
}
}
}
}
else
{
lean_object* v_a_2580_; lean_object* v_a_2581_; 
v_a_2580_ = lean_ctor_get(v___x_2553_, 0);
lean_inc(v_a_2580_);
v_a_2581_ = lean_ctor_get(v___x_2553_, 1);
lean_inc(v_a_2581_);
lean_dec_ref_known(v___x_2553_, 2);
v_a_2513_ = v_a_2580_;
v_a_2514_ = v_a_2581_;
goto v___jp_2512_;
}
}
else
{
lean_object* v_a_2582_; lean_object* v_a_2583_; 
v_a_2582_ = lean_ctor_get(v___x_2550_, 0);
lean_inc(v_a_2582_);
v_a_2583_ = lean_ctor_get(v___x_2550_, 1);
lean_inc(v_a_2583_);
lean_dec_ref_known(v___x_2550_, 2);
v_a_2513_ = v_a_2582_;
v_a_2514_ = v_a_2583_;
goto v___jp_2512_;
}
v___jp_2500_:
{
lean_object* v_a_2502_; lean_object* v_a_2503_; lean_object* v___x_2505_; uint8_t v_isShared_2506_; uint8_t v_isSharedCheck_2511_; 
v_a_2502_ = lean_ctor_get(v___y_2501_, 0);
v_a_2503_ = lean_ctor_get(v___y_2501_, 1);
v_isSharedCheck_2511_ = !lean_is_exclusive(v___y_2501_);
if (v_isSharedCheck_2511_ == 0)
{
v___x_2505_ = v___y_2501_;
v_isShared_2506_ = v_isSharedCheck_2511_;
goto v_resetjp_2504_;
}
else
{
lean_inc(v_a_2503_);
lean_inc(v_a_2502_);
lean_dec(v___y_2501_);
v___x_2505_ = lean_box(0);
v_isShared_2506_ = v_isSharedCheck_2511_;
goto v_resetjp_2504_;
}
v_resetjp_2504_:
{
lean_object* v_a_2507_; lean_object* v___x_2509_; 
v_a_2507_ = lean_ctor_get(v_a_2502_, 0);
lean_inc(v_a_2507_);
lean_dec(v_a_2502_);
if (v_isShared_2506_ == 0)
{
lean_ctor_set(v___x_2505_, 0, v_a_2507_);
v___x_2509_ = v___x_2505_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v_a_2507_);
lean_ctor_set(v_reuseFailAlloc_2510_, 1, v_a_2503_);
v___x_2509_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
return v___x_2509_;
}
}
}
v___jp_2512_:
{
if (lean_obj_tag(v_a_2513_) == 0)
{
uint8_t v_err_2515_; 
v_err_2515_ = lean_ctor_get_uint8(v_a_2513_, 0);
if (v_err_2515_ == 0)
{
uint8_t v___x_2516_; lean_object* v___x_2517_; 
lean_dec_ref_known(v_a_2513_, 0);
v___x_2516_ = 1;
lean_inc(v_stx_2497_);
v___x_2517_ = l_Lean_Fmt_fmtRaw(v___x_2516_, v_stx_2497_, v_a_2498_, v_a_2514_);
if (lean_obj_tag(v___x_2517_) == 0)
{
lean_object* v_a_2518_; lean_object* v_a_2519_; lean_object* v___x_2521_; uint8_t v_isShared_2522_; uint8_t v_isSharedCheck_2547_; 
v_a_2518_ = lean_ctor_get(v___x_2517_, 0);
v_a_2519_ = lean_ctor_get(v___x_2517_, 1);
v_isSharedCheck_2547_ = !lean_is_exclusive(v___x_2517_);
if (v_isSharedCheck_2547_ == 0)
{
v___x_2521_ = v___x_2517_;
v_isShared_2522_ = v_isSharedCheck_2547_;
goto v_resetjp_2520_;
}
else
{
lean_inc(v_a_2519_);
lean_inc(v_a_2518_);
lean_dec(v___x_2517_);
v___x_2521_ = lean_box(0);
v_isShared_2522_ = v_isSharedCheck_2547_;
goto v_resetjp_2520_;
}
v_resetjp_2520_:
{
uint8_t v___x_2523_; lean_object* v___x_2524_; 
v___x_2523_ = 0;
v___x_2524_ = l_Lean_Syntax_getRange_x3f(v_stx_2497_, v___x_2523_);
if (lean_obj_tag(v___x_2524_) == 1)
{
lean_object* v_val_2525_; lean_object* v_toBacktrackableState_2526_; lean_object* v_shareCommonState_2527_; lean_object* v_freshTagId_2528_; lean_object* v_missingFormatters_2529_; lean_object* v_partialFormatters_2530_; lean_object* v_missingChoiceResolutions_2531_; lean_object* v___x_2533_; uint8_t v_isShared_2534_; uint8_t v_isSharedCheck_2544_; 
v_val_2525_ = lean_ctor_get(v___x_2524_, 0);
lean_inc(v_val_2525_);
lean_dec_ref_known(v___x_2524_, 1);
v_toBacktrackableState_2526_ = lean_ctor_get(v_a_2519_, 0);
v_shareCommonState_2527_ = lean_ctor_get(v_a_2519_, 1);
v_freshTagId_2528_ = lean_ctor_get(v_a_2519_, 2);
v_missingFormatters_2529_ = lean_ctor_get(v_a_2519_, 3);
v_partialFormatters_2530_ = lean_ctor_get(v_a_2519_, 4);
v_missingChoiceResolutions_2531_ = lean_ctor_get(v_a_2519_, 5);
v_isSharedCheck_2544_ = !lean_is_exclusive(v_a_2519_);
if (v_isSharedCheck_2544_ == 0)
{
v___x_2533_ = v_a_2519_;
v_isShared_2534_ = v_isSharedCheck_2544_;
goto v_resetjp_2532_;
}
else
{
lean_inc(v_missingChoiceResolutions_2531_);
lean_inc(v_partialFormatters_2530_);
lean_inc(v_missingFormatters_2529_);
lean_inc(v_freshTagId_2528_);
lean_inc(v_shareCommonState_2527_);
lean_inc(v_toBacktrackableState_2526_);
lean_dec(v_a_2519_);
v___x_2533_ = lean_box(0);
v_isShared_2534_ = v_isSharedCheck_2544_;
goto v_resetjp_2532_;
}
v_resetjp_2532_:
{
lean_object* v___x_2535_; lean_object* v___x_2537_; 
v___x_2535_ = lean_box(0);
if (v_isShared_2522_ == 0)
{
lean_ctor_set(v___x_2521_, 1, v_formatterName_2496_);
lean_ctor_set(v___x_2521_, 0, v_stx_2497_);
v___x_2537_ = v___x_2521_;
goto v_reusejp_2536_;
}
else
{
lean_object* v_reuseFailAlloc_2543_; 
v_reuseFailAlloc_2543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2543_, 0, v_stx_2497_);
lean_ctor_set(v_reuseFailAlloc_2543_, 1, v_formatterName_2496_);
v___x_2537_ = v_reuseFailAlloc_2543_;
goto v_reusejp_2536_;
}
v_reusejp_2536_:
{
lean_object* v___x_2538_; lean_object* v___x_2540_; 
v___x_2538_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_partialFormatters_2530_, v_val_2525_, v___x_2537_);
if (v_isShared_2534_ == 0)
{
lean_ctor_set(v___x_2533_, 4, v___x_2538_);
v___x_2540_ = v___x_2533_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v_toBacktrackableState_2526_);
lean_ctor_set(v_reuseFailAlloc_2542_, 1, v_shareCommonState_2527_);
lean_ctor_set(v_reuseFailAlloc_2542_, 2, v_freshTagId_2528_);
lean_ctor_set(v_reuseFailAlloc_2542_, 3, v_missingFormatters_2529_);
lean_ctor_set(v_reuseFailAlloc_2542_, 4, v___x_2538_);
lean_ctor_set(v_reuseFailAlloc_2542_, 5, v_missingChoiceResolutions_2531_);
v___x_2540_ = v_reuseFailAlloc_2542_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
lean_object* v___x_2541_; 
v___x_2541_ = l_Lean_Fmt_fmtWith___lam__0(v_a_2518_, v___x_2535_, v_a_2498_, v___x_2540_);
v___y_2501_ = v___x_2541_;
goto v___jp_2500_;
}
}
}
}
else
{
lean_object* v___x_2545_; lean_object* v___x_2546_; 
lean_dec(v___x_2524_);
lean_del_object(v___x_2521_);
lean_dec(v_stx_2497_);
lean_dec(v_formatterName_2496_);
v___x_2545_ = lean_box(0);
v___x_2546_ = l_Lean_Fmt_fmtWith___lam__0(v_a_2518_, v___x_2545_, v_a_2498_, v_a_2519_);
v___y_2501_ = v___x_2546_;
goto v___jp_2500_;
}
}
}
else
{
lean_dec(v_stx_2497_);
lean_dec(v_formatterName_2496_);
return v___x_2517_;
}
}
else
{
lean_object* v___x_2548_; 
lean_dec(v_stx_2497_);
lean_dec(v_formatterName_2496_);
v___x_2548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2548_, 0, v_a_2513_);
lean_ctor_set(v___x_2548_, 1, v_a_2514_);
return v___x_2548_;
}
}
else
{
lean_object* v___x_2549_; 
lean_dec(v_stx_2497_);
lean_dec(v_formatterName_2496_);
v___x_2549_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2549_, 0, v_a_2513_);
lean_ctor_set(v___x_2549_, 1, v_a_2514_);
return v___x_2549_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___boxed(lean_object* v_f_2584_, lean_object* v_formatterName_2585_, lean_object* v_stx_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_){
_start:
{
lean_object* v_res_2589_; 
v_res_2589_ = l_Lean_Fmt_fmtWith(v_f_2584_, v_formatterName_2585_, v_stx_2586_, v_a_2587_, v_a_2588_);
lean_dec_ref(v_a_2587_);
return v_res_2589_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0(lean_object* v_00_u03b2_2590_, lean_object* v_m_2591_, lean_object* v_a_2592_, lean_object* v_b_2593_){
_start:
{
lean_object* v___x_2594_; 
v___x_2594_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_m_2591_, v_a_2592_, v_b_2593_);
return v___x_2594_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0(lean_object* v_00_u03b2_2595_, lean_object* v_a_2596_, lean_object* v_x_2597_){
_start:
{
uint8_t v___x_2598_; 
v___x_2598_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(v_a_2596_, v_x_2597_);
return v___x_2598_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2599_, lean_object* v_a_2600_, lean_object* v_x_2601_){
_start:
{
uint8_t v_res_2602_; lean_object* v_r_2603_; 
v_res_2602_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0(v_00_u03b2_2599_, v_a_2600_, v_x_2601_);
lean_dec(v_x_2601_);
lean_dec_ref(v_a_2600_);
v_r_2603_ = lean_box(v_res_2602_);
return v_r_2603_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1(lean_object* v_00_u03b2_2604_, lean_object* v_data_2605_){
_start:
{
lean_object* v___x_2606_; 
v___x_2606_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1___redArg(v_data_2605_);
return v___x_2606_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2(lean_object* v_00_u03b2_2607_, lean_object* v_a_2608_, lean_object* v_b_2609_, lean_object* v_x_2610_){
_start:
{
lean_object* v___x_2611_; 
v___x_2611_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(v_a_2608_, v_b_2609_, v_x_2610_);
return v___x_2611_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2612_, lean_object* v_i_2613_, lean_object* v_source_2614_, lean_object* v_target_2615_){
_start:
{
lean_object* v___x_2616_; 
v___x_2616_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(v_i_2613_, v_source_2614_, v_target_2615_);
return v___x_2616_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2617_, lean_object* v_x_2618_, lean_object* v_x_2619_){
_start:
{
lean_object* v___x_2620_; 
v___x_2620_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(v_x_2618_, v_x_2619_);
return v___x_2620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0(lean_object* v_a_2624_, lean_object* v_kind_2625_, lean_object* v_as_2626_, size_t v_sz_2627_, size_t v_i_2628_, lean_object* v_b_2629_){
_start:
{
uint8_t v___x_2630_; 
v___x_2630_ = lean_usize_dec_lt(v_i_2628_, v_sz_2627_);
if (v___x_2630_ == 0)
{
lean_dec(v_kind_2625_);
lean_inc_ref(v_b_2629_);
return v_b_2629_;
}
else
{
lean_object* v_a_2631_; lean_object* v_provider_2632_; lean_object* v___x_2634_; uint8_t v_isShared_2635_; uint8_t v_isSharedCheck_2648_; 
v_a_2631_ = lean_array_uget(v_as_2626_, v_i_2628_);
v_provider_2632_ = lean_ctor_get(v_a_2631_, 1);
v_isSharedCheck_2648_ = !lean_is_exclusive(v_a_2631_);
if (v_isSharedCheck_2648_ == 0)
{
lean_object* v_unused_2649_; 
v_unused_2649_ = lean_ctor_get(v_a_2631_, 0);
lean_dec(v_unused_2649_);
v___x_2634_ = v_a_2631_;
v_isShared_2635_ = v_isSharedCheck_2648_;
goto v_resetjp_2633_;
}
else
{
lean_inc(v_provider_2632_);
lean_dec(v_a_2631_);
v___x_2634_ = lean_box(0);
v_isShared_2635_ = v_isSharedCheck_2648_;
goto v_resetjp_2633_;
}
v_resetjp_2633_:
{
lean_object* v_env_2636_; lean_object* v_opts_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; 
v_env_2636_ = lean_ctor_get(v_a_2624_, 0);
v_opts_2637_ = lean_ctor_get(v_a_2624_, 3);
v___x_2638_ = lean_box(0);
lean_inc(v_kind_2625_);
lean_inc_ref(v_opts_2637_);
lean_inc_ref(v_env_2636_);
v___x_2639_ = lean_apply_3(v_provider_2632_, v_env_2636_, v_opts_2637_, v_kind_2625_);
if (lean_obj_tag(v___x_2639_) == 1)
{
lean_object* v___x_2640_; lean_object* v___x_2642_; 
lean_dec(v_kind_2625_);
v___x_2640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2640_, 0, v___x_2639_);
if (v_isShared_2635_ == 0)
{
lean_ctor_set(v___x_2634_, 1, v___x_2638_);
lean_ctor_set(v___x_2634_, 0, v___x_2640_);
v___x_2642_ = v___x_2634_;
goto v_reusejp_2641_;
}
else
{
lean_object* v_reuseFailAlloc_2643_; 
v_reuseFailAlloc_2643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2643_, 0, v___x_2640_);
lean_ctor_set(v_reuseFailAlloc_2643_, 1, v___x_2638_);
v___x_2642_ = v_reuseFailAlloc_2643_;
goto v_reusejp_2641_;
}
v_reusejp_2641_:
{
return v___x_2642_;
}
}
else
{
lean_object* v___x_2644_; size_t v___x_2645_; size_t v___x_2646_; 
lean_dec(v___x_2639_);
lean_del_object(v___x_2634_);
v___x_2644_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___closed__0));
v___x_2645_ = ((size_t)1ULL);
v___x_2646_ = lean_usize_add(v_i_2628_, v___x_2645_);
v_i_2628_ = v___x_2646_;
v_b_2629_ = v___x_2644_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___boxed(lean_object* v_a_2650_, lean_object* v_kind_2651_, lean_object* v_as_2652_, lean_object* v_sz_2653_, lean_object* v_i_2654_, lean_object* v_b_2655_){
_start:
{
size_t v_sz_boxed_2656_; size_t v_i_boxed_2657_; lean_object* v_res_2658_; 
v_sz_boxed_2656_ = lean_unbox_usize(v_sz_2653_);
lean_dec(v_sz_2653_);
v_i_boxed_2657_ = lean_unbox_usize(v_i_2654_);
lean_dec(v_i_2654_);
v_res_2658_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0(v_a_2650_, v_kind_2651_, v_as_2652_, v_sz_boxed_2656_, v_i_boxed_2657_, v_b_2655_);
lean_dec_ref(v_b_2655_);
lean_dec_ref(v_as_2652_);
lean_dec_ref(v_a_2650_);
return v_res_2658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getFormatterForKind_x3f(lean_object* v_kind_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_){
_start:
{
lean_object* v_env_2662_; lean_object* v___x_2663_; lean_object* v___x_2664_; lean_object* v___x_2665_; size_t v_sz_2666_; size_t v___x_2667_; lean_object* v___x_2668_; lean_object* v_fst_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2680_; 
v_env_2662_ = lean_ctor_get(v_a_2660_, 0);
lean_inc_ref(v_env_2662_);
v___x_2663_ = l_Lean_Fmt_getFmtProviders(v_env_2662_);
v___x_2664_ = lean_box(0);
v___x_2665_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___closed__0));
v_sz_2666_ = lean_array_size(v___x_2663_);
v___x_2667_ = ((size_t)0ULL);
v___x_2668_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0(v_a_2660_, v_kind_2659_, v___x_2663_, v_sz_2666_, v___x_2667_, v___x_2665_);
lean_dec_ref(v___x_2663_);
v_fst_2669_ = lean_ctor_get(v___x_2668_, 0);
v_isSharedCheck_2680_ = !lean_is_exclusive(v___x_2668_);
if (v_isSharedCheck_2680_ == 0)
{
lean_object* v_unused_2681_; 
v_unused_2681_ = lean_ctor_get(v___x_2668_, 1);
lean_dec(v_unused_2681_);
v___x_2671_ = v___x_2668_;
v_isShared_2672_ = v_isSharedCheck_2680_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_fst_2669_);
lean_dec(v___x_2668_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2680_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
if (lean_obj_tag(v_fst_2669_) == 0)
{
lean_object* v___x_2674_; 
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 1, v_a_2661_);
lean_ctor_set(v___x_2671_, 0, v___x_2664_);
v___x_2674_ = v___x_2671_;
goto v_reusejp_2673_;
}
else
{
lean_object* v_reuseFailAlloc_2675_; 
v_reuseFailAlloc_2675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2675_, 0, v___x_2664_);
lean_ctor_set(v_reuseFailAlloc_2675_, 1, v_a_2661_);
v___x_2674_ = v_reuseFailAlloc_2675_;
goto v_reusejp_2673_;
}
v_reusejp_2673_:
{
return v___x_2674_;
}
}
else
{
lean_object* v_val_2676_; lean_object* v___x_2678_; 
v_val_2676_ = lean_ctor_get(v_fst_2669_, 0);
lean_inc(v_val_2676_);
lean_dec_ref_known(v_fst_2669_, 1);
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 1, v_a_2661_);
lean_ctor_set(v___x_2671_, 0, v_val_2676_);
v___x_2678_ = v___x_2671_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2679_; 
v_reuseFailAlloc_2679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2679_, 0, v_val_2676_);
lean_ctor_set(v_reuseFailAlloc_2679_, 1, v_a_2661_);
v___x_2678_ = v_reuseFailAlloc_2679_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
return v___x_2678_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getFormatterForKind_x3f___boxed(lean_object* v_kind_2682_, lean_object* v_a_2683_, lean_object* v_a_2684_){
_start:
{
lean_object* v_res_2685_; 
v_res_2685_ = l_Lean_Fmt_getFormatterForKind_x3f(v_kind_2682_, v_a_2683_, v_a_2684_);
lean_dec_ref(v_a_2683_);
return v_res_2685_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt(lean_object* v_stx_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_){
_start:
{
switch(lean_obj_tag(v_stx_2686_))
{
case 0:
{
lean_object* v___x_2689_; lean_object* v___x_2690_; 
v___x_2689_ = l_Lean_Fmt_TaggedDoc_failure;
v___x_2690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2690_, 0, v___x_2689_);
lean_ctor_set(v___x_2690_, 1, v_a_2688_);
return v___x_2690_;
}
case 1:
{
lean_object* v_kind_2691_; lean_object* v___x_2692_; lean_object* v_a_2693_; 
lean_inc_ref(v_stx_2686_);
v_kind_2691_ = l_Lean_Syntax_getKind(v_stx_2686_);
lean_inc(v_kind_2691_);
v___x_2692_ = l_Lean_Fmt_getFormatterForKind_x3f(v_kind_2691_, v_a_2687_, v_a_2688_);
v_a_2693_ = lean_ctor_get(v___x_2692_, 0);
if (lean_obj_tag(v_a_2693_) == 1)
{
lean_object* v_val_2694_; lean_object* v_a_2695_; lean_object* v_fst_2696_; lean_object* v_snd_2697_; lean_object* v___x_2698_; 
lean_dec(v_kind_2691_);
v_val_2694_ = lean_ctor_get(v_a_2693_, 0);
lean_inc(v_val_2694_);
v_a_2695_ = lean_ctor_get(v___x_2692_, 1);
lean_inc(v_a_2695_);
lean_dec_ref(v___x_2692_);
v_fst_2696_ = lean_ctor_get(v_val_2694_, 0);
lean_inc(v_fst_2696_);
v_snd_2697_ = lean_ctor_get(v_val_2694_, 1);
lean_inc(v_snd_2697_);
lean_dec(v_val_2694_);
v___x_2698_ = l_Lean_Fmt_fmtWith(v_snd_2697_, v_fst_2696_, v_stx_2686_, v_a_2687_, v_a_2695_);
return v___x_2698_;
}
else
{
lean_object* v_a_2699_; uint8_t v___x_2700_; lean_object* v___x_2701_; 
v_a_2699_ = lean_ctor_get(v___x_2692_, 1);
lean_inc(v_a_2699_);
lean_dec_ref(v___x_2692_);
v___x_2700_ = 1;
lean_inc_ref(v_stx_2686_);
v___x_2701_ = l_Lean_Fmt_fmtRaw(v___x_2700_, v_stx_2686_, v_a_2687_, v_a_2699_);
if (lean_obj_tag(v___x_2701_) == 0)
{
lean_object* v_a_2702_; lean_object* v_a_2703_; uint8_t v___x_2704_; lean_object* v___x_2705_; 
v_a_2702_ = lean_ctor_get(v___x_2701_, 0);
v_a_2703_ = lean_ctor_get(v___x_2701_, 1);
lean_inc(v_a_2703_);
v___x_2704_ = 0;
v___x_2705_ = l_Lean_Syntax_getRange_x3f(v_stx_2686_, v___x_2704_);
lean_dec_ref_known(v_stx_2686_, 3);
if (lean_obj_tag(v___x_2705_) == 1)
{
lean_object* v___x_2707_; uint8_t v_isShared_2708_; uint8_t v_isSharedCheck_2727_; 
lean_inc(v_a_2702_);
v_isSharedCheck_2727_ = !lean_is_exclusive(v___x_2701_);
if (v_isSharedCheck_2727_ == 0)
{
lean_object* v_unused_2728_; lean_object* v_unused_2729_; 
v_unused_2728_ = lean_ctor_get(v___x_2701_, 1);
lean_dec(v_unused_2728_);
v_unused_2729_ = lean_ctor_get(v___x_2701_, 0);
lean_dec(v_unused_2729_);
v___x_2707_ = v___x_2701_;
v_isShared_2708_ = v_isSharedCheck_2727_;
goto v_resetjp_2706_;
}
else
{
lean_dec(v___x_2701_);
v___x_2707_ = lean_box(0);
v_isShared_2708_ = v_isSharedCheck_2727_;
goto v_resetjp_2706_;
}
v_resetjp_2706_:
{
lean_object* v_val_2709_; lean_object* v_toBacktrackableState_2710_; lean_object* v_shareCommonState_2711_; lean_object* v_freshTagId_2712_; lean_object* v_missingFormatters_2713_; lean_object* v_partialFormatters_2714_; lean_object* v_missingChoiceResolutions_2715_; lean_object* v___x_2717_; uint8_t v_isShared_2718_; uint8_t v_isSharedCheck_2726_; 
v_val_2709_ = lean_ctor_get(v___x_2705_, 0);
lean_inc(v_val_2709_);
lean_dec_ref_known(v___x_2705_, 1);
v_toBacktrackableState_2710_ = lean_ctor_get(v_a_2703_, 0);
v_shareCommonState_2711_ = lean_ctor_get(v_a_2703_, 1);
v_freshTagId_2712_ = lean_ctor_get(v_a_2703_, 2);
v_missingFormatters_2713_ = lean_ctor_get(v_a_2703_, 3);
v_partialFormatters_2714_ = lean_ctor_get(v_a_2703_, 4);
v_missingChoiceResolutions_2715_ = lean_ctor_get(v_a_2703_, 5);
v_isSharedCheck_2726_ = !lean_is_exclusive(v_a_2703_);
if (v_isSharedCheck_2726_ == 0)
{
v___x_2717_ = v_a_2703_;
v_isShared_2718_ = v_isSharedCheck_2726_;
goto v_resetjp_2716_;
}
else
{
lean_inc(v_missingChoiceResolutions_2715_);
lean_inc(v_partialFormatters_2714_);
lean_inc(v_missingFormatters_2713_);
lean_inc(v_freshTagId_2712_);
lean_inc(v_shareCommonState_2711_);
lean_inc(v_toBacktrackableState_2710_);
lean_dec(v_a_2703_);
v___x_2717_ = lean_box(0);
v_isShared_2718_ = v_isSharedCheck_2726_;
goto v_resetjp_2716_;
}
v_resetjp_2716_:
{
lean_object* v___x_2719_; lean_object* v___x_2721_; 
v___x_2719_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_missingFormatters_2713_, v_val_2709_, v_kind_2691_);
if (v_isShared_2718_ == 0)
{
lean_ctor_set(v___x_2717_, 3, v___x_2719_);
v___x_2721_ = v___x_2717_;
goto v_reusejp_2720_;
}
else
{
lean_object* v_reuseFailAlloc_2725_; 
v_reuseFailAlloc_2725_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2725_, 0, v_toBacktrackableState_2710_);
lean_ctor_set(v_reuseFailAlloc_2725_, 1, v_shareCommonState_2711_);
lean_ctor_set(v_reuseFailAlloc_2725_, 2, v_freshTagId_2712_);
lean_ctor_set(v_reuseFailAlloc_2725_, 3, v___x_2719_);
lean_ctor_set(v_reuseFailAlloc_2725_, 4, v_partialFormatters_2714_);
lean_ctor_set(v_reuseFailAlloc_2725_, 5, v_missingChoiceResolutions_2715_);
v___x_2721_ = v_reuseFailAlloc_2725_;
goto v_reusejp_2720_;
}
v_reusejp_2720_:
{
lean_object* v___x_2723_; 
if (v_isShared_2708_ == 0)
{
lean_ctor_set(v___x_2707_, 1, v___x_2721_);
v___x_2723_ = v___x_2707_;
goto v_reusejp_2722_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v_a_2702_);
lean_ctor_set(v_reuseFailAlloc_2724_, 1, v___x_2721_);
v___x_2723_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2722_;
}
v_reusejp_2722_:
{
return v___x_2723_;
}
}
}
}
}
else
{
lean_dec(v___x_2705_);
lean_dec(v_a_2703_);
lean_dec(v_kind_2691_);
return v___x_2701_;
}
}
else
{
lean_dec_ref_known(v_stx_2686_, 3);
lean_dec(v_kind_2691_);
return v___x_2701_;
}
}
}
case 2:
{
lean_object* v_val_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; 
v_val_2730_ = lean_ctor_get(v_stx_2686_, 1);
lean_inc_ref(v_val_2730_);
v___x_2731_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(v_val_2730_);
v___x_2732_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_2731_, v_stx_2686_, v_a_2688_);
lean_dec_ref_known(v_stx_2686_, 2);
return v___x_2732_;
}
default: 
{
lean_object* v_rawVal_2733_; lean_object* v_str_2734_; lean_object* v_startPos_2735_; lean_object* v_stopPos_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; 
v_rawVal_2733_ = lean_ctor_get(v_stx_2686_, 1);
v_str_2734_ = lean_ctor_get(v_rawVal_2733_, 0);
v_startPos_2735_ = lean_ctor_get(v_rawVal_2733_, 1);
v_stopPos_2736_ = lean_ctor_get(v_rawVal_2733_, 2);
v___x_2737_ = lean_string_utf8_extract(v_str_2734_, v_startPos_2735_, v_stopPos_2736_);
v___x_2738_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(v___x_2737_);
v___x_2739_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_2738_, v_stx_2686_, v_a_2688_);
lean_dec_ref_known(v_stx_2686_, 4);
return v___x_2739_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt___boxed(lean_object* v_stx_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_){
_start:
{
lean_object* v_res_2743_; 
v_res_2743_ = l_Lean_Fmt_fmt(v_stx_2740_, v_a_2741_, v_a_2742_);
lean_dec_ref(v_a_2741_);
return v_res_2743_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(lean_object* v_x_2744_, lean_object* v_x_2745_){
_start:
{
lean_object* v_aPtr_2746_; lean_object* v_aPtr_2747_; lean_object* v_bPtr_2748_; lean_object* v_bPtr_2749_; size_t v_ptr_2750_; size_t v_ptr_2751_; uint8_t v___x_2752_; 
v_aPtr_2746_ = lean_ctor_get(v_x_2744_, 0);
v_aPtr_2747_ = lean_ctor_get(v_x_2745_, 0);
v_bPtr_2748_ = lean_ctor_get(v_x_2744_, 1);
v_bPtr_2749_ = lean_ctor_get(v_x_2745_, 1);
v_ptr_2750_ = lean_ctor_get_usize(v_aPtr_2746_, 1);
v_ptr_2751_ = lean_ctor_get_usize(v_aPtr_2747_, 1);
v___x_2752_ = lean_usize_dec_eq(v_ptr_2750_, v_ptr_2751_);
if (v___x_2752_ == 0)
{
return v___x_2752_;
}
else
{
size_t v_ptr_2753_; size_t v_ptr_2754_; uint8_t v___x_2755_; 
v_ptr_2753_ = lean_ctor_get_usize(v_bPtr_2748_, 1);
v_ptr_2754_ = lean_ctor_get_usize(v_bPtr_2749_, 1);
v___x_2755_ = lean_usize_dec_eq(v_ptr_2753_, v_ptr_2754_);
return v___x_2755_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9___boxed(lean_object* v_x_2756_, lean_object* v_x_2757_){
_start:
{
uint8_t v_res_2758_; lean_object* v_r_2759_; 
v_res_2758_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_x_2756_, v_x_2757_);
lean_dec_ref(v_x_2757_);
lean_dec_ref(v_x_2756_);
v_r_2759_ = lean_box(v_res_2758_);
return v_r_2759_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(lean_object* v_a_2760_, lean_object* v_b_2761_, lean_object* v_x_2762_){
_start:
{
if (lean_obj_tag(v_x_2762_) == 0)
{
lean_dec(v_b_2761_);
lean_dec_ref(v_a_2760_);
return v_x_2762_;
}
else
{
lean_object* v_key_2763_; lean_object* v_value_2764_; lean_object* v_tail_2765_; lean_object* v___x_2767_; uint8_t v_isShared_2768_; uint8_t v_isSharedCheck_2777_; 
v_key_2763_ = lean_ctor_get(v_x_2762_, 0);
v_value_2764_ = lean_ctor_get(v_x_2762_, 1);
v_tail_2765_ = lean_ctor_get(v_x_2762_, 2);
v_isSharedCheck_2777_ = !lean_is_exclusive(v_x_2762_);
if (v_isSharedCheck_2777_ == 0)
{
v___x_2767_ = v_x_2762_;
v_isShared_2768_ = v_isSharedCheck_2777_;
goto v_resetjp_2766_;
}
else
{
lean_inc(v_tail_2765_);
lean_inc(v_value_2764_);
lean_inc(v_key_2763_);
lean_dec(v_x_2762_);
v___x_2767_ = lean_box(0);
v_isShared_2768_ = v_isSharedCheck_2777_;
goto v_resetjp_2766_;
}
v_resetjp_2766_:
{
uint8_t v___x_2769_; 
v___x_2769_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2763_, v_a_2760_);
if (v___x_2769_ == 0)
{
lean_object* v___x_2770_; lean_object* v___x_2772_; 
v___x_2770_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_2760_, v_b_2761_, v_tail_2765_);
if (v_isShared_2768_ == 0)
{
lean_ctor_set(v___x_2767_, 2, v___x_2770_);
v___x_2772_ = v___x_2767_;
goto v_reusejp_2771_;
}
else
{
lean_object* v_reuseFailAlloc_2773_; 
v_reuseFailAlloc_2773_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2773_, 0, v_key_2763_);
lean_ctor_set(v_reuseFailAlloc_2773_, 1, v_value_2764_);
lean_ctor_set(v_reuseFailAlloc_2773_, 2, v___x_2770_);
v___x_2772_ = v_reuseFailAlloc_2773_;
goto v_reusejp_2771_;
}
v_reusejp_2771_:
{
return v___x_2772_;
}
}
else
{
lean_object* v___x_2775_; 
lean_dec(v_value_2764_);
lean_dec(v_key_2763_);
if (v_isShared_2768_ == 0)
{
lean_ctor_set(v___x_2767_, 1, v_b_2761_);
lean_ctor_set(v___x_2767_, 0, v_a_2760_);
v___x_2775_ = v___x_2767_;
goto v_reusejp_2774_;
}
else
{
lean_object* v_reuseFailAlloc_2776_; 
v_reuseFailAlloc_2776_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2776_, 0, v_a_2760_);
lean_ctor_set(v_reuseFailAlloc_2776_, 1, v_b_2761_);
lean_ctor_set(v_reuseFailAlloc_2776_, 2, v_tail_2765_);
v___x_2775_ = v_reuseFailAlloc_2776_;
goto v_reusejp_2774_;
}
v_reusejp_2774_:
{
return v___x_2775_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(lean_object* v_x_2778_, lean_object* v_x_2779_){
_start:
{
if (lean_obj_tag(v_x_2779_) == 0)
{
return v_x_2778_;
}
else
{
lean_object* v_key_2780_; lean_object* v_value_2781_; lean_object* v_tail_2782_; lean_object* v___x_2784_; uint8_t v_isShared_2785_; uint8_t v_isSharedCheck_2805_; 
v_key_2780_ = lean_ctor_get(v_x_2779_, 0);
v_value_2781_ = lean_ctor_get(v_x_2779_, 1);
v_tail_2782_ = lean_ctor_get(v_x_2779_, 2);
v_isSharedCheck_2805_ = !lean_is_exclusive(v_x_2779_);
if (v_isSharedCheck_2805_ == 0)
{
v___x_2784_ = v_x_2779_;
v_isShared_2785_ = v_isSharedCheck_2805_;
goto v_resetjp_2783_;
}
else
{
lean_inc(v_tail_2782_);
lean_inc(v_value_2781_);
lean_inc(v_key_2780_);
lean_dec(v_x_2779_);
v___x_2784_ = lean_box(0);
v_isShared_2785_ = v_isSharedCheck_2805_;
goto v_resetjp_2783_;
}
v_resetjp_2783_:
{
lean_object* v___x_2786_; uint64_t v___x_2787_; uint64_t v___x_2788_; uint64_t v___x_2789_; uint64_t v_fold_2790_; uint64_t v___x_2791_; uint64_t v___x_2792_; uint64_t v___x_2793_; size_t v___x_2794_; size_t v___x_2795_; size_t v___x_2796_; size_t v___x_2797_; size_t v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2801_; 
v___x_2786_ = lean_array_get_size(v_x_2778_);
v___x_2787_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_key_2780_);
v___x_2788_ = 32ULL;
v___x_2789_ = lean_uint64_shift_right(v___x_2787_, v___x_2788_);
v_fold_2790_ = lean_uint64_xor(v___x_2787_, v___x_2789_);
v___x_2791_ = 16ULL;
v___x_2792_ = lean_uint64_shift_right(v_fold_2790_, v___x_2791_);
v___x_2793_ = lean_uint64_xor(v_fold_2790_, v___x_2792_);
v___x_2794_ = lean_uint64_to_usize(v___x_2793_);
v___x_2795_ = lean_usize_of_nat(v___x_2786_);
v___x_2796_ = ((size_t)1ULL);
v___x_2797_ = lean_usize_sub(v___x_2795_, v___x_2796_);
v___x_2798_ = lean_usize_land(v___x_2794_, v___x_2797_);
v___x_2799_ = lean_array_uget_borrowed(v_x_2778_, v___x_2798_);
lean_inc(v___x_2799_);
if (v_isShared_2785_ == 0)
{
lean_ctor_set(v___x_2784_, 2, v___x_2799_);
v___x_2801_ = v___x_2784_;
goto v_reusejp_2800_;
}
else
{
lean_object* v_reuseFailAlloc_2804_; 
v_reuseFailAlloc_2804_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2804_, 0, v_key_2780_);
lean_ctor_set(v_reuseFailAlloc_2804_, 1, v_value_2781_);
lean_ctor_set(v_reuseFailAlloc_2804_, 2, v___x_2799_);
v___x_2801_ = v_reuseFailAlloc_2804_;
goto v_reusejp_2800_;
}
v_reusejp_2800_:
{
lean_object* v___x_2802_; 
v___x_2802_ = lean_array_uset(v_x_2778_, v___x_2798_, v___x_2801_);
v_x_2778_ = v___x_2802_;
v_x_2779_ = v_tail_2782_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(lean_object* v_i_2806_, lean_object* v_source_2807_, lean_object* v_target_2808_){
_start:
{
lean_object* v___x_2809_; uint8_t v___x_2810_; 
v___x_2809_ = lean_array_get_size(v_source_2807_);
v___x_2810_ = lean_nat_dec_lt(v_i_2806_, v___x_2809_);
if (v___x_2810_ == 0)
{
lean_dec_ref(v_source_2807_);
lean_dec(v_i_2806_);
return v_target_2808_;
}
else
{
lean_object* v_es_2811_; lean_object* v___x_2812_; lean_object* v_source_2813_; lean_object* v_target_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; 
v_es_2811_ = lean_array_fget(v_source_2807_, v_i_2806_);
v___x_2812_ = lean_box(0);
v_source_2813_ = lean_array_fset(v_source_2807_, v_i_2806_, v___x_2812_);
v_target_2814_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(v_target_2808_, v_es_2811_);
v___x_2815_ = lean_unsigned_to_nat(1u);
v___x_2816_ = lean_nat_add(v_i_2806_, v___x_2815_);
lean_dec(v_i_2806_);
v_i_2806_ = v___x_2816_;
v_source_2807_ = v_source_2813_;
v_target_2808_ = v_target_2814_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(lean_object* v_data_2818_){
_start:
{
lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v_nbuckets_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; 
v___x_2819_ = lean_array_get_size(v_data_2818_);
v___x_2820_ = lean_unsigned_to_nat(2u);
v_nbuckets_2821_ = lean_nat_mul(v___x_2819_, v___x_2820_);
v___x_2822_ = lean_unsigned_to_nat(0u);
v___x_2823_ = lean_box(0);
v___x_2824_ = lean_mk_array(v_nbuckets_2821_, v___x_2823_);
v___x_2825_ = lean_array_propagate_mark(v_data_2818_, v___x_2824_);
v___x_2826_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(v___x_2822_, v_data_2818_, v___x_2825_);
return v___x_2826_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(lean_object* v_a_2827_, lean_object* v_x_2828_){
_start:
{
if (lean_obj_tag(v_x_2828_) == 0)
{
uint8_t v___x_2829_; 
v___x_2829_ = 0;
return v___x_2829_;
}
else
{
lean_object* v_key_2830_; lean_object* v_tail_2831_; uint8_t v___x_2832_; 
v_key_2830_ = lean_ctor_get(v_x_2828_, 0);
v_tail_2831_ = lean_ctor_get(v_x_2828_, 2);
v___x_2832_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2830_, v_a_2827_);
if (v___x_2832_ == 0)
{
v_x_2828_ = v_tail_2831_;
goto _start;
}
else
{
return v___x_2832_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg___boxed(lean_object* v_a_2834_, lean_object* v_x_2835_){
_start:
{
uint8_t v_res_2836_; lean_object* v_r_2837_; 
v_res_2836_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_2834_, v_x_2835_);
lean_dec(v_x_2835_);
lean_dec_ref(v_a_2834_);
v_r_2837_ = lean_box(v_res_2836_);
return v_r_2837_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(lean_object* v_m_2838_, lean_object* v_a_2839_, lean_object* v_b_2840_){
_start:
{
lean_object* v_size_2841_; lean_object* v_buckets_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2885_; 
v_size_2841_ = lean_ctor_get(v_m_2838_, 0);
v_buckets_2842_ = lean_ctor_get(v_m_2838_, 1);
v_isSharedCheck_2885_ = !lean_is_exclusive(v_m_2838_);
if (v_isSharedCheck_2885_ == 0)
{
v___x_2844_ = v_m_2838_;
v_isShared_2845_ = v_isSharedCheck_2885_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_buckets_2842_);
lean_inc(v_size_2841_);
lean_dec(v_m_2838_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2885_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v___x_2846_; uint64_t v___x_2847_; uint64_t v___x_2848_; uint64_t v___x_2849_; uint64_t v_fold_2850_; uint64_t v___x_2851_; uint64_t v___x_2852_; uint64_t v___x_2853_; size_t v___x_2854_; size_t v___x_2855_; size_t v___x_2856_; size_t v___x_2857_; size_t v___x_2858_; lean_object* v_bkt_2859_; uint8_t v___x_2860_; 
v___x_2846_ = lean_array_get_size(v_buckets_2842_);
v___x_2847_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_a_2839_);
v___x_2848_ = 32ULL;
v___x_2849_ = lean_uint64_shift_right(v___x_2847_, v___x_2848_);
v_fold_2850_ = lean_uint64_xor(v___x_2847_, v___x_2849_);
v___x_2851_ = 16ULL;
v___x_2852_ = lean_uint64_shift_right(v_fold_2850_, v___x_2851_);
v___x_2853_ = lean_uint64_xor(v_fold_2850_, v___x_2852_);
v___x_2854_ = lean_uint64_to_usize(v___x_2853_);
v___x_2855_ = lean_usize_of_nat(v___x_2846_);
v___x_2856_ = ((size_t)1ULL);
v___x_2857_ = lean_usize_sub(v___x_2855_, v___x_2856_);
v___x_2858_ = lean_usize_land(v___x_2854_, v___x_2857_);
v_bkt_2859_ = lean_array_uget_borrowed(v_buckets_2842_, v___x_2858_);
v___x_2860_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_2839_, v_bkt_2859_);
if (v___x_2860_ == 0)
{
lean_object* v___x_2861_; lean_object* v_size_x27_2862_; lean_object* v___x_2863_; lean_object* v_buckets_x27_2864_; lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; uint8_t v___x_2870_; 
v___x_2861_ = lean_unsigned_to_nat(1u);
v_size_x27_2862_ = lean_nat_add(v_size_2841_, v___x_2861_);
lean_dec(v_size_2841_);
lean_inc(v_bkt_2859_);
v___x_2863_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2863_, 0, v_a_2839_);
lean_ctor_set(v___x_2863_, 1, v_b_2840_);
lean_ctor_set(v___x_2863_, 2, v_bkt_2859_);
v_buckets_x27_2864_ = lean_array_uset(v_buckets_2842_, v___x_2858_, v___x_2863_);
v___x_2865_ = lean_unsigned_to_nat(4u);
v___x_2866_ = lean_nat_mul(v_size_x27_2862_, v___x_2865_);
v___x_2867_ = lean_unsigned_to_nat(3u);
v___x_2868_ = lean_nat_div(v___x_2866_, v___x_2867_);
lean_dec(v___x_2866_);
v___x_2869_ = lean_array_get_size(v_buckets_x27_2864_);
v___x_2870_ = lean_nat_dec_le(v___x_2868_, v___x_2869_);
lean_dec(v___x_2868_);
if (v___x_2870_ == 0)
{
lean_object* v_val_2871_; lean_object* v___x_2873_; 
v_val_2871_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(v_buckets_x27_2864_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 1, v_val_2871_);
lean_ctor_set(v___x_2844_, 0, v_size_x27_2862_);
v___x_2873_ = v___x_2844_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2874_; 
v_reuseFailAlloc_2874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2874_, 0, v_size_x27_2862_);
lean_ctor_set(v_reuseFailAlloc_2874_, 1, v_val_2871_);
v___x_2873_ = v_reuseFailAlloc_2874_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
return v___x_2873_;
}
}
else
{
lean_object* v___x_2876_; 
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 1, v_buckets_x27_2864_);
lean_ctor_set(v___x_2844_, 0, v_size_x27_2862_);
v___x_2876_ = v___x_2844_;
goto v_reusejp_2875_;
}
else
{
lean_object* v_reuseFailAlloc_2877_; 
v_reuseFailAlloc_2877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2877_, 0, v_size_x27_2862_);
lean_ctor_set(v_reuseFailAlloc_2877_, 1, v_buckets_x27_2864_);
v___x_2876_ = v_reuseFailAlloc_2877_;
goto v_reusejp_2875_;
}
v_reusejp_2875_:
{
return v___x_2876_;
}
}
}
else
{
lean_object* v___x_2878_; lean_object* v_buckets_x27_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; lean_object* v___x_2883_; 
lean_inc(v_bkt_2859_);
v___x_2878_ = lean_box(0);
v_buckets_x27_2879_ = lean_array_uset(v_buckets_2842_, v___x_2858_, v___x_2878_);
v___x_2880_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_2839_, v_b_2840_, v_bkt_2859_);
v___x_2881_ = lean_array_uset(v_buckets_x27_2879_, v___x_2858_, v___x_2880_);
if (v_isShared_2845_ == 0)
{
lean_ctor_set(v___x_2844_, 1, v___x_2881_);
v___x_2883_ = v___x_2844_;
goto v_reusejp_2882_;
}
else
{
lean_object* v_reuseFailAlloc_2884_; 
v_reuseFailAlloc_2884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2884_, 0, v_size_2841_);
lean_ctor_set(v_reuseFailAlloc_2884_, 1, v___x_2881_);
v___x_2883_ = v_reuseFailAlloc_2884_;
goto v_reusejp_2882_;
}
v_reusejp_2882_:
{
return v___x_2883_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(lean_object* v_a_2886_, lean_object* v_x_2887_){
_start:
{
if (lean_obj_tag(v_x_2887_) == 0)
{
lean_object* v___x_2888_; 
v___x_2888_ = lean_box(0);
return v___x_2888_;
}
else
{
lean_object* v_key_2889_; lean_object* v_value_2890_; lean_object* v_tail_2891_; uint8_t v___x_2892_; 
v_key_2889_ = lean_ctor_get(v_x_2887_, 0);
v_value_2890_ = lean_ctor_get(v_x_2887_, 1);
v_tail_2891_ = lean_ctor_get(v_x_2887_, 2);
v___x_2892_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2889_, v_a_2886_);
if (v___x_2892_ == 0)
{
v_x_2887_ = v_tail_2891_;
goto _start;
}
else
{
lean_object* v___x_2894_; 
lean_inc(v_value_2890_);
v___x_2894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2894_, 0, v_value_2890_);
return v___x_2894_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg___boxed(lean_object* v_a_2895_, lean_object* v_x_2896_){
_start:
{
lean_object* v_res_2897_; 
v_res_2897_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_2895_, v_x_2896_);
lean_dec(v_x_2896_);
lean_dec_ref(v_a_2895_);
return v_res_2897_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(lean_object* v_m_2898_, lean_object* v_a_2899_){
_start:
{
lean_object* v_buckets_2900_; lean_object* v___x_2901_; uint64_t v___x_2902_; uint64_t v___x_2903_; uint64_t v___x_2904_; uint64_t v_fold_2905_; uint64_t v___x_2906_; uint64_t v___x_2907_; uint64_t v___x_2908_; size_t v___x_2909_; size_t v___x_2910_; size_t v___x_2911_; size_t v___x_2912_; size_t v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; 
v_buckets_2900_ = lean_ctor_get(v_m_2898_, 1);
v___x_2901_ = lean_array_get_size(v_buckets_2900_);
v___x_2902_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_a_2899_);
v___x_2903_ = 32ULL;
v___x_2904_ = lean_uint64_shift_right(v___x_2902_, v___x_2903_);
v_fold_2905_ = lean_uint64_xor(v___x_2902_, v___x_2904_);
v___x_2906_ = 16ULL;
v___x_2907_ = lean_uint64_shift_right(v_fold_2905_, v___x_2906_);
v___x_2908_ = lean_uint64_xor(v_fold_2905_, v___x_2907_);
v___x_2909_ = lean_uint64_to_usize(v___x_2908_);
v___x_2910_ = lean_usize_of_nat(v___x_2901_);
v___x_2911_ = ((size_t)1ULL);
v___x_2912_ = lean_usize_sub(v___x_2910_, v___x_2911_);
v___x_2913_ = lean_usize_land(v___x_2909_, v___x_2912_);
v___x_2914_ = lean_array_uget_borrowed(v_buckets_2900_, v___x_2913_);
v___x_2915_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_2899_, v___x_2914_);
return v___x_2915_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_2916_, lean_object* v_a_2917_){
_start:
{
lean_object* v_res_2918_; 
v_res_2918_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_m_2916_, v_a_2917_);
lean_dec_ref(v_a_2917_);
lean_dec_ref(v_m_2916_);
return v_res_2918_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__2(lean_object* v_a_2919_, lean_object* v_b_2920_, lean_object* v_a_2921_){
_start:
{
lean_object* v___y_2923_; lean_object* v_da1_2928_; lean_object* v_da2_2929_; lean_object* v_db1_2930_; lean_object* v_db2_2931_; lean_object* v___y_2932_; lean_object* v_sa_2939_; lean_object* v_sb_2940_; lean_object* v___y_2941_; 
switch(lean_obj_tag(v_a_2919_))
{
case 0:
{
if (lean_obj_tag(v_b_2920_) == 0)
{
uint8_t v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; 
v___x_2949_ = 1;
v___x_2950_ = lean_box(v___x_2949_);
v___x_2951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2951_, 0, v___x_2950_);
lean_ctor_set(v___x_2951_, 1, v_a_2921_);
return v___x_2951_;
}
else
{
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 1:
{
if (lean_obj_tag(v_b_2920_) == 1)
{
lean_object* v_f_2952_; lean_object* v_f_2953_; 
v_f_2952_ = lean_ctor_get(v_a_2919_, 1);
lean_inc_ref(v_f_2952_);
lean_dec_ref_known(v_a_2919_, 2);
v_f_2953_ = lean_ctor_get(v_b_2920_, 1);
lean_inc_ref(v_f_2953_);
lean_dec_ref_known(v_b_2920_, 2);
v_sa_2939_ = v_f_2952_;
v_sb_2940_ = v_f_2953_;
v___y_2941_ = v_a_2921_;
goto v___jp_2938_;
}
else
{
lean_dec_ref_known(v_a_2919_, 2);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 2:
{
if (lean_obj_tag(v_b_2920_) == 2)
{
lean_object* v_s_2954_; lean_object* v_s_2955_; 
v_s_2954_ = lean_ctor_get(v_a_2919_, 1);
lean_inc_ref(v_s_2954_);
lean_dec_ref_known(v_a_2919_, 2);
v_s_2955_ = lean_ctor_get(v_b_2920_, 1);
lean_inc_ref(v_s_2955_);
lean_dec_ref_known(v_b_2920_, 2);
v_sa_2939_ = v_s_2954_;
v_sb_2940_ = v_s_2955_;
v___y_2941_ = v_a_2921_;
goto v___jp_2938_;
}
else
{
lean_dec_ref_known(v_a_2919_, 2);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 3:
{
if (lean_obj_tag(v_b_2920_) == 3)
{
lean_object* v_id_2956_; lean_object* v_d_2957_; lean_object* v_id_2958_; lean_object* v_d_2959_; uint8_t v___x_2960_; 
v_id_2956_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_id_2956_);
v_d_2957_ = lean_ctor_get(v_a_2919_, 2);
lean_inc(v_d_2957_);
lean_dec_ref_known(v_a_2919_, 3);
v_id_2958_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_id_2958_);
v_d_2959_ = lean_ctor_get(v_b_2920_, 2);
lean_inc(v_d_2959_);
lean_dec_ref_known(v_b_2920_, 3);
v___x_2960_ = lean_nat_dec_eq(v_id_2956_, v_id_2958_);
lean_dec(v_id_2958_);
lean_dec(v_id_2956_);
if (v___x_2960_ == 0)
{
lean_object* v___x_2961_; lean_object* v___x_2962_; 
lean_dec(v_d_2959_);
lean_dec(v_d_2957_);
v___x_2961_ = lean_box(v___x_2960_);
v___x_2962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2962_, 0, v___x_2961_);
lean_ctor_set(v___x_2962_, 1, v_a_2921_);
return v___x_2962_;
}
else
{
lean_object* v___x_2963_; 
v___x_2963_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2957_, v_d_2959_, v_a_2921_);
return v___x_2963_;
}
}
else
{
lean_dec_ref_known(v_a_2919_, 3);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 4:
{
if (lean_obj_tag(v_b_2920_) == 4)
{
lean_object* v_d_2964_; lean_object* v_d_2965_; lean_object* v___x_2966_; 
v_d_2964_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_d_2964_);
lean_dec_ref_known(v_a_2919_, 2);
v_d_2965_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_d_2965_);
lean_dec_ref_known(v_b_2920_, 2);
v___x_2966_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2964_, v_d_2965_, v_a_2921_);
return v___x_2966_;
}
else
{
lean_dec_ref_known(v_a_2919_, 2);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 5:
{
if (lean_obj_tag(v_b_2920_) == 5)
{
lean_object* v_d_2967_; lean_object* v_d_2968_; lean_object* v___x_2969_; 
v_d_2967_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_d_2967_);
lean_dec_ref_known(v_a_2919_, 2);
v_d_2968_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_d_2968_);
lean_dec_ref_known(v_b_2920_, 2);
v___x_2969_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2967_, v_d_2968_, v_a_2921_);
return v___x_2969_;
}
else
{
lean_dec_ref_known(v_a_2919_, 2);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 6:
{
if (lean_obj_tag(v_b_2920_) == 6)
{
lean_object* v_n_2970_; uint8_t v_isCumulative_2971_; lean_object* v_d_2972_; lean_object* v_n_2973_; uint8_t v_isCumulative_2974_; lean_object* v_d_2975_; uint8_t v___x_2976_; 
v_n_2970_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_n_2970_);
v_isCumulative_2971_ = lean_ctor_get_uint8(v_a_2919_, sizeof(void*)*3 + 8);
v_d_2972_ = lean_ctor_get(v_a_2919_, 2);
lean_inc(v_d_2972_);
lean_dec_ref_known(v_a_2919_, 3);
v_n_2973_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_n_2973_);
v_isCumulative_2974_ = lean_ctor_get_uint8(v_b_2920_, sizeof(void*)*3 + 8);
v_d_2975_ = lean_ctor_get(v_b_2920_, 2);
lean_inc(v_d_2975_);
lean_dec_ref_known(v_b_2920_, 3);
v___x_2976_ = lean_nat_dec_eq(v_n_2970_, v_n_2973_);
lean_dec(v_n_2973_);
lean_dec(v_n_2970_);
if (v___x_2976_ == 0)
{
lean_dec(v_d_2975_);
lean_dec(v_d_2972_);
goto v___jp_2945_;
}
else
{
if (v_isCumulative_2974_ == 0)
{
if (v_isCumulative_2971_ == 0)
{
lean_object* v___x_2977_; 
v___x_2977_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2972_, v_d_2975_, v_a_2921_);
return v___x_2977_;
}
else
{
lean_dec(v_d_2975_);
lean_dec(v_d_2972_);
goto v___jp_2945_;
}
}
else
{
if (v_isCumulative_2971_ == 0)
{
lean_dec(v_d_2975_);
lean_dec(v_d_2972_);
goto v___jp_2945_;
}
else
{
lean_object* v___x_2978_; 
v___x_2978_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2972_, v_d_2975_, v_a_2921_);
return v___x_2978_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_2919_, 3);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 7:
{
if (lean_obj_tag(v_b_2920_) == 7)
{
lean_object* v_d_2979_; lean_object* v_d_2980_; lean_object* v___x_2981_; 
v_d_2979_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_d_2979_);
lean_dec_ref_known(v_a_2919_, 2);
v_d_2980_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_d_2980_);
lean_dec_ref_known(v_b_2920_, 2);
v___x_2981_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2979_, v_d_2980_, v_a_2921_);
return v___x_2981_;
}
else
{
lean_dec_ref_known(v_a_2919_, 2);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 8:
{
if (lean_obj_tag(v_b_2920_) == 8)
{
uint8_t v_onlyNonCumulative_2982_; 
v_onlyNonCumulative_2982_ = lean_ctor_get_uint8(v_b_2920_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2982_ == 0)
{
uint8_t v_onlyNonCumulative_2983_; 
v_onlyNonCumulative_2983_ = lean_ctor_get_uint8(v_a_2919_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2983_ == 0)
{
lean_object* v_d_2984_; lean_object* v_d_2985_; lean_object* v___x_2986_; 
v_d_2984_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_d_2984_);
lean_dec_ref_known(v_a_2919_, 2);
v_d_2985_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_d_2985_);
lean_dec_ref_known(v_b_2920_, 2);
v___x_2986_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2984_, v_d_2985_, v_a_2921_);
return v___x_2986_;
}
else
{
lean_object* v___x_2987_; lean_object* v___x_2988_; 
lean_dec_ref_known(v_b_2920_, 2);
lean_dec_ref_known(v_a_2919_, 2);
v___x_2987_ = lean_box(v_onlyNonCumulative_2982_);
v___x_2988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2988_, 0, v___x_2987_);
lean_ctor_set(v___x_2988_, 1, v_a_2921_);
return v___x_2988_;
}
}
else
{
uint8_t v_onlyNonCumulative_2989_; 
v_onlyNonCumulative_2989_ = lean_ctor_get_uint8(v_a_2919_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2989_ == 0)
{
lean_object* v___x_2990_; lean_object* v___x_2991_; 
lean_dec_ref_known(v_b_2920_, 2);
lean_dec_ref_known(v_a_2919_, 2);
v___x_2990_ = lean_box(v_onlyNonCumulative_2989_);
v___x_2991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2991_, 0, v___x_2990_);
lean_ctor_set(v___x_2991_, 1, v_a_2921_);
return v___x_2991_;
}
else
{
lean_object* v_d_2992_; lean_object* v_d_2993_; lean_object* v___x_2994_; 
v_d_2992_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_d_2992_);
lean_dec_ref_known(v_a_2919_, 2);
v_d_2993_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_d_2993_);
lean_dec_ref_known(v_b_2920_, 2);
v___x_2994_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2992_, v_d_2993_, v_a_2921_);
return v___x_2994_;
}
}
}
else
{
lean_dec_ref_known(v_a_2919_, 2);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 9:
{
if (lean_obj_tag(v_b_2920_) == 9)
{
lean_object* v_d_2995_; lean_object* v_d_2996_; lean_object* v___x_2997_; 
v_d_2995_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_d_2995_);
lean_dec_ref_known(v_a_2919_, 2);
v_d_2996_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_d_2996_);
lean_dec_ref_known(v_b_2920_, 2);
v___x_2997_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2995_, v_d_2996_, v_a_2921_);
return v___x_2997_;
}
else
{
lean_dec_ref_known(v_a_2919_, 2);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 10:
{
if (lean_obj_tag(v_b_2920_) == 10)
{
lean_object* v_d_2998_; lean_object* v_d_2999_; lean_object* v___x_3000_; 
v_d_2998_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_d_2998_);
lean_dec_ref_known(v_a_2919_, 2);
v_d_2999_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_d_2999_);
lean_dec_ref_known(v_b_2920_, 2);
v___x_3000_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2998_, v_d_2999_, v_a_2921_);
return v___x_3000_;
}
else
{
lean_dec_ref_known(v_a_2919_, 2);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 11:
{
if (lean_obj_tag(v_b_2920_) == 11)
{
lean_object* v_d_3001_; lean_object* v_d_3002_; lean_object* v___x_3003_; 
v_d_3001_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_d_3001_);
lean_dec_ref_known(v_a_2919_, 2);
v_d_3002_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_d_3002_);
lean_dec_ref_known(v_b_2920_, 2);
v___x_3003_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3001_, v_d_3002_, v_a_2921_);
return v___x_3003_;
}
else
{
lean_dec_ref_known(v_a_2919_, 2);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 12:
{
if (lean_obj_tag(v_b_2920_) == 12)
{
lean_object* v_p_3004_; lean_object* v_p_3005_; lean_object* v_d_3006_; lean_object* v_d_3007_; lean_object* v_id_3008_; lean_object* v_id_3009_; lean_object* v___x_3011_; uint8_t v_isShared_3012_; uint8_t v_isSharedCheck_3019_; 
v_p_3004_ = lean_ctor_get(v_a_2919_, 1);
lean_inc_ref(v_p_3004_);
v_p_3005_ = lean_ctor_get(v_b_2920_, 1);
lean_inc_ref(v_p_3005_);
v_d_3006_ = lean_ctor_get(v_a_2919_, 2);
lean_inc(v_d_3006_);
lean_dec_ref_known(v_a_2919_, 3);
v_d_3007_ = lean_ctor_get(v_b_2920_, 2);
lean_inc(v_d_3007_);
lean_dec_ref_known(v_b_2920_, 3);
v_id_3008_ = lean_ctor_get(v_p_3004_, 1);
lean_inc(v_id_3008_);
lean_dec_ref(v_p_3004_);
v_id_3009_ = lean_ctor_get(v_p_3005_, 1);
v_isSharedCheck_3019_ = !lean_is_exclusive(v_p_3005_);
if (v_isSharedCheck_3019_ == 0)
{
lean_object* v_unused_3020_; 
v_unused_3020_ = lean_ctor_get(v_p_3005_, 0);
lean_dec(v_unused_3020_);
v___x_3011_ = v_p_3005_;
v_isShared_3012_ = v_isSharedCheck_3019_;
goto v_resetjp_3010_;
}
else
{
lean_inc(v_id_3009_);
lean_dec(v_p_3005_);
v___x_3011_ = lean_box(0);
v_isShared_3012_ = v_isSharedCheck_3019_;
goto v_resetjp_3010_;
}
v_resetjp_3010_:
{
uint8_t v___x_3013_; 
v___x_3013_ = lean_name_eq(v_id_3008_, v_id_3009_);
lean_dec(v_id_3009_);
lean_dec(v_id_3008_);
if (v___x_3013_ == 0)
{
lean_object* v___x_3014_; lean_object* v___x_3016_; 
lean_dec(v_d_3007_);
lean_dec(v_d_3006_);
v___x_3014_ = lean_box(v___x_3013_);
if (v_isShared_3012_ == 0)
{
lean_ctor_set(v___x_3011_, 1, v_a_2921_);
lean_ctor_set(v___x_3011_, 0, v___x_3014_);
v___x_3016_ = v___x_3011_;
goto v_reusejp_3015_;
}
else
{
lean_object* v_reuseFailAlloc_3017_; 
v_reuseFailAlloc_3017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3017_, 0, v___x_3014_);
lean_ctor_set(v_reuseFailAlloc_3017_, 1, v_a_2921_);
v___x_3016_ = v_reuseFailAlloc_3017_;
goto v_reusejp_3015_;
}
v_reusejp_3015_:
{
return v___x_3016_;
}
}
else
{
lean_object* v___x_3018_; 
lean_del_object(v___x_3011_);
v___x_3018_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3006_, v_d_3007_, v_a_2921_);
return v___x_3018_;
}
}
}
else
{
lean_dec_ref_known(v_a_2919_, 3);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 13:
{
if (lean_obj_tag(v_b_2920_) == 13)
{
lean_object* v_cost_3021_; lean_object* v_d_3022_; lean_object* v_cost_3023_; lean_object* v_d_3024_; uint8_t v___x_3025_; 
v_cost_3021_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_cost_3021_);
v_d_3022_ = lean_ctor_get(v_a_2919_, 2);
lean_inc(v_d_3022_);
lean_dec_ref_known(v_a_2919_, 3);
v_cost_3023_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_cost_3023_);
v_d_3024_ = lean_ctor_get(v_b_2920_, 2);
lean_inc(v_d_3024_);
lean_dec_ref_known(v_b_2920_, 3);
v___x_3025_ = l_Lean_Fmt_instBEqDefaultCost_beq___redArg(v_cost_3021_, v_cost_3023_);
lean_dec(v_cost_3023_);
lean_dec(v_cost_3021_);
if (v___x_3025_ == 0)
{
lean_object* v___x_3026_; lean_object* v___x_3027_; 
lean_dec(v_d_3024_);
lean_dec(v_d_3022_);
v___x_3026_ = lean_box(v___x_3025_);
v___x_3027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3027_, 0, v___x_3026_);
lean_ctor_set(v___x_3027_, 1, v_a_2921_);
return v___x_3027_;
}
else
{
lean_object* v___x_3028_; 
v___x_3028_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3022_, v_d_3024_, v_a_2921_);
return v___x_3028_;
}
}
else
{
lean_dec_ref_known(v_a_2919_, 3);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
case 14:
{
if (lean_obj_tag(v_b_2920_) == 14)
{
lean_object* v_a_3029_; lean_object* v_b_3030_; lean_object* v_a_3031_; lean_object* v_b_3032_; 
v_a_3029_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_a_3029_);
v_b_3030_ = lean_ctor_get(v_a_2919_, 2);
lean_inc(v_b_3030_);
lean_dec_ref_known(v_a_2919_, 3);
v_a_3031_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_a_3031_);
v_b_3032_ = lean_ctor_get(v_b_2920_, 2);
lean_inc(v_b_3032_);
lean_dec_ref_known(v_b_2920_, 3);
v_da1_2928_ = v_a_3029_;
v_da2_2929_ = v_b_3030_;
v_db1_2930_ = v_a_3031_;
v_db2_2931_ = v_b_3032_;
v___y_2932_ = v_a_2921_;
goto v___jp_2927_;
}
else
{
lean_dec_ref_known(v_a_2919_, 3);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
default: 
{
if (lean_obj_tag(v_b_2920_) == 15)
{
lean_object* v_a_3033_; lean_object* v_b_3034_; lean_object* v_a_3035_; lean_object* v_b_3036_; 
v_a_3033_ = lean_ctor_get(v_a_2919_, 1);
lean_inc(v_a_3033_);
v_b_3034_ = lean_ctor_get(v_a_2919_, 2);
lean_inc(v_b_3034_);
lean_dec_ref_known(v_a_2919_, 3);
v_a_3035_ = lean_ctor_get(v_b_2920_, 1);
lean_inc(v_a_3035_);
v_b_3036_ = lean_ctor_get(v_b_2920_, 2);
lean_inc(v_b_3036_);
lean_dec_ref_known(v_b_2920_, 3);
v_da1_2928_ = v_a_3033_;
v_da2_2929_ = v_b_3034_;
v_db1_2930_ = v_a_3035_;
v_db2_2931_ = v_b_3036_;
v___y_2932_ = v_a_2921_;
goto v___jp_2927_;
}
else
{
lean_dec_ref_known(v_a_2919_, 3);
lean_dec(v_b_2920_);
v___y_2923_ = v_a_2921_;
goto v___jp_2922_;
}
}
}
v___jp_2922_:
{
uint8_t v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; 
v___x_2924_ = 0;
v___x_2925_ = lean_box(v___x_2924_);
v___x_2926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2926_, 0, v___x_2925_);
lean_ctor_set(v___x_2926_, 1, v___y_2923_);
return v___x_2926_;
}
v___jp_2927_:
{
lean_object* v___x_2933_; lean_object* v_fst_2934_; uint8_t v___x_2935_; 
v___x_2933_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_da1_2928_, v_db1_2930_, v___y_2932_);
v_fst_2934_ = lean_ctor_get(v___x_2933_, 0);
v___x_2935_ = lean_unbox(v_fst_2934_);
if (v___x_2935_ == 0)
{
lean_dec(v_db2_2931_);
lean_dec(v_da2_2929_);
return v___x_2933_;
}
else
{
lean_object* v_snd_2936_; lean_object* v___x_2937_; 
v_snd_2936_ = lean_ctor_get(v___x_2933_, 1);
lean_inc(v_snd_2936_);
lean_dec_ref(v___x_2933_);
v___x_2937_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_da2_2929_, v_db2_2931_, v_snd_2936_);
return v___x_2937_;
}
}
v___jp_2938_:
{
uint8_t v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; 
v___x_2942_ = lean_string_dec_eq(v_sa_2939_, v_sb_2940_);
lean_dec_ref(v_sb_2940_);
lean_dec_ref(v_sa_2939_);
v___x_2943_ = lean_box(v___x_2942_);
v___x_2944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2944_, 0, v___x_2943_);
lean_ctor_set(v___x_2944_, 1, v___y_2941_);
return v___x_2944_;
}
v___jp_2945_:
{
uint8_t v___x_2946_; lean_object* v___x_2947_; lean_object* v___x_2948_; 
v___x_2946_ = 0;
v___x_2947_ = lean_box(v___x_2946_);
v___x_2948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2948_, 0, v___x_2947_);
lean_ctor_set(v___x_2948_, 1, v_a_2921_);
return v___x_2948_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(lean_object* v_a_3037_, lean_object* v_b_3038_, lean_object* v_a_3039_){
_start:
{
lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v_cacheKey_3042_; lean_object* v___x_3043_; 
lean_inc(v_a_3037_);
v___x_3040_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_3037_);
lean_inc(v_b_3038_);
v___x_3041_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_3038_);
v_cacheKey_3042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cacheKey_3042_, 0, v___x_3040_);
lean_ctor_set(v_cacheKey_3042_, 1, v___x_3041_);
v___x_3043_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_a_3039_, v_cacheKey_3042_);
if (lean_obj_tag(v___x_3043_) == 1)
{
lean_object* v_val_3044_; lean_object* v___x_3045_; 
lean_dec_ref_known(v_cacheKey_3042_, 2);
lean_dec(v_b_3038_);
lean_dec(v_a_3037_);
v_val_3044_ = lean_ctor_get(v___x_3043_, 0);
lean_inc(v_val_3044_);
lean_dec_ref_known(v___x_3043_, 1);
v___x_3045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3045_, 0, v_val_3044_);
lean_ctor_set(v___x_3045_, 1, v_a_3039_);
return v___x_3045_;
}
else
{
lean_object* v___x_3046_; lean_object* v_fst_3047_; lean_object* v_snd_3048_; lean_object* v___x_3050_; uint8_t v_isShared_3051_; uint8_t v_isSharedCheck_3056_; 
lean_dec(v___x_3043_);
v___x_3046_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__2(v_a_3037_, v_b_3038_, v_a_3039_);
v_fst_3047_ = lean_ctor_get(v___x_3046_, 0);
v_snd_3048_ = lean_ctor_get(v___x_3046_, 1);
v_isSharedCheck_3056_ = !lean_is_exclusive(v___x_3046_);
if (v_isSharedCheck_3056_ == 0)
{
v___x_3050_ = v___x_3046_;
v_isShared_3051_ = v_isSharedCheck_3056_;
goto v_resetjp_3049_;
}
else
{
lean_inc(v_snd_3048_);
lean_inc(v_fst_3047_);
lean_dec(v___x_3046_);
v___x_3050_ = lean_box(0);
v_isShared_3051_ = v_isSharedCheck_3056_;
goto v_resetjp_3049_;
}
v_resetjp_3049_:
{
lean_object* v___x_3052_; lean_object* v___x_3054_; 
lean_inc(v_fst_3047_);
v___x_3052_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(v_snd_3048_, v_cacheKey_3042_, v_fst_3047_);
if (v_isShared_3051_ == 0)
{
lean_ctor_set(v___x_3050_, 1, v___x_3052_);
v___x_3054_ = v___x_3050_;
goto v_reusejp_3053_;
}
else
{
lean_object* v_reuseFailAlloc_3055_; 
v_reuseFailAlloc_3055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3055_, 0, v_fst_3047_);
lean_ctor_set(v_reuseFailAlloc_3055_, 1, v___x_3052_);
v___x_3054_ = v_reuseFailAlloc_3055_;
goto v_reusejp_3053_;
}
v_reusejp_3053_:
{
return v___x_3054_;
}
}
}
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; 
v___x_3057_ = lean_box(0);
v___x_3058_ = lean_unsigned_to_nat(16u);
v___x_3059_ = lean_mk_array(v___x_3058_, v___x_3057_);
return v___x_3059_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1(void){
_start:
{
lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; 
v___x_3060_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0, &l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0_once, _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0);
v___x_3061_ = lean_unsigned_to_nat(0u);
v___x_3062_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3062_, 0, v___x_3061_);
lean_ctor_set(v___x_3062_, 1, v___x_3060_);
return v___x_3062_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(lean_object* v_a_3063_, lean_object* v_b_3064_){
_start:
{
lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v_fst_3067_; uint8_t v___x_3068_; 
v___x_3065_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1, &l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1_once, _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1);
v___x_3066_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_a_3063_, v_b_3064_, v___x_3065_);
v_fst_3067_ = lean_ctor_get(v___x_3066_, 0);
lean_inc(v_fst_3067_);
lean_dec_ref(v___x_3066_);
v___x_3068_ = lean_unbox(v_fst_3067_);
lean_dec(v_fst_3067_);
return v___x_3068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___boxed(lean_object* v_a_3069_, lean_object* v_b_3070_){
_start:
{
uint8_t v_res_3071_; lean_object* v_r_3072_; 
v_res_3071_ = l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(v_a_3069_, v_b_3070_);
v_r_3072_ = lean_box(v_res_3071_);
return v_r_3072_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__3(lean_object* v_x_3073_, lean_object* v_x_3074_){
_start:
{
if (lean_obj_tag(v_x_3074_) == 0)
{
return v_x_3073_;
}
else
{
lean_object* v_key_3075_; lean_object* v_value_3076_; lean_object* v_tail_3077_; lean_object* v___x_3078_; 
v_key_3075_ = lean_ctor_get(v_x_3074_, 0);
lean_inc(v_key_3075_);
v_value_3076_ = lean_ctor_get(v_x_3074_, 1);
lean_inc(v_value_3076_);
v_tail_3077_ = lean_ctor_get(v_x_3074_, 2);
lean_inc(v_tail_3077_);
lean_dec_ref_known(v_x_3074_, 3);
v___x_3078_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_x_3073_, v_key_3075_, v_value_3076_);
v_x_3073_ = v___x_3078_;
v_x_3074_ = v_tail_3077_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(lean_object* v_as_3080_, size_t v_i_3081_, size_t v_stop_3082_, lean_object* v_b_3083_){
_start:
{
uint8_t v___x_3084_; 
v___x_3084_ = lean_usize_dec_eq(v_i_3081_, v_stop_3082_);
if (v___x_3084_ == 0)
{
lean_object* v___x_3085_; lean_object* v___x_3086_; size_t v___x_3087_; size_t v___x_3088_; 
v___x_3085_ = lean_array_uget_borrowed(v_as_3080_, v_i_3081_);
lean_inc(v___x_3085_);
v___x_3086_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__3(v_b_3083_, v___x_3085_);
v___x_3087_ = ((size_t)1ULL);
v___x_3088_ = lean_usize_add(v_i_3081_, v___x_3087_);
v_i_3081_ = v___x_3088_;
v_b_3083_ = v___x_3086_;
goto _start;
}
else
{
return v_b_3083_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4___boxed(lean_object* v_as_3090_, lean_object* v_i_3091_, lean_object* v_stop_3092_, lean_object* v_b_3093_){
_start:
{
size_t v_i_boxed_3094_; size_t v_stop_boxed_3095_; lean_object* v_res_3096_; 
v_i_boxed_3094_ = lean_unbox_usize(v_i_3091_);
lean_dec(v_i_3091_);
v_stop_boxed_3095_ = lean_unbox_usize(v_stop_3092_);
lean_dec(v_stop_3092_);
v_res_3096_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(v_as_3090_, v_i_boxed_3094_, v_stop_boxed_3095_, v_b_3093_);
lean_dec_ref(v_as_3090_);
return v_res_3096_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__1(lean_object* v_x_3097_, lean_object* v_x_3098_){
_start:
{
if (lean_obj_tag(v_x_3098_) == 0)
{
return v_x_3097_;
}
else
{
lean_object* v_key_3099_; lean_object* v_value_3100_; lean_object* v_tail_3101_; lean_object* v___x_3102_; 
v_key_3099_ = lean_ctor_get(v_x_3098_, 0);
lean_inc(v_key_3099_);
v_value_3100_ = lean_ctor_get(v_x_3098_, 1);
lean_inc(v_value_3100_);
v_tail_3101_ = lean_ctor_get(v_x_3098_, 2);
lean_inc(v_tail_3101_);
lean_dec_ref_known(v_x_3098_, 3);
v___x_3102_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_x_3097_, v_key_3099_, v_value_3100_);
v_x_3097_ = v___x_3102_;
v_x_3098_ = v_tail_3101_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(lean_object* v_as_3104_, size_t v_i_3105_, size_t v_stop_3106_, lean_object* v_b_3107_){
_start:
{
uint8_t v___x_3108_; 
v___x_3108_ = lean_usize_dec_eq(v_i_3105_, v_stop_3106_);
if (v___x_3108_ == 0)
{
lean_object* v___x_3109_; lean_object* v___x_3110_; size_t v___x_3111_; size_t v___x_3112_; 
v___x_3109_ = lean_array_uget_borrowed(v_as_3104_, v_i_3105_);
lean_inc(v___x_3109_);
v___x_3110_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__1(v_b_3107_, v___x_3109_);
v___x_3111_ = ((size_t)1ULL);
v___x_3112_ = lean_usize_add(v_i_3105_, v___x_3111_);
v_i_3105_ = v___x_3112_;
v_b_3107_ = v___x_3110_;
goto _start;
}
else
{
return v_b_3107_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2___boxed(lean_object* v_as_3114_, lean_object* v_i_3115_, lean_object* v_stop_3116_, lean_object* v_b_3117_){
_start:
{
size_t v_i_boxed_3118_; size_t v_stop_boxed_3119_; lean_object* v_res_3120_; 
v_i_boxed_3118_ = lean_unbox_usize(v_i_3115_);
lean_dec(v_i_3115_);
v_stop_boxed_3119_ = lean_unbox_usize(v_stop_3116_);
lean_dec(v_stop_3116_);
v_res_3120_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(v_as_3114_, v_i_boxed_3118_, v_stop_boxed_3119_, v_b_3117_);
lean_dec_ref(v_as_3114_);
return v_res_3120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(lean_object* v_a_3121_, lean_object* v___x_3122_, lean_object* v_as_3123_, size_t v_sz_3124_, size_t v_i_3125_, lean_object* v_b_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_){
_start:
{
lean_object* v_a_3130_; lean_object* v_a_3131_; uint8_t v___x_3135_; 
v___x_3135_ = lean_usize_dec_lt(v_i_3125_, v_sz_3124_);
if (v___x_3135_ == 0)
{
lean_object* v___x_3136_; 
lean_dec_ref(v_a_3121_);
v___x_3136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3136_, 0, v_b_3126_);
lean_ctor_set(v___x_3136_, 1, v___y_3128_);
return v___x_3136_;
}
else
{
lean_object* v_a_3137_; lean_object* v___x_3138_; 
lean_dec_ref(v___y_3128_);
v_a_3137_ = lean_array_uget_borrowed(v_as_3123_, v_i_3125_);
lean_inc_ref(v_a_3121_);
lean_inc(v_a_3137_);
v___x_3138_ = l_Lean_Fmt_fmt(v_a_3137_, v___y_3127_, v_a_3121_);
if (lean_obj_tag(v___x_3138_) == 0)
{
lean_object* v_snd_3139_; lean_object* v_snd_3140_; lean_object* v_a_3141_; lean_object* v_missingFormatters_3142_; lean_object* v_a_3143_; lean_object* v_fst_3144_; lean_object* v___x_3146_; uint8_t v_isShared_3147_; uint8_t v_isSharedCheck_3238_; 
v_snd_3139_ = lean_ctor_get(v_b_3126_, 1);
lean_inc(v_snd_3139_);
v_snd_3140_ = lean_ctor_get(v_snd_3139_, 1);
lean_inc(v_snd_3140_);
v_a_3141_ = lean_ctor_get(v___x_3138_, 1);
lean_inc(v_a_3141_);
v_missingFormatters_3142_ = lean_ctor_get(v_a_3141_, 3);
lean_inc_ref(v_missingFormatters_3142_);
v_a_3143_ = lean_ctor_get(v___x_3138_, 0);
lean_inc(v_a_3143_);
lean_dec_ref_known(v___x_3138_, 2);
v_fst_3144_ = lean_ctor_get(v_b_3126_, 0);
v_isSharedCheck_3238_ = !lean_is_exclusive(v_b_3126_);
if (v_isSharedCheck_3238_ == 0)
{
lean_object* v_unused_3239_; 
v_unused_3239_ = lean_ctor_get(v_b_3126_, 1);
lean_dec(v_unused_3239_);
v___x_3146_ = v_b_3126_;
v_isShared_3147_ = v_isSharedCheck_3238_;
goto v_resetjp_3145_;
}
else
{
lean_inc(v_fst_3144_);
lean_dec(v_b_3126_);
v___x_3146_ = lean_box(0);
v_isShared_3147_ = v_isSharedCheck_3238_;
goto v_resetjp_3145_;
}
v_resetjp_3145_:
{
lean_object* v_fst_3148_; lean_object* v___x_3150_; uint8_t v_isShared_3151_; uint8_t v_isSharedCheck_3236_; 
v_fst_3148_ = lean_ctor_get(v_snd_3139_, 0);
v_isSharedCheck_3236_ = !lean_is_exclusive(v_snd_3139_);
if (v_isSharedCheck_3236_ == 0)
{
lean_object* v_unused_3237_; 
v_unused_3237_ = lean_ctor_get(v_snd_3139_, 1);
lean_dec(v_unused_3237_);
v___x_3150_ = v_snd_3139_;
v_isShared_3151_ = v_isSharedCheck_3236_;
goto v_resetjp_3149_;
}
else
{
lean_inc(v_fst_3148_);
lean_dec(v_snd_3139_);
v___x_3150_ = lean_box(0);
v_isShared_3151_ = v_isSharedCheck_3236_;
goto v_resetjp_3149_;
}
v_resetjp_3149_:
{
lean_object* v_fst_3152_; lean_object* v_snd_3153_; lean_object* v___x_3155_; uint8_t v_isShared_3156_; uint8_t v_isSharedCheck_3235_; 
v_fst_3152_ = lean_ctor_get(v_snd_3140_, 0);
v_snd_3153_ = lean_ctor_get(v_snd_3140_, 1);
v_isSharedCheck_3235_ = !lean_is_exclusive(v_snd_3140_);
if (v_isSharedCheck_3235_ == 0)
{
v___x_3155_ = v_snd_3140_;
v_isShared_3156_ = v_isSharedCheck_3235_;
goto v_resetjp_3154_;
}
else
{
lean_inc(v_snd_3153_);
lean_inc(v_fst_3152_);
lean_dec(v_snd_3140_);
v___x_3155_ = lean_box(0);
v_isShared_3156_ = v_isSharedCheck_3235_;
goto v_resetjp_3154_;
}
v_resetjp_3154_:
{
lean_object* v_partialFormatters_3157_; lean_object* v_buckets_3158_; lean_object* v___x_3160_; uint8_t v_isShared_3161_; uint8_t v_isSharedCheck_3233_; 
v_partialFormatters_3157_ = lean_ctor_get(v_a_3141_, 4);
v_buckets_3158_ = lean_ctor_get(v_missingFormatters_3142_, 1);
v_isSharedCheck_3233_ = !lean_is_exclusive(v_missingFormatters_3142_);
if (v_isSharedCheck_3233_ == 0)
{
lean_object* v_unused_3234_; 
v_unused_3234_ = lean_ctor_get(v_missingFormatters_3142_, 0);
lean_dec(v_unused_3234_);
v___x_3160_ = v_missingFormatters_3142_;
v_isShared_3161_ = v_isSharedCheck_3233_;
goto v_resetjp_3159_;
}
else
{
lean_inc(v_buckets_3158_);
lean_dec(v_missingFormatters_3142_);
v___x_3160_ = lean_box(0);
v_isShared_3161_ = v_isSharedCheck_3233_;
goto v_resetjp_3159_;
}
v_resetjp_3159_:
{
lean_object* v___x_3162_; uint8_t v_areFormattedAlike_3163_; lean_object* v___y_3165_; lean_object* v___y_3166_; lean_object* v___y_3221_; lean_object* v___x_3228_; uint8_t v___x_3229_; 
v___x_3162_ = lean_unsigned_to_nat(0u);
v_areFormattedAlike_3163_ = lean_nat_dec_eq(v___x_3122_, v___x_3162_);
v___x_3228_ = lean_array_get_size(v_buckets_3158_);
v___x_3229_ = lean_nat_dec_lt(v___x_3162_, v___x_3228_);
if (v___x_3229_ == 0)
{
lean_dec_ref(v_buckets_3158_);
v___y_3221_ = v_fst_3152_;
goto v___jp_3220_;
}
else
{
size_t v___x_3230_; size_t v___x_3231_; lean_object* v___x_3232_; 
v___x_3230_ = ((size_t)0ULL);
v___x_3231_ = lean_usize_of_nat(v___x_3228_);
v___x_3232_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(v_buckets_3158_, v___x_3230_, v___x_3231_, v_fst_3152_);
lean_dec_ref(v_buckets_3158_);
v___y_3221_ = v___x_3232_;
goto v___jp_3220_;
}
v___jp_3164_:
{
uint8_t v___x_3167_; 
lean_inc(v_a_3143_);
v___x_3167_ = l_Lean_Fmt_TaggedDoc_isRawFallback(v_a_3143_);
if (v___x_3167_ == 0)
{
if (lean_obj_tag(v_fst_3144_) == 1)
{
lean_object* v_val_3168_; lean_object* v_fst_3169_; lean_object* v___x_3171_; uint8_t v_isShared_3172_; uint8_t v_isSharedCheck_3195_; 
lean_del_object(v___x_3160_);
lean_del_object(v___x_3146_);
v_val_3168_ = lean_ctor_get(v_fst_3144_, 0);
lean_inc(v_val_3168_);
v_fst_3169_ = lean_ctor_get(v_val_3168_, 0);
v_isSharedCheck_3195_ = !lean_is_exclusive(v_val_3168_);
if (v_isSharedCheck_3195_ == 0)
{
lean_object* v_unused_3196_; 
v_unused_3196_ = lean_ctor_get(v_val_3168_, 1);
lean_dec(v_unused_3196_);
v___x_3171_ = v_val_3168_;
v_isShared_3172_ = v_isSharedCheck_3195_;
goto v_resetjp_3170_;
}
else
{
lean_inc(v_fst_3169_);
lean_dec(v_val_3168_);
v___x_3171_ = lean_box(0);
v_isShared_3172_ = v_isSharedCheck_3195_;
goto v_resetjp_3170_;
}
v_resetjp_3170_:
{
lean_object* v_doc_3173_; lean_object* v_doc_3174_; uint8_t v___x_3175_; 
v_doc_3173_ = lean_ctor_get(v_a_3143_, 0);
lean_inc(v_doc_3173_);
lean_dec(v_a_3143_);
v_doc_3174_ = lean_ctor_get(v_fst_3169_, 0);
lean_inc(v_doc_3174_);
lean_dec(v_fst_3169_);
v___x_3175_ = l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(v_doc_3173_, v_doc_3174_);
if (v___x_3175_ == 0)
{
lean_object* v___x_3177_; 
lean_dec(v_fst_3148_);
if (v_isShared_3172_ == 0)
{
lean_ctor_set(v___x_3171_, 1, v___y_3166_);
lean_ctor_set(v___x_3171_, 0, v___y_3165_);
v___x_3177_ = v___x_3171_;
goto v_reusejp_3176_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v___y_3165_);
lean_ctor_set(v_reuseFailAlloc_3185_, 1, v___y_3166_);
v___x_3177_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3176_;
}
v_reusejp_3176_:
{
lean_object* v___x_3178_; lean_object* v___x_3180_; 
v___x_3178_ = lean_box(v___x_3167_);
if (v_isShared_3156_ == 0)
{
lean_ctor_set(v___x_3155_, 1, v___x_3177_);
lean_ctor_set(v___x_3155_, 0, v___x_3178_);
v___x_3180_ = v___x_3155_;
goto v_reusejp_3179_;
}
else
{
lean_object* v_reuseFailAlloc_3184_; 
v_reuseFailAlloc_3184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3184_, 0, v___x_3178_);
lean_ctor_set(v_reuseFailAlloc_3184_, 1, v___x_3177_);
v___x_3180_ = v_reuseFailAlloc_3184_;
goto v_reusejp_3179_;
}
v_reusejp_3179_:
{
lean_object* v___x_3182_; 
if (v_isShared_3151_ == 0)
{
lean_ctor_set(v___x_3150_, 1, v___x_3180_);
lean_ctor_set(v___x_3150_, 0, v_fst_3144_);
v___x_3182_ = v___x_3150_;
goto v_reusejp_3181_;
}
else
{
lean_object* v_reuseFailAlloc_3183_; 
v_reuseFailAlloc_3183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3183_, 0, v_fst_3144_);
lean_ctor_set(v_reuseFailAlloc_3183_, 1, v___x_3180_);
v___x_3182_ = v_reuseFailAlloc_3183_;
goto v_reusejp_3181_;
}
v_reusejp_3181_:
{
v_a_3130_ = v___x_3182_;
v_a_3131_ = v_a_3141_;
goto v___jp_3129_;
}
}
}
}
else
{
lean_object* v___x_3187_; 
if (v_isShared_3172_ == 0)
{
lean_ctor_set(v___x_3171_, 1, v___y_3166_);
lean_ctor_set(v___x_3171_, 0, v___y_3165_);
v___x_3187_ = v___x_3171_;
goto v_reusejp_3186_;
}
else
{
lean_object* v_reuseFailAlloc_3194_; 
v_reuseFailAlloc_3194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3194_, 0, v___y_3165_);
lean_ctor_set(v_reuseFailAlloc_3194_, 1, v___y_3166_);
v___x_3187_ = v_reuseFailAlloc_3194_;
goto v_reusejp_3186_;
}
v_reusejp_3186_:
{
lean_object* v___x_3189_; 
if (v_isShared_3156_ == 0)
{
lean_ctor_set(v___x_3155_, 1, v___x_3187_);
lean_ctor_set(v___x_3155_, 0, v_fst_3148_);
v___x_3189_ = v___x_3155_;
goto v_reusejp_3188_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v_fst_3148_);
lean_ctor_set(v_reuseFailAlloc_3193_, 1, v___x_3187_);
v___x_3189_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3188_;
}
v_reusejp_3188_:
{
lean_object* v___x_3191_; 
if (v_isShared_3151_ == 0)
{
lean_ctor_set(v___x_3150_, 1, v___x_3189_);
lean_ctor_set(v___x_3150_, 0, v_fst_3144_);
v___x_3191_ = v___x_3150_;
goto v_reusejp_3190_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v_fst_3144_);
lean_ctor_set(v_reuseFailAlloc_3192_, 1, v___x_3189_);
v___x_3191_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3190_;
}
v_reusejp_3190_:
{
v_a_3130_ = v___x_3191_;
v_a_3131_ = v_a_3141_;
goto v___jp_3129_;
}
}
}
}
}
}
else
{
lean_object* v___x_3198_; 
lean_dec(v_fst_3144_);
lean_inc(v_a_3141_);
if (v_isShared_3156_ == 0)
{
lean_ctor_set(v___x_3155_, 1, v_a_3141_);
lean_ctor_set(v___x_3155_, 0, v_a_3143_);
v___x_3198_ = v___x_3155_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v_a_3143_);
lean_ctor_set(v_reuseFailAlloc_3209_, 1, v_a_3141_);
v___x_3198_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
lean_object* v___x_3199_; lean_object* v___x_3201_; 
v___x_3199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3199_, 0, v___x_3198_);
if (v_isShared_3151_ == 0)
{
lean_ctor_set(v___x_3150_, 1, v___y_3166_);
lean_ctor_set(v___x_3150_, 0, v___y_3165_);
v___x_3201_ = v___x_3150_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3208_; 
v_reuseFailAlloc_3208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3208_, 0, v___y_3165_);
lean_ctor_set(v_reuseFailAlloc_3208_, 1, v___y_3166_);
v___x_3201_ = v_reuseFailAlloc_3208_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
lean_object* v___x_3203_; 
if (v_isShared_3147_ == 0)
{
lean_ctor_set(v___x_3146_, 1, v___x_3201_);
lean_ctor_set(v___x_3146_, 0, v_fst_3148_);
v___x_3203_ = v___x_3146_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v_fst_3148_);
lean_ctor_set(v_reuseFailAlloc_3207_, 1, v___x_3201_);
v___x_3203_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
lean_object* v___x_3205_; 
if (v_isShared_3161_ == 0)
{
lean_ctor_set(v___x_3160_, 1, v___x_3203_);
lean_ctor_set(v___x_3160_, 0, v___x_3199_);
v___x_3205_ = v___x_3160_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v___x_3199_);
lean_ctor_set(v_reuseFailAlloc_3206_, 1, v___x_3203_);
v___x_3205_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
v_a_3130_ = v___x_3205_;
v_a_3131_ = v_a_3141_;
goto v___jp_3129_;
}
}
}
}
}
}
else
{
lean_object* v___x_3211_; 
lean_del_object(v___x_3160_);
lean_dec(v_fst_3148_);
lean_dec(v_a_3143_);
if (v_isShared_3156_ == 0)
{
lean_ctor_set(v___x_3155_, 1, v___y_3166_);
lean_ctor_set(v___x_3155_, 0, v___y_3165_);
v___x_3211_ = v___x_3155_;
goto v_reusejp_3210_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v___y_3165_);
lean_ctor_set(v_reuseFailAlloc_3219_, 1, v___y_3166_);
v___x_3211_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3210_;
}
v_reusejp_3210_:
{
lean_object* v___x_3212_; lean_object* v___x_3214_; 
v___x_3212_ = lean_box(v_areFormattedAlike_3163_);
if (v_isShared_3151_ == 0)
{
lean_ctor_set(v___x_3150_, 1, v___x_3211_);
lean_ctor_set(v___x_3150_, 0, v___x_3212_);
v___x_3214_ = v___x_3150_;
goto v_reusejp_3213_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v___x_3212_);
lean_ctor_set(v_reuseFailAlloc_3218_, 1, v___x_3211_);
v___x_3214_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3213_;
}
v_reusejp_3213_:
{
lean_object* v___x_3216_; 
if (v_isShared_3147_ == 0)
{
lean_ctor_set(v___x_3146_, 1, v___x_3214_);
v___x_3216_ = v___x_3146_;
goto v_reusejp_3215_;
}
else
{
lean_object* v_reuseFailAlloc_3217_; 
v_reuseFailAlloc_3217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3217_, 0, v_fst_3144_);
lean_ctor_set(v_reuseFailAlloc_3217_, 1, v___x_3214_);
v___x_3216_ = v_reuseFailAlloc_3217_;
goto v_reusejp_3215_;
}
v_reusejp_3215_:
{
v_a_3130_ = v___x_3216_;
v_a_3131_ = v_a_3141_;
goto v___jp_3129_;
}
}
}
}
}
v___jp_3220_:
{
lean_object* v_buckets_3222_; lean_object* v___x_3223_; uint8_t v___x_3224_; 
v_buckets_3222_ = lean_ctor_get(v_partialFormatters_3157_, 1);
v___x_3223_ = lean_array_get_size(v_buckets_3222_);
v___x_3224_ = lean_nat_dec_lt(v___x_3162_, v___x_3223_);
if (v___x_3224_ == 0)
{
v___y_3165_ = v___y_3221_;
v___y_3166_ = v_snd_3153_;
goto v___jp_3164_;
}
else
{
size_t v___x_3225_; size_t v___x_3226_; lean_object* v___x_3227_; 
v___x_3225_ = ((size_t)0ULL);
v___x_3226_ = lean_usize_of_nat(v___x_3223_);
v___x_3227_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(v_buckets_3222_, v___x_3225_, v___x_3226_, v_snd_3153_);
v___y_3165_ = v___y_3221_;
v___y_3166_ = v___x_3227_;
goto v___jp_3164_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3240_; lean_object* v_a_3241_; lean_object* v___x_3243_; uint8_t v_isShared_3244_; uint8_t v_isSharedCheck_3248_; 
lean_dec_ref(v_b_3126_);
lean_dec_ref(v_a_3121_);
v_a_3240_ = lean_ctor_get(v___x_3138_, 0);
v_a_3241_ = lean_ctor_get(v___x_3138_, 1);
v_isSharedCheck_3248_ = !lean_is_exclusive(v___x_3138_);
if (v_isSharedCheck_3248_ == 0)
{
v___x_3243_ = v___x_3138_;
v_isShared_3244_ = v_isSharedCheck_3248_;
goto v_resetjp_3242_;
}
else
{
lean_inc(v_a_3241_);
lean_inc(v_a_3240_);
lean_dec(v___x_3138_);
v___x_3243_ = lean_box(0);
v_isShared_3244_ = v_isSharedCheck_3248_;
goto v_resetjp_3242_;
}
v_resetjp_3242_:
{
lean_object* v___x_3246_; 
if (v_isShared_3244_ == 0)
{
v___x_3246_ = v___x_3243_;
goto v_reusejp_3245_;
}
else
{
lean_object* v_reuseFailAlloc_3247_; 
v_reuseFailAlloc_3247_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3247_, 0, v_a_3240_);
lean_ctor_set(v_reuseFailAlloc_3247_, 1, v_a_3241_);
v___x_3246_ = v_reuseFailAlloc_3247_;
goto v_reusejp_3245_;
}
v_reusejp_3245_:
{
return v___x_3246_;
}
}
}
}
v___jp_3129_:
{
size_t v___x_3132_; size_t v___x_3133_; 
v___x_3132_ = ((size_t)1ULL);
v___x_3133_ = lean_usize_add(v_i_3125_, v___x_3132_);
v_i_3125_ = v___x_3133_;
v_b_3126_ = v_a_3130_;
v___y_3128_ = v_a_3131_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5___boxed(lean_object* v_a_3249_, lean_object* v___x_3250_, lean_object* v_as_3251_, lean_object* v_sz_3252_, lean_object* v_i_3253_, lean_object* v_b_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_){
_start:
{
size_t v_sz_boxed_3257_; size_t v_i_boxed_3258_; lean_object* v_res_3259_; 
v_sz_boxed_3257_ = lean_unbox_usize(v_sz_3252_);
lean_dec(v_sz_3252_);
v_i_boxed_3258_ = lean_unbox_usize(v_i_3253_);
lean_dec(v_i_3253_);
v_res_3259_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(v_a_3249_, v___x_3250_, v_as_3251_, v_sz_boxed_3257_, v_i_boxed_3258_, v_b_3254_, v___y_3255_, v___y_3256_);
lean_dec_ref(v___y_3255_);
lean_dec_ref(v_as_3251_);
lean_dec(v___x_3250_);
return v_res_3259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(size_t v_sz_3260_, size_t v_i_3261_, lean_object* v_bs_3262_){
_start:
{
uint8_t v___x_3263_; 
v___x_3263_ = lean_usize_dec_lt(v_i_3261_, v_sz_3260_);
if (v___x_3263_ == 0)
{
return v_bs_3262_;
}
else
{
lean_object* v_v_3264_; lean_object* v___x_3265_; lean_object* v_bs_x27_3266_; lean_object* v___x_3267_; size_t v___x_3268_; size_t v___x_3269_; lean_object* v___x_3270_; 
v_v_3264_ = lean_array_uget(v_bs_3262_, v_i_3261_);
v___x_3265_ = lean_unsigned_to_nat(0u);
v_bs_x27_3266_ = lean_array_uset(v_bs_3262_, v_i_3261_, v___x_3265_);
v___x_3267_ = l_Lean_Syntax_getKind(v_v_3264_);
v___x_3268_ = ((size_t)1ULL);
v___x_3269_ = lean_usize_add(v_i_3261_, v___x_3268_);
v___x_3270_ = lean_array_uset(v_bs_x27_3266_, v_i_3261_, v___x_3267_);
v_i_3261_ = v___x_3269_;
v_bs_3262_ = v___x_3270_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6___boxed(lean_object* v_sz_3272_, lean_object* v_i_3273_, lean_object* v_bs_3274_){
_start:
{
size_t v_sz_boxed_3275_; size_t v_i_boxed_3276_; lean_object* v_res_3277_; 
v_sz_boxed_3275_ = lean_unbox_usize(v_sz_3272_);
lean_dec(v_sz_3272_);
v_i_boxed_3276_ = lean_unbox_usize(v_i_3273_);
lean_dec(v_i_3273_);
v_res_3277_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(v_sz_boxed_3275_, v_i_boxed_3276_, v_bs_3274_);
return v_res_3277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode(lean_object* v_choiceStx_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_){
_start:
{
lean_object* v___x_3281_; lean_object* v___x_3282_; uint8_t v_areFormattedAlike_3283_; 
v___x_3281_ = l_Lean_Syntax_getNumArgs(v_choiceStx_3278_);
v___x_3282_ = lean_unsigned_to_nat(0u);
v_areFormattedAlike_3283_ = lean_nat_dec_eq(v___x_3281_, v___x_3282_);
if (v_areFormattedAlike_3283_ == 0)
{
lean_object* v_toBacktrackableState_3284_; lean_object* v_shareCommonState_3285_; lean_object* v_freshTagId_3286_; lean_object* v_missingFormatters_3287_; lean_object* v_partialFormatters_3288_; lean_object* v_missingChoiceResolutions_3289_; uint8_t v_areFormattedAlike_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; size_t v_sz_3297_; size_t v___x_3298_; lean_object* v___x_3299_; 
v_toBacktrackableState_3284_ = lean_ctor_get(v_a_3280_, 0);
lean_inc_ref(v_toBacktrackableState_3284_);
v_shareCommonState_3285_ = lean_ctor_get(v_a_3280_, 1);
lean_inc(v_shareCommonState_3285_);
v_freshTagId_3286_ = lean_ctor_get(v_a_3280_, 2);
lean_inc(v_freshTagId_3286_);
v_missingFormatters_3287_ = lean_ctor_get(v_a_3280_, 3);
v_partialFormatters_3288_ = lean_ctor_get(v_a_3280_, 4);
v_missingChoiceResolutions_3289_ = lean_ctor_get(v_a_3280_, 5);
lean_inc_ref(v_missingChoiceResolutions_3289_);
v_areFormattedAlike_3290_ = 1;
v___x_3291_ = lean_box(0);
v___x_3292_ = l_Lean_Syntax_getArgs(v_choiceStx_3278_);
lean_inc_ref(v_partialFormatters_3288_);
lean_inc_ref(v_missingFormatters_3287_);
v___x_3293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3293_, 0, v_missingFormatters_3287_);
lean_ctor_set(v___x_3293_, 1, v_partialFormatters_3288_);
v___x_3294_ = lean_box(v_areFormattedAlike_3290_);
v___x_3295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3295_, 0, v___x_3294_);
lean_ctor_set(v___x_3295_, 1, v___x_3293_);
v___x_3296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3296_, 0, v___x_3291_);
lean_ctor_set(v___x_3296_, 1, v___x_3295_);
v_sz_3297_ = lean_array_size(v___x_3292_);
v___x_3298_ = ((size_t)0ULL);
lean_inc_ref(v_a_3280_);
v___x_3299_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(v_a_3280_, v___x_3281_, v___x_3292_, v_sz_3297_, v___x_3298_, v___x_3296_, v_a_3279_, v_a_3280_);
lean_dec(v___x_3281_);
if (lean_obj_tag(v___x_3299_) == 0)
{
lean_object* v_a_3300_; lean_object* v___x_3302_; uint8_t v_isShared_3303_; uint8_t v_isSharedCheck_3349_; 
v_a_3300_ = lean_ctor_get(v___x_3299_, 0);
v_isSharedCheck_3349_ = !lean_is_exclusive(v___x_3299_);
if (v_isSharedCheck_3349_ == 0)
{
lean_object* v_unused_3350_; 
v_unused_3350_ = lean_ctor_get(v___x_3299_, 1);
lean_dec(v_unused_3350_);
v___x_3302_ = v___x_3299_;
v_isShared_3303_ = v_isSharedCheck_3349_;
goto v_resetjp_3301_;
}
else
{
lean_inc(v_a_3300_);
lean_dec(v___x_3299_);
v___x_3302_ = lean_box(0);
v_isShared_3303_ = v_isSharedCheck_3349_;
goto v_resetjp_3301_;
}
v_resetjp_3301_:
{
lean_object* v_snd_3304_; lean_object* v_snd_3305_; lean_object* v_fst_3306_; lean_object* v_fst_3307_; lean_object* v_fst_3308_; lean_object* v_snd_3309_; lean_object* v___y_3311_; uint8_t v___x_3342_; 
v_snd_3304_ = lean_ctor_get(v_a_3300_, 1);
lean_inc(v_snd_3304_);
v_snd_3305_ = lean_ctor_get(v_snd_3304_, 1);
lean_inc(v_snd_3305_);
v_fst_3306_ = lean_ctor_get(v_a_3300_, 0);
lean_inc(v_fst_3306_);
lean_dec(v_a_3300_);
v_fst_3307_ = lean_ctor_get(v_snd_3304_, 0);
lean_inc(v_fst_3307_);
lean_dec(v_snd_3304_);
v_fst_3308_ = lean_ctor_get(v_snd_3305_, 0);
lean_inc(v_fst_3308_);
v_snd_3309_ = lean_ctor_get(v_snd_3305_, 1);
lean_inc(v_snd_3309_);
lean_dec(v_snd_3305_);
v___x_3342_ = lean_unbox(v_fst_3307_);
lean_dec(v_fst_3307_);
if (v___x_3342_ == 0)
{
lean_dec(v_fst_3306_);
lean_del_object(v___x_3302_);
v___y_3311_ = v_a_3279_;
goto v___jp_3310_;
}
else
{
if (lean_obj_tag(v_fst_3306_) == 1)
{
lean_object* v_val_3343_; lean_object* v_fst_3344_; lean_object* v_snd_3345_; lean_object* v___x_3347_; 
lean_dec(v_snd_3309_);
lean_dec(v_fst_3308_);
lean_dec_ref(v___x_3292_);
lean_dec_ref(v_missingChoiceResolutions_3289_);
lean_dec(v_freshTagId_3286_);
lean_dec(v_shareCommonState_3285_);
lean_dec_ref(v_toBacktrackableState_3284_);
lean_dec(v_choiceStx_3278_);
v_val_3343_ = lean_ctor_get(v_fst_3306_, 0);
lean_inc(v_val_3343_);
lean_dec_ref_known(v_fst_3306_, 1);
v_fst_3344_ = lean_ctor_get(v_val_3343_, 0);
lean_inc(v_fst_3344_);
v_snd_3345_ = lean_ctor_get(v_val_3343_, 1);
lean_inc(v_snd_3345_);
lean_dec(v_val_3343_);
if (v_isShared_3303_ == 0)
{
lean_ctor_set(v___x_3302_, 1, v_snd_3345_);
lean_ctor_set(v___x_3302_, 0, v_fst_3344_);
v___x_3347_ = v___x_3302_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3348_; 
v_reuseFailAlloc_3348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3348_, 0, v_fst_3344_);
lean_ctor_set(v_reuseFailAlloc_3348_, 1, v_snd_3345_);
v___x_3347_ = v_reuseFailAlloc_3348_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
return v___x_3347_;
}
}
else
{
lean_dec(v_fst_3306_);
lean_del_object(v___x_3302_);
v___y_3311_ = v_a_3279_;
goto v___jp_3310_;
}
}
v___jp_3310_:
{
lean_object* v___x_3312_; lean_object* v___x_3313_; 
v___x_3312_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3312_, 0, v_toBacktrackableState_3284_);
lean_ctor_set(v___x_3312_, 1, v_shareCommonState_3285_);
lean_ctor_set(v___x_3312_, 2, v_freshTagId_3286_);
lean_ctor_set(v___x_3312_, 3, v_fst_3308_);
lean_ctor_set(v___x_3312_, 4, v_snd_3309_);
lean_ctor_set(v___x_3312_, 5, v_missingChoiceResolutions_3289_);
lean_inc(v_choiceStx_3278_);
v___x_3313_ = l_Lean_Fmt_fmtRaw(v_areFormattedAlike_3290_, v_choiceStx_3278_, v___y_3311_, v___x_3312_);
if (lean_obj_tag(v___x_3313_) == 0)
{
lean_object* v_a_3314_; lean_object* v_a_3315_; lean_object* v___x_3316_; 
v_a_3314_ = lean_ctor_get(v___x_3313_, 0);
v_a_3315_ = lean_ctor_get(v___x_3313_, 1);
lean_inc(v_a_3315_);
v___x_3316_ = l_Lean_Syntax_getRange_x3f(v_choiceStx_3278_, v_areFormattedAlike_3283_);
lean_dec(v_choiceStx_3278_);
if (lean_obj_tag(v___x_3316_) == 1)
{
lean_object* v___x_3318_; uint8_t v_isShared_3319_; uint8_t v_isSharedCheck_3339_; 
lean_inc(v_a_3314_);
v_isSharedCheck_3339_ = !lean_is_exclusive(v___x_3313_);
if (v_isSharedCheck_3339_ == 0)
{
lean_object* v_unused_3340_; lean_object* v_unused_3341_; 
v_unused_3340_ = lean_ctor_get(v___x_3313_, 1);
lean_dec(v_unused_3340_);
v_unused_3341_ = lean_ctor_get(v___x_3313_, 0);
lean_dec(v_unused_3341_);
v___x_3318_ = v___x_3313_;
v_isShared_3319_ = v_isSharedCheck_3339_;
goto v_resetjp_3317_;
}
else
{
lean_dec(v___x_3313_);
v___x_3318_ = lean_box(0);
v_isShared_3319_ = v_isSharedCheck_3339_;
goto v_resetjp_3317_;
}
v_resetjp_3317_:
{
lean_object* v_val_3320_; lean_object* v_toBacktrackableState_3321_; lean_object* v_shareCommonState_3322_; lean_object* v_freshTagId_3323_; lean_object* v_missingFormatters_3324_; lean_object* v_partialFormatters_3325_; lean_object* v_missingChoiceResolutions_3326_; lean_object* v___x_3328_; uint8_t v_isShared_3329_; uint8_t v_isSharedCheck_3338_; 
v_val_3320_ = lean_ctor_get(v___x_3316_, 0);
lean_inc(v_val_3320_);
lean_dec_ref_known(v___x_3316_, 1);
v_toBacktrackableState_3321_ = lean_ctor_get(v_a_3315_, 0);
v_shareCommonState_3322_ = lean_ctor_get(v_a_3315_, 1);
v_freshTagId_3323_ = lean_ctor_get(v_a_3315_, 2);
v_missingFormatters_3324_ = lean_ctor_get(v_a_3315_, 3);
v_partialFormatters_3325_ = lean_ctor_get(v_a_3315_, 4);
v_missingChoiceResolutions_3326_ = lean_ctor_get(v_a_3315_, 5);
v_isSharedCheck_3338_ = !lean_is_exclusive(v_a_3315_);
if (v_isSharedCheck_3338_ == 0)
{
v___x_3328_ = v_a_3315_;
v_isShared_3329_ = v_isSharedCheck_3338_;
goto v_resetjp_3327_;
}
else
{
lean_inc(v_missingChoiceResolutions_3326_);
lean_inc(v_partialFormatters_3325_);
lean_inc(v_missingFormatters_3324_);
lean_inc(v_freshTagId_3323_);
lean_inc(v_shareCommonState_3322_);
lean_inc(v_toBacktrackableState_3321_);
lean_dec(v_a_3315_);
v___x_3328_ = lean_box(0);
v_isShared_3329_ = v_isSharedCheck_3338_;
goto v_resetjp_3327_;
}
v_resetjp_3327_:
{
lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___x_3333_; 
v___x_3330_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(v_sz_3297_, v___x_3298_, v___x_3292_);
v___x_3331_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_missingChoiceResolutions_3326_, v_val_3320_, v___x_3330_);
if (v_isShared_3329_ == 0)
{
lean_ctor_set(v___x_3328_, 5, v___x_3331_);
v___x_3333_ = v___x_3328_;
goto v_reusejp_3332_;
}
else
{
lean_object* v_reuseFailAlloc_3337_; 
v_reuseFailAlloc_3337_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3337_, 0, v_toBacktrackableState_3321_);
lean_ctor_set(v_reuseFailAlloc_3337_, 1, v_shareCommonState_3322_);
lean_ctor_set(v_reuseFailAlloc_3337_, 2, v_freshTagId_3323_);
lean_ctor_set(v_reuseFailAlloc_3337_, 3, v_missingFormatters_3324_);
lean_ctor_set(v_reuseFailAlloc_3337_, 4, v_partialFormatters_3325_);
lean_ctor_set(v_reuseFailAlloc_3337_, 5, v___x_3331_);
v___x_3333_ = v_reuseFailAlloc_3337_;
goto v_reusejp_3332_;
}
v_reusejp_3332_:
{
lean_object* v___x_3335_; 
if (v_isShared_3319_ == 0)
{
lean_ctor_set(v___x_3318_, 1, v___x_3333_);
v___x_3335_ = v___x_3318_;
goto v_reusejp_3334_;
}
else
{
lean_object* v_reuseFailAlloc_3336_; 
v_reuseFailAlloc_3336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3336_, 0, v_a_3314_);
lean_ctor_set(v_reuseFailAlloc_3336_, 1, v___x_3333_);
v___x_3335_ = v_reuseFailAlloc_3336_;
goto v_reusejp_3334_;
}
v_reusejp_3334_:
{
return v___x_3335_;
}
}
}
}
}
else
{
lean_dec(v___x_3316_);
lean_dec(v_a_3315_);
lean_dec_ref(v___x_3292_);
return v___x_3313_;
}
}
else
{
lean_dec_ref(v___x_3292_);
lean_dec(v_choiceStx_3278_);
return v___x_3313_;
}
}
}
}
else
{
lean_object* v_a_3351_; lean_object* v_a_3352_; lean_object* v___x_3354_; uint8_t v_isShared_3355_; uint8_t v_isSharedCheck_3359_; 
lean_dec_ref(v___x_3292_);
lean_dec_ref(v_missingChoiceResolutions_3289_);
lean_dec(v_freshTagId_3286_);
lean_dec(v_shareCommonState_3285_);
lean_dec_ref(v_toBacktrackableState_3284_);
lean_dec(v_choiceStx_3278_);
v_a_3351_ = lean_ctor_get(v___x_3299_, 0);
v_a_3352_ = lean_ctor_get(v___x_3299_, 1);
v_isSharedCheck_3359_ = !lean_is_exclusive(v___x_3299_);
if (v_isSharedCheck_3359_ == 0)
{
v___x_3354_ = v___x_3299_;
v_isShared_3355_ = v_isSharedCheck_3359_;
goto v_resetjp_3353_;
}
else
{
lean_inc(v_a_3352_);
lean_inc(v_a_3351_);
lean_dec(v___x_3299_);
v___x_3354_ = lean_box(0);
v_isShared_3355_ = v_isSharedCheck_3359_;
goto v_resetjp_3353_;
}
v_resetjp_3353_:
{
lean_object* v___x_3357_; 
if (v_isShared_3355_ == 0)
{
v___x_3357_ = v___x_3354_;
goto v_reusejp_3356_;
}
else
{
lean_object* v_reuseFailAlloc_3358_; 
v_reuseFailAlloc_3358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3358_, 0, v_a_3351_);
lean_ctor_set(v_reuseFailAlloc_3358_, 1, v_a_3352_);
v___x_3357_ = v_reuseFailAlloc_3358_;
goto v_reusejp_3356_;
}
v_reusejp_3356_:
{
return v___x_3357_;
}
}
}
}
else
{
lean_object* v___x_3360_; lean_object* v___x_3361_; 
lean_dec(v___x_3281_);
v___x_3360_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_3361_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_3360_, v_choiceStx_3278_, v_a_3280_);
lean_dec(v_choiceStx_3278_);
return v___x_3361_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode___boxed(lean_object* v_choiceStx_3362_, lean_object* v_a_3363_, lean_object* v_a_3364_){
_start:
{
lean_object* v_res_3365_; 
v_res_3365_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode(v_choiceStx_3362_, v_a_3363_, v_a_3364_);
lean_dec_ref(v_a_3363_);
return v_res_3365_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3366_, lean_object* v_m_3367_, lean_object* v_a_3368_){
_start:
{
lean_object* v___x_3369_; 
v___x_3369_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_m_3367_, v_a_3368_);
return v___x_3369_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3370_, lean_object* v_m_3371_, lean_object* v_a_3372_){
_start:
{
lean_object* v_res_3373_; 
v_res_3373_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1(v_00_u03b2_3370_, v_m_3371_, v_a_3372_);
lean_dec_ref(v_a_3372_);
lean_dec_ref(v_m_3371_);
return v_res_3373_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_3374_, lean_object* v_m_3375_, lean_object* v_a_3376_, lean_object* v_b_3377_){
_start:
{
lean_object* v___x_3378_; 
v___x_3378_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(v_m_3375_, v_a_3376_, v_b_3377_);
return v___x_3378_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8(lean_object* v_00_u03b2_3379_, lean_object* v_a_3380_, lean_object* v_x_3381_){
_start:
{
lean_object* v___x_3382_; 
v___x_3382_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_3380_, v_x_3381_);
return v___x_3382_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___boxed(lean_object* v_00_u03b2_3383_, lean_object* v_a_3384_, lean_object* v_x_3385_){
_start:
{
lean_object* v_res_3386_; 
v_res_3386_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8(v_00_u03b2_3383_, v_a_3384_, v_x_3385_);
lean_dec(v_x_3385_);
lean_dec_ref(v_a_3384_);
return v_res_3386_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11(lean_object* v_00_u03b2_3387_, lean_object* v_a_3388_, lean_object* v_x_3389_){
_start:
{
uint8_t v___x_3390_; 
v___x_3390_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_3388_, v_x_3389_);
return v___x_3390_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___boxed(lean_object* v_00_u03b2_3391_, lean_object* v_a_3392_, lean_object* v_x_3393_){
_start:
{
uint8_t v_res_3394_; lean_object* v_r_3395_; 
v_res_3394_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11(v_00_u03b2_3391_, v_a_3392_, v_x_3393_);
lean_dec(v_x_3393_);
lean_dec_ref(v_a_3392_);
v_r_3395_ = lean_box(v_res_3394_);
return v_r_3395_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12(lean_object* v_00_u03b2_3396_, lean_object* v_data_3397_){
_start:
{
lean_object* v___x_3398_; 
v___x_3398_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(v_data_3397_);
return v___x_3398_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13(lean_object* v_00_u03b2_3399_, lean_object* v_a_3400_, lean_object* v_b_3401_, lean_object* v_x_3402_){
_start:
{
lean_object* v___x_3403_; 
v___x_3403_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_3400_, v_b_3401_, v_x_3402_);
return v___x_3403_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14(lean_object* v_00_u03b2_3404_, lean_object* v_i_3405_, lean_object* v_source_3406_, lean_object* v_target_3407_){
_start:
{
lean_object* v___x_3408_; 
v___x_3408_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(v_i_3405_, v_source_3406_, v_target_3407_);
return v___x_3408_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15(lean_object* v_00_u03b2_3409_, lean_object* v_x_3410_, lean_object* v_x_3411_){
_start:
{
lean_object* v___x_3412_; 
v___x_3412_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(v_x_3410_, v_x_3411_);
return v___x_3412_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(size_t v_sz_3413_, size_t v_i_3414_, lean_object* v_bs_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_){
_start:
{
uint8_t v___x_3418_; 
v___x_3418_ = lean_usize_dec_lt(v_i_3414_, v_sz_3413_);
if (v___x_3418_ == 0)
{
lean_object* v___x_3419_; 
v___x_3419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3419_, 0, v_bs_3415_);
lean_ctor_set(v___x_3419_, 1, v___y_3417_);
return v___x_3419_;
}
else
{
lean_object* v_v_3420_; lean_object* v___x_3421_; 
v_v_3420_ = lean_array_uget_borrowed(v_bs_3415_, v_i_3414_);
lean_inc(v_v_3420_);
v___x_3421_ = l_Lean_Fmt_fmt(v_v_3420_, v___y_3416_, v___y_3417_);
if (lean_obj_tag(v___x_3421_) == 0)
{
lean_object* v_a_3422_; lean_object* v_a_3423_; lean_object* v___x_3424_; lean_object* v_bs_x27_3425_; size_t v___x_3426_; size_t v___x_3427_; lean_object* v___x_3428_; 
v_a_3422_ = lean_ctor_get(v___x_3421_, 0);
lean_inc(v_a_3422_);
v_a_3423_ = lean_ctor_get(v___x_3421_, 1);
lean_inc(v_a_3423_);
lean_dec_ref_known(v___x_3421_, 2);
v___x_3424_ = lean_unsigned_to_nat(0u);
v_bs_x27_3425_ = lean_array_uset(v_bs_3415_, v_i_3414_, v___x_3424_);
v___x_3426_ = ((size_t)1ULL);
v___x_3427_ = lean_usize_add(v_i_3414_, v___x_3426_);
v___x_3428_ = lean_array_uset(v_bs_x27_3425_, v_i_3414_, v_a_3422_);
v_i_3414_ = v___x_3427_;
v_bs_3415_ = v___x_3428_;
v___y_3417_ = v_a_3423_;
goto _start;
}
else
{
lean_object* v_a_3430_; lean_object* v_a_3431_; lean_object* v___x_3433_; uint8_t v_isShared_3434_; uint8_t v_isSharedCheck_3438_; 
lean_dec_ref(v_bs_3415_);
v_a_3430_ = lean_ctor_get(v___x_3421_, 0);
v_a_3431_ = lean_ctor_get(v___x_3421_, 1);
v_isSharedCheck_3438_ = !lean_is_exclusive(v___x_3421_);
if (v_isSharedCheck_3438_ == 0)
{
v___x_3433_ = v___x_3421_;
v_isShared_3434_ = v_isSharedCheck_3438_;
goto v_resetjp_3432_;
}
else
{
lean_inc(v_a_3431_);
lean_inc(v_a_3430_);
lean_dec(v___x_3421_);
v___x_3433_ = lean_box(0);
v_isShared_3434_ = v_isSharedCheck_3438_;
goto v_resetjp_3432_;
}
v_resetjp_3432_:
{
lean_object* v___x_3436_; 
if (v_isShared_3434_ == 0)
{
v___x_3436_ = v___x_3433_;
goto v_reusejp_3435_;
}
else
{
lean_object* v_reuseFailAlloc_3437_; 
v_reuseFailAlloc_3437_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3437_, 0, v_a_3430_);
lean_ctor_set(v_reuseFailAlloc_3437_, 1, v_a_3431_);
v___x_3436_ = v_reuseFailAlloc_3437_;
goto v_reusejp_3435_;
}
v_reusejp_3435_:
{
return v___x_3436_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1___boxed(lean_object* v_sz_3439_, lean_object* v_i_3440_, lean_object* v_bs_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_){
_start:
{
size_t v_sz_boxed_3444_; size_t v_i_boxed_3445_; lean_object* v_res_3446_; 
v_sz_boxed_3444_ = lean_unbox_usize(v_sz_3439_);
lean_dec(v_sz_3439_);
v_i_boxed_3445_ = lean_unbox_usize(v_i_3440_);
lean_dec(v_i_3440_);
v_res_3446_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_boxed_3444_, v_i_boxed_3445_, v_bs_3441_, v___y_3442_, v___y_3443_);
lean_dec_ref(v___y_3442_);
return v_res_3446_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_3447_, lean_object* v_x_3448_){
_start:
{
if (lean_obj_tag(v_x_3448_) == 0)
{
return v_x_3447_;
}
else
{
lean_object* v_key_3449_; lean_object* v_value_3450_; lean_object* v_tail_3451_; lean_object* v___x_3453_; uint8_t v_isShared_3454_; uint8_t v_isSharedCheck_3477_; 
v_key_3449_ = lean_ctor_get(v_x_3448_, 0);
v_value_3450_ = lean_ctor_get(v_x_3448_, 1);
v_tail_3451_ = lean_ctor_get(v_x_3448_, 2);
v_isSharedCheck_3477_ = !lean_is_exclusive(v_x_3448_);
if (v_isSharedCheck_3477_ == 0)
{
v___x_3453_ = v_x_3448_;
v_isShared_3454_ = v_isSharedCheck_3477_;
goto v_resetjp_3452_;
}
else
{
lean_inc(v_tail_3451_);
lean_inc(v_value_3450_);
lean_inc(v_key_3449_);
lean_dec(v_x_3448_);
v___x_3453_ = lean_box(0);
v_isShared_3454_ = v_isSharedCheck_3477_;
goto v_resetjp_3452_;
}
v_resetjp_3452_:
{
lean_object* v___x_3455_; uint64_t v___y_3457_; 
v___x_3455_ = lean_array_get_size(v_x_3447_);
if (lean_obj_tag(v_key_3449_) == 0)
{
uint64_t v___x_3475_; 
v___x_3475_ = 1723ULL;
v___y_3457_ = v___x_3475_;
goto v___jp_3456_;
}
else
{
uint64_t v_hash_3476_; 
v_hash_3476_ = lean_ctor_get_uint64(v_key_3449_, sizeof(void*)*2);
v___y_3457_ = v_hash_3476_;
goto v___jp_3456_;
}
v___jp_3456_:
{
uint64_t v___x_3458_; uint64_t v___x_3459_; uint64_t v_fold_3460_; uint64_t v___x_3461_; uint64_t v___x_3462_; uint64_t v___x_3463_; size_t v___x_3464_; size_t v___x_3465_; size_t v___x_3466_; size_t v___x_3467_; size_t v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3471_; 
v___x_3458_ = 32ULL;
v___x_3459_ = lean_uint64_shift_right(v___y_3457_, v___x_3458_);
v_fold_3460_ = lean_uint64_xor(v___y_3457_, v___x_3459_);
v___x_3461_ = 16ULL;
v___x_3462_ = lean_uint64_shift_right(v_fold_3460_, v___x_3461_);
v___x_3463_ = lean_uint64_xor(v_fold_3460_, v___x_3462_);
v___x_3464_ = lean_uint64_to_usize(v___x_3463_);
v___x_3465_ = lean_usize_of_nat(v___x_3455_);
v___x_3466_ = ((size_t)1ULL);
v___x_3467_ = lean_usize_sub(v___x_3465_, v___x_3466_);
v___x_3468_ = lean_usize_land(v___x_3464_, v___x_3467_);
v___x_3469_ = lean_array_uget_borrowed(v_x_3447_, v___x_3468_);
lean_inc(v___x_3469_);
if (v_isShared_3454_ == 0)
{
lean_ctor_set(v___x_3453_, 2, v___x_3469_);
v___x_3471_ = v___x_3453_;
goto v_reusejp_3470_;
}
else
{
lean_object* v_reuseFailAlloc_3474_; 
v_reuseFailAlloc_3474_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3474_, 0, v_key_3449_);
lean_ctor_set(v_reuseFailAlloc_3474_, 1, v_value_3450_);
lean_ctor_set(v_reuseFailAlloc_3474_, 2, v___x_3469_);
v___x_3471_ = v_reuseFailAlloc_3474_;
goto v_reusejp_3470_;
}
v_reusejp_3470_:
{
lean_object* v___x_3472_; 
v___x_3472_ = lean_array_uset(v_x_3447_, v___x_3468_, v___x_3471_);
v_x_3447_ = v___x_3472_;
v_x_3448_ = v_tail_3451_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(lean_object* v_i_3478_, lean_object* v_source_3479_, lean_object* v_target_3480_){
_start:
{
lean_object* v___x_3481_; uint8_t v___x_3482_; 
v___x_3481_ = lean_array_get_size(v_source_3479_);
v___x_3482_ = lean_nat_dec_lt(v_i_3478_, v___x_3481_);
if (v___x_3482_ == 0)
{
lean_dec_ref(v_source_3479_);
lean_dec(v_i_3478_);
return v_target_3480_;
}
else
{
lean_object* v_es_3483_; lean_object* v___x_3484_; lean_object* v_source_3485_; lean_object* v_target_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; 
v_es_3483_ = lean_array_fget(v_source_3479_, v_i_3478_);
v___x_3484_ = lean_box(0);
v_source_3485_ = lean_array_fset(v_source_3479_, v_i_3478_, v___x_3484_);
v_target_3486_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(v_target_3480_, v_es_3483_);
v___x_3487_ = lean_unsigned_to_nat(1u);
v___x_3488_ = lean_nat_add(v_i_3478_, v___x_3487_);
lean_dec(v_i_3478_);
v_i_3478_ = v___x_3488_;
v_source_3479_ = v_source_3485_;
v_target_3480_ = v_target_3486_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(lean_object* v_data_3490_){
_start:
{
lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v_nbuckets_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; 
v___x_3491_ = lean_array_get_size(v_data_3490_);
v___x_3492_ = lean_unsigned_to_nat(2u);
v_nbuckets_3493_ = lean_nat_mul(v___x_3491_, v___x_3492_);
v___x_3494_ = lean_unsigned_to_nat(0u);
v___x_3495_ = lean_box(0);
v___x_3496_ = lean_mk_array(v_nbuckets_3493_, v___x_3495_);
v___x_3497_ = lean_array_propagate_mark(v_data_3490_, v___x_3496_);
v___x_3498_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(v___x_3494_, v_data_3490_, v___x_3497_);
return v___x_3498_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(lean_object* v_m_3499_, lean_object* v_a_3500_, lean_object* v_b_3501_){
_start:
{
lean_object* v_size_3502_; lean_object* v_buckets_3503_; lean_object* v___x_3504_; uint64_t v___y_3506_; 
v_size_3502_ = lean_ctor_get(v_m_3499_, 0);
v_buckets_3503_ = lean_ctor_get(v_m_3499_, 1);
v___x_3504_ = lean_array_get_size(v_buckets_3503_);
if (lean_obj_tag(v_a_3500_) == 0)
{
uint64_t v___x_3543_; 
v___x_3543_ = 1723ULL;
v___y_3506_ = v___x_3543_;
goto v___jp_3505_;
}
else
{
uint64_t v_hash_3544_; 
v_hash_3544_ = lean_ctor_get_uint64(v_a_3500_, sizeof(void*)*2);
v___y_3506_ = v_hash_3544_;
goto v___jp_3505_;
}
v___jp_3505_:
{
uint64_t v___x_3507_; uint64_t v___x_3508_; uint64_t v_fold_3509_; uint64_t v___x_3510_; uint64_t v___x_3511_; uint64_t v___x_3512_; size_t v___x_3513_; size_t v___x_3514_; size_t v___x_3515_; size_t v___x_3516_; size_t v___x_3517_; lean_object* v_bkt_3518_; uint8_t v___x_3519_; 
v___x_3507_ = 32ULL;
v___x_3508_ = lean_uint64_shift_right(v___y_3506_, v___x_3507_);
v_fold_3509_ = lean_uint64_xor(v___y_3506_, v___x_3508_);
v___x_3510_ = 16ULL;
v___x_3511_ = lean_uint64_shift_right(v_fold_3509_, v___x_3510_);
v___x_3512_ = lean_uint64_xor(v_fold_3509_, v___x_3511_);
v___x_3513_ = lean_uint64_to_usize(v___x_3512_);
v___x_3514_ = lean_usize_of_nat(v___x_3504_);
v___x_3515_ = ((size_t)1ULL);
v___x_3516_ = lean_usize_sub(v___x_3514_, v___x_3515_);
v___x_3517_ = lean_usize_land(v___x_3513_, v___x_3516_);
v_bkt_3518_ = lean_array_uget_borrowed(v_buckets_3503_, v___x_3517_);
v___x_3519_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_3500_, v_bkt_3518_);
if (v___x_3519_ == 0)
{
lean_object* v___x_3521_; uint8_t v_isShared_3522_; uint8_t v_isSharedCheck_3540_; 
lean_inc_ref(v_buckets_3503_);
lean_inc(v_size_3502_);
v_isSharedCheck_3540_ = !lean_is_exclusive(v_m_3499_);
if (v_isSharedCheck_3540_ == 0)
{
lean_object* v_unused_3541_; lean_object* v_unused_3542_; 
v_unused_3541_ = lean_ctor_get(v_m_3499_, 1);
lean_dec(v_unused_3541_);
v_unused_3542_ = lean_ctor_get(v_m_3499_, 0);
lean_dec(v_unused_3542_);
v___x_3521_ = v_m_3499_;
v_isShared_3522_ = v_isSharedCheck_3540_;
goto v_resetjp_3520_;
}
else
{
lean_dec(v_m_3499_);
v___x_3521_ = lean_box(0);
v_isShared_3522_ = v_isSharedCheck_3540_;
goto v_resetjp_3520_;
}
v_resetjp_3520_:
{
lean_object* v___x_3523_; lean_object* v_size_x27_3524_; lean_object* v___x_3525_; lean_object* v_buckets_x27_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; uint8_t v___x_3532_; 
v___x_3523_ = lean_unsigned_to_nat(1u);
v_size_x27_3524_ = lean_nat_add(v_size_3502_, v___x_3523_);
lean_dec(v_size_3502_);
lean_inc(v_bkt_3518_);
v___x_3525_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3525_, 0, v_a_3500_);
lean_ctor_set(v___x_3525_, 1, v_b_3501_);
lean_ctor_set(v___x_3525_, 2, v_bkt_3518_);
v_buckets_x27_3526_ = lean_array_uset(v_buckets_3503_, v___x_3517_, v___x_3525_);
v___x_3527_ = lean_unsigned_to_nat(4u);
v___x_3528_ = lean_nat_mul(v_size_x27_3524_, v___x_3527_);
v___x_3529_ = lean_unsigned_to_nat(3u);
v___x_3530_ = lean_nat_div(v___x_3528_, v___x_3529_);
lean_dec(v___x_3528_);
v___x_3531_ = lean_array_get_size(v_buckets_x27_3526_);
v___x_3532_ = lean_nat_dec_le(v___x_3530_, v___x_3531_);
lean_dec(v___x_3530_);
if (v___x_3532_ == 0)
{
lean_object* v_val_3533_; lean_object* v___x_3535_; 
v_val_3533_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(v_buckets_x27_3526_);
if (v_isShared_3522_ == 0)
{
lean_ctor_set(v___x_3521_, 1, v_val_3533_);
lean_ctor_set(v___x_3521_, 0, v_size_x27_3524_);
v___x_3535_ = v___x_3521_;
goto v_reusejp_3534_;
}
else
{
lean_object* v_reuseFailAlloc_3536_; 
v_reuseFailAlloc_3536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3536_, 0, v_size_x27_3524_);
lean_ctor_set(v_reuseFailAlloc_3536_, 1, v_val_3533_);
v___x_3535_ = v_reuseFailAlloc_3536_;
goto v_reusejp_3534_;
}
v_reusejp_3534_:
{
return v___x_3535_;
}
}
else
{
lean_object* v___x_3538_; 
if (v_isShared_3522_ == 0)
{
lean_ctor_set(v___x_3521_, 1, v_buckets_x27_3526_);
lean_ctor_set(v___x_3521_, 0, v_size_x27_3524_);
v___x_3538_ = v___x_3521_;
goto v_reusejp_3537_;
}
else
{
lean_object* v_reuseFailAlloc_3539_; 
v_reuseFailAlloc_3539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3539_, 0, v_size_x27_3524_);
lean_ctor_set(v_reuseFailAlloc_3539_, 1, v_buckets_x27_3526_);
v___x_3538_ = v_reuseFailAlloc_3539_;
goto v_reusejp_3537_;
}
v_reusejp_3537_:
{
return v___x_3538_;
}
}
}
}
else
{
lean_dec(v_b_3501_);
lean_dec(v_a_3500_);
return v_m_3499_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixOperator(lean_object* v_op_3545_, lean_object* v_stx_3546_, lean_object* v_a_3547_, lean_object* v_a_3548_){
_start:
{
uint8_t v_sparse_3549_; uint8_t v_separateFinalOperand_3550_; lean_object* v_precs_x3f_3551_; lean_object* v_extendedChainKinds_3552_; lean_object* v___x_3554_; uint8_t v_isShared_3555_; uint8_t v_isSharedCheck_3593_; 
v_sparse_3549_ = lean_ctor_get_uint8(v_op_3545_, sizeof(void*)*2);
v_separateFinalOperand_3550_ = lean_ctor_get_uint8(v_op_3545_, sizeof(void*)*2 + 1);
v_precs_x3f_3551_ = lean_ctor_get(v_op_3545_, 0);
v_extendedChainKinds_3552_ = lean_ctor_get(v_op_3545_, 1);
v_isSharedCheck_3593_ = !lean_is_exclusive(v_op_3545_);
if (v_isSharedCheck_3593_ == 0)
{
v___x_3554_ = v_op_3545_;
v_isShared_3555_ = v_isSharedCheck_3593_;
goto v_resetjp_3553_;
}
else
{
lean_inc(v_extendedChainKinds_3552_);
lean_inc(v_precs_x3f_3551_);
lean_dec(v_op_3545_);
v___x_3554_ = lean_box(0);
v_isShared_3555_ = v_isSharedCheck_3593_;
goto v_resetjp_3553_;
}
v_resetjp_3553_:
{
lean_object* v_env_3556_; lean_object* v_opts_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3562_; 
v_env_3556_ = lean_ctor_get(v_a_3547_, 0);
v_opts_3557_ = lean_ctor_get(v_a_3547_, 3);
lean_inc(v_stx_3546_);
v___x_3558_ = l_Lean_Syntax_getKind(v_stx_3546_);
v___x_3559_ = lean_box(0);
v___x_3560_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(v_extendedChainKinds_3552_, v___x_3558_, v___x_3559_);
if (v_isShared_3555_ == 0)
{
lean_ctor_set(v___x_3554_, 1, v___x_3560_);
v___x_3562_ = v___x_3554_;
goto v_reusejp_3561_;
}
else
{
lean_object* v_reuseFailAlloc_3592_; 
v_reuseFailAlloc_3592_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3592_, 0, v_precs_x3f_3551_);
lean_ctor_set(v_reuseFailAlloc_3592_, 1, v___x_3560_);
lean_ctor_set_uint8(v_reuseFailAlloc_3592_, sizeof(void*)*2, v_sparse_3549_);
lean_ctor_set_uint8(v_reuseFailAlloc_3592_, sizeof(void*)*2 + 1, v_separateFinalOperand_3550_);
v___x_3562_ = v_reuseFailAlloc_3592_;
goto v_reusejp_3561_;
}
v_reusejp_3561_:
{
lean_object* v___x_3563_; size_t v_sz_3564_; size_t v___x_3565_; lean_object* v___x_3566_; 
lean_inc_ref(v_env_3556_);
v___x_3563_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_3556_, v_opts_3557_, v___x_3562_, v_stx_3546_);
lean_dec_ref(v___x_3562_);
v_sz_3564_ = lean_array_size(v___x_3563_);
v___x_3565_ = ((size_t)0ULL);
v___x_3566_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_3564_, v___x_3565_, v___x_3563_, v_a_3547_, v_a_3548_);
if (lean_obj_tag(v___x_3566_) == 0)
{
lean_object* v_a_3567_; lean_object* v_a_3568_; lean_object* v___x_3570_; uint8_t v_isShared_3571_; uint8_t v_isSharedCheck_3582_; 
v_a_3567_ = lean_ctor_get(v___x_3566_, 0);
v_a_3568_ = lean_ctor_get(v___x_3566_, 1);
v_isSharedCheck_3582_ = !lean_is_exclusive(v___x_3566_);
if (v_isSharedCheck_3582_ == 0)
{
v___x_3570_ = v___x_3566_;
v_isShared_3571_ = v_isSharedCheck_3582_;
goto v_resetjp_3569_;
}
else
{
lean_inc(v_a_3568_);
lean_inc(v_a_3567_);
lean_dec(v___x_3566_);
v___x_3570_ = lean_box(0);
v_isShared_3571_ = v_isSharedCheck_3582_;
goto v_resetjp_3569_;
}
v_resetjp_3569_:
{
lean_object* v___y_3573_; uint8_t v___x_3578_; 
v___x_3578_ = 1;
if (v_sparse_3549_ == 0)
{
lean_object* v___x_3579_; 
v___x_3579_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3579_, 0, v___x_3578_);
lean_ctor_set_uint8(v___x_3579_, 1, v_sparse_3549_);
lean_ctor_set_uint8(v___x_3579_, 2, v___x_3578_);
lean_ctor_set_uint8(v___x_3579_, 3, v___x_3578_);
v___y_3573_ = v___x_3579_;
goto v___jp_3572_;
}
else
{
uint8_t v___x_3580_; lean_object* v___x_3581_; 
v___x_3580_ = 0;
v___x_3581_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_3581_, 0, v___x_3578_);
lean_ctor_set_uint8(v___x_3581_, 1, v___x_3580_);
lean_ctor_set_uint8(v___x_3581_, 2, v___x_3578_);
lean_ctor_set_uint8(v___x_3581_, 3, v___x_3580_);
lean_ctor_set_uint8(v___x_3581_, 4, v_separateFinalOperand_3550_);
v___y_3573_ = v___x_3581_;
goto v___jp_3572_;
}
v___jp_3572_:
{
lean_object* v___x_3574_; lean_object* v___x_3576_; 
v___x_3574_ = l_Lean_Fmt_Layouts_infixOperator(v_a_3567_, v___y_3573_);
lean_dec_ref(v___y_3573_);
if (v_isShared_3571_ == 0)
{
lean_ctor_set(v___x_3570_, 0, v___x_3574_);
v___x_3576_ = v___x_3570_;
goto v_reusejp_3575_;
}
else
{
lean_object* v_reuseFailAlloc_3577_; 
v_reuseFailAlloc_3577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3577_, 0, v___x_3574_);
lean_ctor_set(v_reuseFailAlloc_3577_, 1, v_a_3568_);
v___x_3576_ = v_reuseFailAlloc_3577_;
goto v_reusejp_3575_;
}
v_reusejp_3575_:
{
return v___x_3576_;
}
}
}
}
else
{
lean_object* v_a_3583_; lean_object* v_a_3584_; lean_object* v___x_3586_; uint8_t v_isShared_3587_; uint8_t v_isSharedCheck_3591_; 
v_a_3583_ = lean_ctor_get(v___x_3566_, 0);
v_a_3584_ = lean_ctor_get(v___x_3566_, 1);
v_isSharedCheck_3591_ = !lean_is_exclusive(v___x_3566_);
if (v_isSharedCheck_3591_ == 0)
{
v___x_3586_ = v___x_3566_;
v_isShared_3587_ = v_isSharedCheck_3591_;
goto v_resetjp_3585_;
}
else
{
lean_inc(v_a_3584_);
lean_inc(v_a_3583_);
lean_dec(v___x_3566_);
v___x_3586_ = lean_box(0);
v_isShared_3587_ = v_isSharedCheck_3591_;
goto v_resetjp_3585_;
}
v_resetjp_3585_:
{
lean_object* v___x_3589_; 
if (v_isShared_3587_ == 0)
{
v___x_3589_ = v___x_3586_;
goto v_reusejp_3588_;
}
else
{
lean_object* v_reuseFailAlloc_3590_; 
v_reuseFailAlloc_3590_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3590_, 0, v_a_3583_);
lean_ctor_set(v_reuseFailAlloc_3590_, 1, v_a_3584_);
v___x_3589_ = v_reuseFailAlloc_3590_;
goto v_reusejp_3588_;
}
v_reusejp_3588_:
{
return v___x_3589_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixOperator___boxed(lean_object* v_op_3594_, lean_object* v_stx_3595_, lean_object* v_a_3596_, lean_object* v_a_3597_){
_start:
{
lean_object* v_res_3598_; 
v_res_3598_ = l_Lean_Fmt_fmtInfixOperator(v_op_3594_, v_stx_3595_, v_a_3596_, v_a_3597_);
lean_dec_ref(v_a_3596_);
return v_res_3598_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0(lean_object* v_00_u03b2_3599_, lean_object* v_m_3600_, lean_object* v_a_3601_, lean_object* v_b_3602_){
_start:
{
lean_object* v___x_3603_; 
v___x_3603_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(v_m_3600_, v_a_3601_, v_b_3602_);
return v___x_3603_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0(lean_object* v_00_u03b2_3604_, lean_object* v_data_3605_){
_start:
{
lean_object* v___x_3606_; 
v___x_3606_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(v_data_3605_);
return v___x_3606_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3607_, lean_object* v_i_3608_, lean_object* v_source_3609_, lean_object* v_target_3610_){
_start:
{
lean_object* v___x_3611_; 
v___x_3611_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(v_i_3608_, v_source_3609_, v_target_3610_);
return v___x_3611_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_3612_, lean_object* v_x_3613_, lean_object* v_x_3614_){
_start:
{
lean_object* v___x_3615_; 
v___x_3615_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(v_x_3613_, v_x_3614_);
return v___x_3615_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(lean_object* v_x_3616_, lean_object* v_x_3617_){
_start:
{
if (lean_obj_tag(v_x_3616_) == 0)
{
if (lean_obj_tag(v_x_3617_) == 0)
{
uint8_t v___x_3618_; 
v___x_3618_ = 1;
return v___x_3618_;
}
else
{
uint8_t v___x_3619_; 
v___x_3619_ = 0;
return v___x_3619_;
}
}
else
{
if (lean_obj_tag(v_x_3617_) == 0)
{
uint8_t v___x_3620_; 
v___x_3620_ = 0;
return v___x_3620_;
}
else
{
lean_object* v_val_3621_; lean_object* v_val_3622_; uint8_t v___x_3623_; 
v_val_3621_ = lean_ctor_get(v_x_3616_, 0);
v_val_3622_ = lean_ctor_get(v_x_3617_, 0);
v___x_3623_ = lean_string_dec_eq(v_val_3621_, v_val_3622_);
return v___x_3623_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0___boxed(lean_object* v_x_3624_, lean_object* v_x_3625_){
_start:
{
uint8_t v_res_3626_; lean_object* v_r_3627_; 
v_res_3626_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v_x_3624_, v_x_3625_);
lean_dec(v_x_3625_);
lean_dec(v_x_3624_);
v_r_3627_ = lean_box(v_res_3626_);
return v_r_3627_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(lean_object* v_msg_3628_){
_start:
{
lean_object* v___x_3629_; lean_object* v___x_3630_; 
v___x_3629_ = l_String_instInhabitedSlice;
v___x_3630_ = lean_panic_fn_borrowed(v___x_3629_, v_msg_3628_);
return v___x_3630_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(lean_object* v_s_3631_, lean_object* v_a_3632_, uint8_t v_b_3633_){
_start:
{
lean_object* v_str_3634_; lean_object* v_startInclusive_3635_; lean_object* v_endExclusive_3636_; lean_object* v___x_3637_; uint8_t v_decide_3638_; 
v_str_3634_ = lean_ctor_get(v_s_3631_, 0);
v_startInclusive_3635_ = lean_ctor_get(v_s_3631_, 1);
v_endExclusive_3636_ = lean_ctor_get(v_s_3631_, 2);
v___x_3637_ = lean_nat_sub(v_endExclusive_3636_, v_startInclusive_3635_);
v_decide_3638_ = lean_nat_dec_eq(v_a_3632_, v___x_3637_);
lean_dec(v___x_3637_);
if (v_decide_3638_ == 0)
{
lean_object* v___x_3639_; uint32_t v___x_3640_; uint32_t v___x_3641_; uint8_t v___x_3642_; 
v___x_3639_ = lean_nat_add(v_startInclusive_3635_, v_a_3632_);
lean_dec(v_a_3632_);
v___x_3640_ = lean_string_utf8_get_fast(v_str_3634_, v___x_3639_);
v___x_3641_ = l_Lean_idEndEscape;
v___x_3642_ = lean_uint32_dec_eq(v___x_3640_, v___x_3641_);
if (v___x_3642_ == 0)
{
lean_object* v___x_3643_; lean_object* v___x_3644_; 
v___x_3643_ = lean_string_utf8_next_fast(v_str_3634_, v___x_3639_);
lean_dec(v___x_3639_);
v___x_3644_ = lean_nat_sub(v___x_3643_, v_startInclusive_3635_);
v_a_3632_ = v___x_3644_;
v_b_3633_ = v___x_3642_;
goto _start;
}
else
{
lean_dec(v___x_3639_);
return v___x_3642_;
}
}
else
{
lean_dec(v_a_3632_);
return v_b_3633_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg___boxed(lean_object* v_s_3646_, lean_object* v_a_3647_, lean_object* v_b_3648_){
_start:
{
uint8_t v_b_boxed_3649_; uint8_t v_res_3650_; lean_object* v_r_3651_; 
v_b_boxed_3649_ = lean_unbox(v_b_3648_);
v_res_3650_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3646_, v_a_3647_, v_b_boxed_3649_);
lean_dec_ref(v_s_3646_);
v_r_3651_ = lean_box(v_res_3650_);
return v_r_3651_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(lean_object* v_s_3652_){
_start:
{
lean_object* v_searcher_3653_; uint8_t v___x_3654_; uint8_t v___x_3655_; 
v_searcher_3653_ = lean_unsigned_to_nat(0u);
v___x_3654_ = 0;
v___x_3655_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3652_, v_searcher_3653_, v___x_3654_);
return v___x_3655_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1___boxed(lean_object* v_s_3656_){
_start:
{
uint8_t v_res_3657_; lean_object* v_r_3658_; 
v_res_3657_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v_s_3656_);
lean_dec_ref(v_s_3656_);
v_r_3658_ = lean_box(v_res_3657_);
return v_r_3658_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(lean_object* v_s_3659_, lean_object* v_pos_3660_){
_start:
{
lean_object* v_str_3661_; lean_object* v_startInclusive_3662_; lean_object* v_endExclusive_3663_; lean_object* v___x_3664_; lean_object* v___x_3673_; lean_object* v___x_3674_; uint8_t v_decide_3675_; 
v_str_3661_ = lean_ctor_get(v_s_3659_, 0);
v_startInclusive_3662_ = lean_ctor_get(v_s_3659_, 1);
v_endExclusive_3663_ = lean_ctor_get(v_s_3659_, 2);
v___x_3664_ = lean_nat_add(v_startInclusive_3662_, v_pos_3660_);
v___x_3673_ = lean_unsigned_to_nat(0u);
v___x_3674_ = lean_nat_sub(v_endExclusive_3663_, v___x_3664_);
v_decide_3675_ = lean_nat_dec_eq(v___x_3673_, v___x_3674_);
lean_dec(v___x_3674_);
if (v_decide_3675_ == 0)
{
uint32_t v___x_3676_; uint32_t v___x_3698_; uint8_t v___x_3699_; 
v___x_3676_ = lean_string_utf8_get_fast(v_str_3661_, v___x_3664_);
v___x_3698_ = 65;
v___x_3699_ = lean_uint32_dec_le(v___x_3698_, v___x_3676_);
if (v___x_3699_ == 0)
{
goto v___jp_3693_;
}
else
{
uint32_t v___x_3700_; uint8_t v___x_3701_; 
v___x_3700_ = 90;
v___x_3701_ = lean_uint32_dec_le(v___x_3676_, v___x_3700_);
if (v___x_3701_ == 0)
{
goto v___jp_3693_;
}
else
{
goto v___jp_3665_;
}
}
v___jp_3677_:
{
uint32_t v___x_3678_; uint8_t v___x_3679_; 
v___x_3678_ = 95;
v___x_3679_ = lean_uint32_dec_eq(v___x_3676_, v___x_3678_);
if (v___x_3679_ == 0)
{
uint32_t v___x_3680_; uint8_t v___x_3681_; 
v___x_3680_ = 39;
v___x_3681_ = lean_uint32_dec_eq(v___x_3676_, v___x_3680_);
if (v___x_3681_ == 0)
{
uint32_t v___x_3682_; uint8_t v___x_3683_; 
v___x_3682_ = 33;
v___x_3683_ = lean_uint32_dec_eq(v___x_3676_, v___x_3682_);
if (v___x_3683_ == 0)
{
uint32_t v___x_3684_; uint8_t v___x_3685_; 
v___x_3684_ = 63;
v___x_3685_ = lean_uint32_dec_eq(v___x_3676_, v___x_3684_);
if (v___x_3685_ == 0)
{
uint8_t v___x_3686_; 
v___x_3686_ = l_Lean_isLetterLike(v___x_3676_);
if (v___x_3686_ == 0)
{
uint8_t v___x_3687_; 
v___x_3687_ = l_Lean_isSubScriptAlnum(v___x_3676_);
if (v___x_3687_ == 0)
{
lean_dec(v___x_3664_);
return v_pos_3660_;
}
else
{
goto v___jp_3665_;
}
}
else
{
goto v___jp_3665_;
}
}
else
{
goto v___jp_3665_;
}
}
else
{
goto v___jp_3665_;
}
}
else
{
goto v___jp_3665_;
}
}
else
{
goto v___jp_3665_;
}
}
v___jp_3688_:
{
uint32_t v___x_3689_; uint8_t v___x_3690_; 
v___x_3689_ = 48;
v___x_3690_ = lean_uint32_dec_le(v___x_3689_, v___x_3676_);
if (v___x_3690_ == 0)
{
goto v___jp_3677_;
}
else
{
uint32_t v___x_3691_; uint8_t v___x_3692_; 
v___x_3691_ = 57;
v___x_3692_ = lean_uint32_dec_le(v___x_3676_, v___x_3691_);
if (v___x_3692_ == 0)
{
goto v___jp_3677_;
}
else
{
goto v___jp_3665_;
}
}
}
v___jp_3693_:
{
uint32_t v___x_3694_; uint8_t v___x_3695_; 
v___x_3694_ = 97;
v___x_3695_ = lean_uint32_dec_le(v___x_3694_, v___x_3676_);
if (v___x_3695_ == 0)
{
goto v___jp_3688_;
}
else
{
uint32_t v___x_3696_; uint8_t v___x_3697_; 
v___x_3696_ = 122;
v___x_3697_ = lean_uint32_dec_le(v___x_3676_, v___x_3696_);
if (v___x_3697_ == 0)
{
goto v___jp_3688_;
}
else
{
goto v___jp_3665_;
}
}
}
}
else
{
lean_dec(v___x_3664_);
return v_pos_3660_;
}
v___jp_3665_:
{
lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; uint8_t v___x_3671_; 
v___x_3666_ = lean_string_utf8_next_fast(v_str_3661_, v___x_3664_);
v___x_3667_ = lean_nat_sub(v___x_3666_, v___x_3664_);
lean_dec(v___x_3664_);
v___x_3668_ = lean_nat_add(v_pos_3660_, v___x_3667_);
lean_dec(v___x_3667_);
v___x_3669_ = lean_unsigned_to_nat(1u);
v___x_3670_ = lean_nat_add(v_pos_3660_, v___x_3669_);
v___x_3671_ = lean_nat_dec_le(v___x_3670_, v___x_3668_);
lean_dec(v___x_3670_);
if (v___x_3671_ == 0)
{
lean_dec(v___x_3668_);
return v_pos_3660_;
}
else
{
lean_dec(v_pos_3660_);
v_pos_3660_ = v___x_3668_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2___boxed(lean_object* v_s_3702_, lean_object* v_pos_3703_){
_start:
{
lean_object* v_res_3704_; 
v_res_3704_ = l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(v_s_3702_, v_pos_3703_);
lean_dec_ref(v_s_3702_);
return v_res_3704_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPrefixOperator___closed__0(void){
_start:
{
uint32_t v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; 
v___x_3705_ = l_Lean_idBeginEscape;
v___x_3706_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_3707_ = lean_string_push(v___x_3706_, v___x_3705_);
return v___x_3707_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPrefixOperator___closed__1(void){
_start:
{
uint32_t v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; 
v___x_3708_ = l_Lean_idEndEscape;
v___x_3709_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_3710_ = lean_string_push(v___x_3709_, v___x_3708_);
return v___x_3710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixOperator(lean_object* v_stx_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_){
_start:
{
lean_object* v___y_3715_; lean_object* v___y_3716_; lean_object* v___y_3717_; uint8_t v___y_3718_; lean_object* v___x_3721_; lean_object* v___x_3722_; uint8_t v___x_3723_; 
v___x_3721_ = l_Lean_Syntax_getNumArgs(v_stx_3711_);
v___x_3722_ = lean_unsigned_to_nat(2u);
v___x_3723_ = lean_nat_dec_eq(v___x_3721_, v___x_3722_);
lean_dec(v___x_3721_);
if (v___x_3723_ == 0)
{
lean_object* v___x_3724_; lean_object* v___x_3725_; 
v___x_3724_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3725_, 0, v___x_3724_);
lean_ctor_set(v___x_3725_, 1, v_a_3713_);
return v___x_3725_;
}
else
{
lean_object* v___x_3726_; lean_object* v___x_3727_; 
v___x_3726_ = lean_unsigned_to_nat(0u);
v___x_3727_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3711_, v___x_3726_, v_a_3713_);
if (lean_obj_tag(v___x_3727_) == 0)
{
lean_object* v_a_3728_; lean_object* v_a_3729_; lean_object* v___x_3730_; lean_object* v___y_3732_; lean_object* v___y_3767_; lean_object* v_startInclusive_3768_; lean_object* v_endExclusive_3769_; uint32_t v___y_3789_; uint32_t v___y_3794_; uint32_t v___y_3800_; lean_object* v___x_3816_; uint8_t v___x_3817_; 
v_a_3728_ = lean_ctor_get(v___x_3727_, 0);
lean_inc(v_a_3728_);
v_a_3729_ = lean_ctor_get(v___x_3727_, 1);
lean_inc(v_a_3729_);
lean_dec_ref_known(v___x_3727_, 2);
v___x_3730_ = l_Lean_Syntax_getAtomVal(v_a_3728_);
v___x_3816_ = lean_string_utf8_byte_size(v___x_3730_);
v___x_3817_ = lean_nat_dec_lt(v___x_3726_, v___x_3816_);
if (v___x_3817_ == 0)
{
lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; 
v___x_3818_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3819_ = lean_string_append(v___x_3818_, v___x_3730_);
v___x_3820_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3821_ = lean_string_append(v___x_3819_, v___x_3820_);
v___x_3822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3822_, 0, v___x_3821_);
v___y_3732_ = v___x_3822_;
goto v___jp_3731_;
}
else
{
uint8_t v_c_3823_; uint8_t v___x_3832_; uint8_t v___x_3833_; 
v_c_3823_ = lean_string_get_byte_fast(v___x_3730_, v___x_3726_);
v___x_3832_ = 97;
v___x_3833_ = lean_uint8_dec_le(v___x_3832_, v_c_3823_);
if (v___x_3833_ == 0)
{
goto v___jp_3827_;
}
else
{
uint8_t v___x_3834_; uint8_t v___x_3835_; 
v___x_3834_ = 122;
v___x_3835_ = lean_uint8_dec_le(v_c_3823_, v___x_3834_);
if (v___x_3835_ == 0)
{
goto v___jp_3827_;
}
else
{
goto v___jp_3812_;
}
}
v___jp_3824_:
{
uint8_t v___x_3825_; uint8_t v___x_3826_; 
v___x_3825_ = 95;
v___x_3826_ = lean_uint8_dec_eq(v_c_3823_, v___x_3825_);
if (v___x_3826_ == 0)
{
goto v___jp_3805_;
}
else
{
goto v___jp_3812_;
}
}
v___jp_3827_:
{
uint8_t v___x_3828_; uint8_t v___x_3829_; 
v___x_3828_ = 65;
v___x_3829_ = lean_uint8_dec_le(v___x_3828_, v_c_3823_);
if (v___x_3829_ == 0)
{
goto v___jp_3824_;
}
else
{
uint8_t v___x_3830_; uint8_t v___x_3831_; 
v___x_3830_ = 90;
v___x_3831_ = lean_uint8_dec_le(v_c_3823_, v___x_3830_);
if (v___x_3831_ == 0)
{
goto v___jp_3824_;
}
else
{
goto v___jp_3812_;
}
}
}
}
v___jp_3731_:
{
lean_object* v___x_3733_; 
v___x_3733_ = l_Lean_Fmt_fmt(v_a_3728_, v_a_3712_, v_a_3729_);
if (lean_obj_tag(v___x_3733_) == 0)
{
lean_object* v_a_3734_; lean_object* v_a_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; 
v_a_3734_ = lean_ctor_get(v___x_3733_, 0);
lean_inc(v_a_3734_);
v_a_3735_ = lean_ctor_get(v___x_3733_, 1);
lean_inc(v_a_3735_);
lean_dec_ref_known(v___x_3733_, 2);
v___x_3736_ = lean_unsigned_to_nat(1u);
v___x_3737_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3711_, v___x_3736_, v_a_3735_);
if (lean_obj_tag(v___x_3737_) == 0)
{
lean_object* v_a_3738_; lean_object* v_a_3739_; lean_object* v___x_3740_; 
v_a_3738_ = lean_ctor_get(v___x_3737_, 0);
lean_inc(v_a_3738_);
v_a_3739_ = lean_ctor_get(v___x_3737_, 1);
lean_inc(v_a_3739_);
lean_dec_ref_known(v___x_3737_, 2);
v___x_3740_ = l_Lean_Fmt_fmt(v_a_3738_, v_a_3712_, v_a_3739_);
if (lean_obj_tag(v___x_3740_) == 0)
{
lean_object* v_a_3741_; lean_object* v_a_3742_; lean_object* v___x_3743_; uint8_t v___x_3744_; 
v_a_3741_ = lean_ctor_get(v___x_3740_, 0);
lean_inc(v_a_3741_);
v_a_3742_ = lean_ctor_get(v___x_3740_, 1);
lean_inc(v_a_3742_);
lean_dec_ref_known(v___x_3740_, 2);
v___x_3743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3743_, 0, v___x_3730_);
v___x_3744_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v___y_3732_, v___x_3743_);
lean_dec_ref_known(v___x_3743_, 1);
lean_dec(v___y_3732_);
if (v___x_3744_ == 0)
{
uint8_t v___x_3745_; 
v___x_3745_ = 1;
v___y_3715_ = v_a_3742_;
v___y_3716_ = v_a_3741_;
v___y_3717_ = v_a_3734_;
v___y_3718_ = v___x_3745_;
goto v___jp_3714_;
}
else
{
uint8_t v___x_3746_; 
v___x_3746_ = 2;
v___y_3715_ = v_a_3742_;
v___y_3716_ = v_a_3741_;
v___y_3717_ = v_a_3734_;
v___y_3718_ = v___x_3746_;
goto v___jp_3714_;
}
}
else
{
lean_dec(v_a_3734_);
lean_dec(v___y_3732_);
lean_dec_ref(v___x_3730_);
return v___x_3740_;
}
}
else
{
lean_object* v_a_3747_; lean_object* v_a_3748_; lean_object* v___x_3750_; uint8_t v_isShared_3751_; uint8_t v_isSharedCheck_3755_; 
lean_dec(v_a_3734_);
lean_dec(v___y_3732_);
lean_dec_ref(v___x_3730_);
v_a_3747_ = lean_ctor_get(v___x_3737_, 0);
v_a_3748_ = lean_ctor_get(v___x_3737_, 1);
v_isSharedCheck_3755_ = !lean_is_exclusive(v___x_3737_);
if (v_isSharedCheck_3755_ == 0)
{
v___x_3750_ = v___x_3737_;
v_isShared_3751_ = v_isSharedCheck_3755_;
goto v_resetjp_3749_;
}
else
{
lean_inc(v_a_3748_);
lean_inc(v_a_3747_);
lean_dec(v___x_3737_);
v___x_3750_ = lean_box(0);
v_isShared_3751_ = v_isSharedCheck_3755_;
goto v_resetjp_3749_;
}
v_resetjp_3749_:
{
lean_object* v___x_3753_; 
if (v_isShared_3751_ == 0)
{
v___x_3753_ = v___x_3750_;
goto v_reusejp_3752_;
}
else
{
lean_object* v_reuseFailAlloc_3754_; 
v_reuseFailAlloc_3754_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3754_, 0, v_a_3747_);
lean_ctor_set(v_reuseFailAlloc_3754_, 1, v_a_3748_);
v___x_3753_ = v_reuseFailAlloc_3754_;
goto v_reusejp_3752_;
}
v_reusejp_3752_:
{
return v___x_3753_;
}
}
}
}
else
{
lean_dec(v___y_3732_);
lean_dec_ref(v___x_3730_);
return v___x_3733_;
}
}
v___jp_3756_:
{
lean_object* v___x_3757_; lean_object* v___x_3758_; uint8_t v___x_3759_; 
v___x_3757_ = lean_string_utf8_byte_size(v___x_3730_);
lean_inc_ref(v___x_3730_);
v___x_3758_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3758_, 0, v___x_3730_);
lean_ctor_set(v___x_3758_, 1, v___x_3726_);
lean_ctor_set(v___x_3758_, 2, v___x_3757_);
v___x_3759_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v___x_3758_);
lean_dec_ref_known(v___x_3758_, 3);
if (v___x_3759_ == 0)
{
lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; 
v___x_3760_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3761_ = lean_string_append(v___x_3760_, v___x_3730_);
v___x_3762_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3763_ = lean_string_append(v___x_3761_, v___x_3762_);
v___x_3764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3764_, 0, v___x_3763_);
v___y_3732_ = v___x_3764_;
goto v___jp_3731_;
}
else
{
lean_object* v___x_3765_; 
v___x_3765_ = lean_box(0);
v___y_3732_ = v___x_3765_;
goto v___jp_3731_;
}
}
v___jp_3766_:
{
lean_object* v___x_3770_; lean_object* v___x_3771_; uint8_t v_decide_3772_; 
v___x_3770_ = l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(v___y_3767_, v___x_3726_);
lean_dec_ref(v___y_3767_);
v___x_3771_ = lean_nat_sub(v_endExclusive_3769_, v_startInclusive_3768_);
lean_dec(v_startInclusive_3768_);
lean_dec(v_endExclusive_3769_);
v_decide_3772_ = lean_nat_dec_eq(v___x_3770_, v___x_3771_);
lean_dec(v___x_3771_);
lean_dec(v___x_3770_);
if (v_decide_3772_ == 0)
{
goto v___jp_3756_;
}
else
{
lean_object* v___x_3773_; 
lean_inc_ref(v___x_3730_);
v___x_3773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3773_, 0, v___x_3730_);
v___y_3732_ = v___x_3773_;
goto v___jp_3731_;
}
}
v___jp_3774_:
{
lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v_startInclusive_3777_; lean_object* v_endExclusive_3778_; 
v___x_3775_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_3776_ = l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(v___x_3775_);
v_startInclusive_3777_ = lean_ctor_get(v___x_3776_, 1);
lean_inc(v_startInclusive_3777_);
v_endExclusive_3778_ = lean_ctor_get(v___x_3776_, 2);
lean_inc(v_endExclusive_3778_);
v___y_3767_ = v___x_3776_;
v_startInclusive_3768_ = v_startInclusive_3777_;
v_endExclusive_3769_ = v_endExclusive_3778_;
goto v___jp_3766_;
}
v___jp_3779_:
{
lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; uint8_t v___x_3784_; 
v___x_3780_ = lean_string_utf8_byte_size(v___x_3730_);
lean_inc_ref(v___x_3730_);
v___x_3781_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3781_, 0, v___x_3730_);
lean_ctor_set(v___x_3781_, 1, v___x_3726_);
lean_ctor_set(v___x_3781_, 2, v___x_3780_);
v___x_3782_ = lean_unsigned_to_nat(1u);
v___x_3783_ = l_Substring_Raw_nextn(v___x_3781_, v___x_3782_, v___x_3726_);
lean_dec_ref_known(v___x_3781_, 3);
v___x_3784_ = lean_string_is_valid_pos(v___x_3730_, v___x_3783_);
if (v___x_3784_ == 0)
{
lean_dec(v___x_3783_);
goto v___jp_3774_;
}
else
{
uint8_t v___x_3785_; 
v___x_3785_ = lean_string_is_valid_pos(v___x_3730_, v___x_3780_);
if (v___x_3785_ == 0)
{
lean_dec(v___x_3783_);
goto v___jp_3774_;
}
else
{
uint8_t v___x_3786_; 
v___x_3786_ = lean_nat_dec_le(v___x_3783_, v___x_3780_);
if (v___x_3786_ == 0)
{
lean_dec(v___x_3783_);
goto v___jp_3774_;
}
else
{
lean_object* v___x_3787_; 
lean_inc(v___x_3783_);
lean_inc_ref(v___x_3730_);
v___x_3787_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3787_, 0, v___x_3730_);
lean_ctor_set(v___x_3787_, 1, v___x_3783_);
lean_ctor_set(v___x_3787_, 2, v___x_3780_);
v___y_3767_ = v___x_3787_;
v_startInclusive_3768_ = v___x_3783_;
v_endExclusive_3769_ = v___x_3780_;
goto v___jp_3766_;
}
}
}
}
v___jp_3788_:
{
uint32_t v___x_3790_; uint8_t v___x_3791_; 
v___x_3790_ = 95;
v___x_3791_ = lean_uint32_dec_eq(v___y_3789_, v___x_3790_);
if (v___x_3791_ == 0)
{
uint8_t v___x_3792_; 
v___x_3792_ = l_Lean_isLetterLike(v___y_3789_);
if (v___x_3792_ == 0)
{
goto v___jp_3756_;
}
else
{
goto v___jp_3779_;
}
}
else
{
goto v___jp_3779_;
}
}
v___jp_3793_:
{
uint32_t v___x_3795_; uint8_t v___x_3796_; 
v___x_3795_ = 97;
v___x_3796_ = lean_uint32_dec_le(v___x_3795_, v___y_3794_);
if (v___x_3796_ == 0)
{
v___y_3789_ = v___y_3794_;
goto v___jp_3788_;
}
else
{
uint32_t v___x_3797_; uint8_t v___x_3798_; 
v___x_3797_ = 122;
v___x_3798_ = lean_uint32_dec_le(v___y_3794_, v___x_3797_);
if (v___x_3798_ == 0)
{
v___y_3789_ = v___y_3794_;
goto v___jp_3788_;
}
else
{
goto v___jp_3779_;
}
}
}
v___jp_3799_:
{
uint32_t v___x_3801_; uint8_t v___x_3802_; 
v___x_3801_ = 65;
v___x_3802_ = lean_uint32_dec_le(v___x_3801_, v___y_3800_);
if (v___x_3802_ == 0)
{
v___y_3794_ = v___y_3800_;
goto v___jp_3793_;
}
else
{
uint32_t v___x_3803_; uint8_t v___x_3804_; 
v___x_3803_ = 90;
v___x_3804_ = lean_uint32_dec_le(v___y_3800_, v___x_3803_);
if (v___x_3804_ == 0)
{
v___y_3794_ = v___y_3800_;
goto v___jp_3793_;
}
else
{
goto v___jp_3779_;
}
}
}
v___jp_3805_:
{
lean_object* v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; 
v___x_3806_ = lean_string_utf8_byte_size(v___x_3730_);
lean_inc_ref(v___x_3730_);
v___x_3807_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3807_, 0, v___x_3730_);
lean_ctor_set(v___x_3807_, 1, v___x_3726_);
lean_ctor_set(v___x_3807_, 2, v___x_3806_);
v___x_3808_ = l_String_Slice_Pos_get_x3f(v___x_3807_, v___x_3726_);
lean_dec_ref_known(v___x_3807_, 3);
if (lean_obj_tag(v___x_3808_) == 0)
{
uint32_t v___x_3809_; 
v___x_3809_ = 65;
v___y_3800_ = v___x_3809_;
goto v___jp_3799_;
}
else
{
lean_object* v_val_3810_; uint32_t v___x_3811_; 
v_val_3810_ = lean_ctor_get(v___x_3808_, 0);
lean_inc(v_val_3810_);
lean_dec_ref_known(v___x_3808_, 1);
v___x_3811_ = lean_unbox_uint32(v_val_3810_);
lean_dec(v_val_3810_);
v___y_3800_ = v___x_3811_;
goto v___jp_3799_;
}
}
v___jp_3812_:
{
lean_object* v___x_3813_; uint8_t v___x_3814_; 
v___x_3813_ = lean_unsigned_to_nat(1u);
v___x_3814_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v___x_3730_, v___x_3813_);
if (v___x_3814_ == 0)
{
goto v___jp_3805_;
}
else
{
lean_object* v___x_3815_; 
lean_inc_ref(v___x_3730_);
v___x_3815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3815_, 0, v___x_3730_);
v___y_3732_ = v___x_3815_;
goto v___jp_3731_;
}
}
}
else
{
lean_object* v_a_3836_; lean_object* v_a_3837_; lean_object* v___x_3839_; uint8_t v_isShared_3840_; uint8_t v_isSharedCheck_3844_; 
v_a_3836_ = lean_ctor_get(v___x_3727_, 0);
v_a_3837_ = lean_ctor_get(v___x_3727_, 1);
v_isSharedCheck_3844_ = !lean_is_exclusive(v___x_3727_);
if (v_isSharedCheck_3844_ == 0)
{
v___x_3839_ = v___x_3727_;
v_isShared_3840_ = v_isSharedCheck_3844_;
goto v_resetjp_3838_;
}
else
{
lean_inc(v_a_3837_);
lean_inc(v_a_3836_);
lean_dec(v___x_3727_);
v___x_3839_ = lean_box(0);
v_isShared_3840_ = v_isSharedCheck_3844_;
goto v_resetjp_3838_;
}
v_resetjp_3838_:
{
lean_object* v___x_3842_; 
if (v_isShared_3840_ == 0)
{
v___x_3842_ = v___x_3839_;
goto v_reusejp_3841_;
}
else
{
lean_object* v_reuseFailAlloc_3843_; 
v_reuseFailAlloc_3843_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3843_, 0, v_a_3836_);
lean_ctor_set(v_reuseFailAlloc_3843_, 1, v_a_3837_);
v___x_3842_ = v_reuseFailAlloc_3843_;
goto v_reusejp_3841_;
}
v_reusejp_3841_:
{
return v___x_3842_;
}
}
}
}
v___jp_3714_:
{
lean_object* v___x_3719_; lean_object* v___x_3720_; 
v___x_3719_ = l_Lean_Fmt_Layouts_prefixOperator(v___y_3717_, v___y_3716_, v___y_3718_);
v___x_3720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3720_, 0, v___x_3719_);
lean_ctor_set(v___x_3720_, 1, v___y_3715_);
return v___x_3720_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixOperator___boxed(lean_object* v_stx_3845_, lean_object* v_a_3846_, lean_object* v_a_3847_){
_start:
{
lean_object* v_res_3848_; 
v_res_3848_ = l_Lean_Fmt_fmtPrefixOperator(v_stx_3845_, v_a_3846_, v_a_3847_);
lean_dec_ref(v_a_3846_);
lean_dec(v_stx_3845_);
return v_res_3848_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1(lean_object* v_s_3849_, lean_object* v_inst_3850_, lean_object* v_R_3851_, lean_object* v_a_3852_, uint8_t v_b_3853_, lean_object* v_c_3854_){
_start:
{
uint8_t v___x_3855_; 
v___x_3855_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3849_, v_a_3852_, v_b_3853_);
return v___x_3855_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___boxed(lean_object* v_s_3856_, lean_object* v_inst_3857_, lean_object* v_R_3858_, lean_object* v_a_3859_, lean_object* v_b_3860_, lean_object* v_c_3861_){
_start:
{
uint8_t v_b_boxed_3862_; uint8_t v_res_3863_; lean_object* v_r_3864_; 
v_b_boxed_3862_ = lean_unbox(v_b_3860_);
v_res_3863_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1(v_s_3856_, v_inst_3857_, v_R_3858_, v_a_3859_, v_b_boxed_3862_, v_c_3861_);
lean_dec_ref(v_s_3856_);
v_r_3864_ = lean_box(v_res_3863_);
return v_r_3864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixOperator(lean_object* v_stx_3865_, lean_object* v_a_3866_, lean_object* v_a_3867_){
_start:
{
lean_object* v___x_3868_; lean_object* v___x_3869_; uint8_t v___x_3870_; 
v___x_3868_ = l_Lean_Syntax_getNumArgs(v_stx_3865_);
v___x_3869_ = lean_unsigned_to_nat(2u);
v___x_3870_ = lean_nat_dec_eq(v___x_3868_, v___x_3869_);
lean_dec(v___x_3868_);
if (v___x_3870_ == 0)
{
lean_object* v___x_3871_; lean_object* v___x_3872_; 
v___x_3871_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3872_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3872_, 0, v___x_3871_);
lean_ctor_set(v___x_3872_, 1, v_a_3867_);
return v___x_3872_;
}
else
{
lean_object* v___x_3873_; lean_object* v___x_3874_; 
v___x_3873_ = lean_unsigned_to_nat(0u);
v___x_3874_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3865_, v___x_3873_, v_a_3867_);
if (lean_obj_tag(v___x_3874_) == 0)
{
lean_object* v_a_3875_; lean_object* v_a_3876_; lean_object* v___x_3877_; 
v_a_3875_ = lean_ctor_get(v___x_3874_, 0);
lean_inc(v_a_3875_);
v_a_3876_ = lean_ctor_get(v___x_3874_, 1);
lean_inc(v_a_3876_);
lean_dec_ref_known(v___x_3874_, 2);
v___x_3877_ = l_Lean_Fmt_fmt(v_a_3875_, v_a_3866_, v_a_3876_);
if (lean_obj_tag(v___x_3877_) == 0)
{
lean_object* v_a_3878_; lean_object* v_a_3879_; lean_object* v___x_3881_; uint8_t v_isShared_3882_; uint8_t v_isSharedCheck_3992_; 
v_a_3878_ = lean_ctor_get(v___x_3877_, 0);
v_a_3879_ = lean_ctor_get(v___x_3877_, 1);
v_isSharedCheck_3992_ = !lean_is_exclusive(v___x_3877_);
if (v_isSharedCheck_3992_ == 0)
{
v___x_3881_ = v___x_3877_;
v_isShared_3882_ = v_isSharedCheck_3992_;
goto v_resetjp_3880_;
}
else
{
lean_inc(v_a_3879_);
lean_inc(v_a_3878_);
lean_dec(v___x_3877_);
v___x_3881_ = lean_box(0);
v_isShared_3882_ = v_isSharedCheck_3992_;
goto v_resetjp_3880_;
}
v_resetjp_3880_:
{
lean_object* v___y_3884_; lean_object* v___y_3885_; uint8_t v___y_3886_; lean_object* v___x_3891_; lean_object* v___x_3892_; 
v___x_3891_ = lean_unsigned_to_nat(1u);
v___x_3892_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3865_, v___x_3891_, v_a_3879_);
if (lean_obj_tag(v___x_3892_) == 0)
{
lean_object* v_a_3893_; lean_object* v_a_3894_; lean_object* v___x_3895_; lean_object* v___y_3897_; lean_object* v___y_3916_; lean_object* v_startInclusive_3917_; lean_object* v_endExclusive_3918_; uint32_t v___y_3937_; uint32_t v___y_3942_; uint32_t v___y_3948_; lean_object* v___x_3963_; uint8_t v___x_3964_; 
v_a_3893_ = lean_ctor_get(v___x_3892_, 0);
lean_inc(v_a_3893_);
v_a_3894_ = lean_ctor_get(v___x_3892_, 1);
lean_inc(v_a_3894_);
lean_dec_ref_known(v___x_3892_, 2);
v___x_3895_ = l_Lean_Syntax_getAtomVal(v_a_3893_);
v___x_3963_ = lean_string_utf8_byte_size(v___x_3895_);
v___x_3964_ = lean_nat_dec_lt(v___x_3873_, v___x_3963_);
if (v___x_3964_ == 0)
{
lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; 
v___x_3965_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3966_ = lean_string_append(v___x_3965_, v___x_3895_);
v___x_3967_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3968_ = lean_string_append(v___x_3966_, v___x_3967_);
v___x_3969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3969_, 0, v___x_3968_);
v___y_3897_ = v___x_3969_;
goto v___jp_3896_;
}
else
{
uint8_t v_c_3970_; uint8_t v___x_3979_; uint8_t v___x_3980_; 
v_c_3970_ = lean_string_get_byte_fast(v___x_3895_, v___x_3873_);
v___x_3979_ = 97;
v___x_3980_ = lean_uint8_dec_le(v___x_3979_, v_c_3970_);
if (v___x_3980_ == 0)
{
goto v___jp_3974_;
}
else
{
uint8_t v___x_3981_; uint8_t v___x_3982_; 
v___x_3981_ = 122;
v___x_3982_ = lean_uint8_dec_le(v_c_3970_, v___x_3981_);
if (v___x_3982_ == 0)
{
goto v___jp_3974_;
}
else
{
goto v___jp_3960_;
}
}
v___jp_3971_:
{
uint8_t v___x_3972_; uint8_t v___x_3973_; 
v___x_3972_ = 95;
v___x_3973_ = lean_uint8_dec_eq(v_c_3970_, v___x_3972_);
if (v___x_3973_ == 0)
{
goto v___jp_3953_;
}
else
{
goto v___jp_3960_;
}
}
v___jp_3974_:
{
uint8_t v___x_3975_; uint8_t v___x_3976_; 
v___x_3975_ = 65;
v___x_3976_ = lean_uint8_dec_le(v___x_3975_, v_c_3970_);
if (v___x_3976_ == 0)
{
goto v___jp_3971_;
}
else
{
uint8_t v___x_3977_; uint8_t v___x_3978_; 
v___x_3977_ = 90;
v___x_3978_ = lean_uint8_dec_le(v_c_3970_, v___x_3977_);
if (v___x_3978_ == 0)
{
goto v___jp_3971_;
}
else
{
goto v___jp_3960_;
}
}
}
}
v___jp_3896_:
{
lean_object* v___x_3898_; 
v___x_3898_ = l_Lean_Fmt_fmt(v_a_3893_, v_a_3866_, v_a_3894_);
if (lean_obj_tag(v___x_3898_) == 0)
{
lean_object* v_a_3899_; lean_object* v_a_3900_; lean_object* v___x_3901_; uint8_t v___x_3902_; 
v_a_3899_ = lean_ctor_get(v___x_3898_, 0);
lean_inc(v_a_3899_);
v_a_3900_ = lean_ctor_get(v___x_3898_, 1);
lean_inc(v_a_3900_);
lean_dec_ref_known(v___x_3898_, 2);
v___x_3901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3901_, 0, v___x_3895_);
v___x_3902_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v___y_3897_, v___x_3901_);
lean_dec_ref_known(v___x_3901_, 1);
lean_dec(v___y_3897_);
if (v___x_3902_ == 0)
{
uint8_t v___x_3903_; 
v___x_3903_ = 0;
v___y_3884_ = v_a_3900_;
v___y_3885_ = v_a_3899_;
v___y_3886_ = v___x_3903_;
goto v___jp_3883_;
}
else
{
uint8_t v___x_3904_; 
v___x_3904_ = 1;
v___y_3884_ = v_a_3900_;
v___y_3885_ = v_a_3899_;
v___y_3886_ = v___x_3904_;
goto v___jp_3883_;
}
}
else
{
lean_dec(v___y_3897_);
lean_dec_ref(v___x_3895_);
lean_del_object(v___x_3881_);
lean_dec(v_a_3878_);
return v___x_3898_;
}
}
v___jp_3905_:
{
lean_object* v___x_3906_; lean_object* v___x_3907_; uint8_t v___x_3908_; 
v___x_3906_ = lean_string_utf8_byte_size(v___x_3895_);
lean_inc_ref(v___x_3895_);
v___x_3907_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3907_, 0, v___x_3895_);
lean_ctor_set(v___x_3907_, 1, v___x_3873_);
lean_ctor_set(v___x_3907_, 2, v___x_3906_);
v___x_3908_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v___x_3907_);
lean_dec_ref_known(v___x_3907_, 3);
if (v___x_3908_ == 0)
{
lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___x_3913_; 
v___x_3909_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3910_ = lean_string_append(v___x_3909_, v___x_3895_);
v___x_3911_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3912_ = lean_string_append(v___x_3910_, v___x_3911_);
v___x_3913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3913_, 0, v___x_3912_);
v___y_3897_ = v___x_3913_;
goto v___jp_3896_;
}
else
{
lean_object* v___x_3914_; 
v___x_3914_ = lean_box(0);
v___y_3897_ = v___x_3914_;
goto v___jp_3896_;
}
}
v___jp_3915_:
{
lean_object* v___x_3919_; lean_object* v___x_3920_; uint8_t v_decide_3921_; 
v___x_3919_ = l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(v___y_3916_, v___x_3873_);
lean_dec_ref(v___y_3916_);
v___x_3920_ = lean_nat_sub(v_endExclusive_3918_, v_startInclusive_3917_);
lean_dec(v_startInclusive_3917_);
lean_dec(v_endExclusive_3918_);
v_decide_3921_ = lean_nat_dec_eq(v___x_3919_, v___x_3920_);
lean_dec(v___x_3920_);
lean_dec(v___x_3919_);
if (v_decide_3921_ == 0)
{
goto v___jp_3905_;
}
else
{
lean_object* v___x_3922_; 
lean_inc_ref(v___x_3895_);
v___x_3922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3922_, 0, v___x_3895_);
v___y_3897_ = v___x_3922_;
goto v___jp_3896_;
}
}
v___jp_3923_:
{
lean_object* v___x_3924_; lean_object* v___x_3925_; lean_object* v_startInclusive_3926_; lean_object* v_endExclusive_3927_; 
v___x_3924_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_3925_ = l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(v___x_3924_);
v_startInclusive_3926_ = lean_ctor_get(v___x_3925_, 1);
lean_inc(v_startInclusive_3926_);
v_endExclusive_3927_ = lean_ctor_get(v___x_3925_, 2);
lean_inc(v_endExclusive_3927_);
v___y_3916_ = v___x_3925_;
v_startInclusive_3917_ = v_startInclusive_3926_;
v_endExclusive_3918_ = v_endExclusive_3927_;
goto v___jp_3915_;
}
v___jp_3928_:
{
lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; uint8_t v___x_3932_; 
v___x_3929_ = lean_string_utf8_byte_size(v___x_3895_);
lean_inc_ref(v___x_3895_);
v___x_3930_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3930_, 0, v___x_3895_);
lean_ctor_set(v___x_3930_, 1, v___x_3873_);
lean_ctor_set(v___x_3930_, 2, v___x_3929_);
v___x_3931_ = l_Substring_Raw_nextn(v___x_3930_, v___x_3891_, v___x_3873_);
lean_dec_ref_known(v___x_3930_, 3);
v___x_3932_ = lean_string_is_valid_pos(v___x_3895_, v___x_3931_);
if (v___x_3932_ == 0)
{
lean_dec(v___x_3931_);
goto v___jp_3923_;
}
else
{
uint8_t v___x_3933_; 
v___x_3933_ = lean_string_is_valid_pos(v___x_3895_, v___x_3929_);
if (v___x_3933_ == 0)
{
lean_dec(v___x_3931_);
goto v___jp_3923_;
}
else
{
uint8_t v___x_3934_; 
v___x_3934_ = lean_nat_dec_le(v___x_3931_, v___x_3929_);
if (v___x_3934_ == 0)
{
lean_dec(v___x_3931_);
goto v___jp_3923_;
}
else
{
lean_object* v___x_3935_; 
lean_inc(v___x_3931_);
lean_inc_ref(v___x_3895_);
v___x_3935_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3935_, 0, v___x_3895_);
lean_ctor_set(v___x_3935_, 1, v___x_3931_);
lean_ctor_set(v___x_3935_, 2, v___x_3929_);
v___y_3916_ = v___x_3935_;
v_startInclusive_3917_ = v___x_3931_;
v_endExclusive_3918_ = v___x_3929_;
goto v___jp_3915_;
}
}
}
}
v___jp_3936_:
{
uint32_t v___x_3938_; uint8_t v___x_3939_; 
v___x_3938_ = 95;
v___x_3939_ = lean_uint32_dec_eq(v___y_3937_, v___x_3938_);
if (v___x_3939_ == 0)
{
uint8_t v___x_3940_; 
v___x_3940_ = l_Lean_isLetterLike(v___y_3937_);
if (v___x_3940_ == 0)
{
goto v___jp_3905_;
}
else
{
goto v___jp_3928_;
}
}
else
{
goto v___jp_3928_;
}
}
v___jp_3941_:
{
uint32_t v___x_3943_; uint8_t v___x_3944_; 
v___x_3943_ = 97;
v___x_3944_ = lean_uint32_dec_le(v___x_3943_, v___y_3942_);
if (v___x_3944_ == 0)
{
v___y_3937_ = v___y_3942_;
goto v___jp_3936_;
}
else
{
uint32_t v___x_3945_; uint8_t v___x_3946_; 
v___x_3945_ = 122;
v___x_3946_ = lean_uint32_dec_le(v___y_3942_, v___x_3945_);
if (v___x_3946_ == 0)
{
v___y_3937_ = v___y_3942_;
goto v___jp_3936_;
}
else
{
goto v___jp_3928_;
}
}
}
v___jp_3947_:
{
uint32_t v___x_3949_; uint8_t v___x_3950_; 
v___x_3949_ = 65;
v___x_3950_ = lean_uint32_dec_le(v___x_3949_, v___y_3948_);
if (v___x_3950_ == 0)
{
v___y_3942_ = v___y_3948_;
goto v___jp_3941_;
}
else
{
uint32_t v___x_3951_; uint8_t v___x_3952_; 
v___x_3951_ = 90;
v___x_3952_ = lean_uint32_dec_le(v___y_3948_, v___x_3951_);
if (v___x_3952_ == 0)
{
v___y_3942_ = v___y_3948_;
goto v___jp_3941_;
}
else
{
goto v___jp_3928_;
}
}
}
v___jp_3953_:
{
lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; 
v___x_3954_ = lean_string_utf8_byte_size(v___x_3895_);
lean_inc_ref(v___x_3895_);
v___x_3955_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3955_, 0, v___x_3895_);
lean_ctor_set(v___x_3955_, 1, v___x_3873_);
lean_ctor_set(v___x_3955_, 2, v___x_3954_);
v___x_3956_ = l_String_Slice_Pos_get_x3f(v___x_3955_, v___x_3873_);
lean_dec_ref_known(v___x_3955_, 3);
if (lean_obj_tag(v___x_3956_) == 0)
{
uint32_t v___x_3957_; 
v___x_3957_ = 65;
v___y_3948_ = v___x_3957_;
goto v___jp_3947_;
}
else
{
lean_object* v_val_3958_; uint32_t v___x_3959_; 
v_val_3958_ = lean_ctor_get(v___x_3956_, 0);
lean_inc(v_val_3958_);
lean_dec_ref_known(v___x_3956_, 1);
v___x_3959_ = lean_unbox_uint32(v_val_3958_);
lean_dec(v_val_3958_);
v___y_3948_ = v___x_3959_;
goto v___jp_3947_;
}
}
v___jp_3960_:
{
uint8_t v___x_3961_; 
v___x_3961_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v___x_3895_, v___x_3891_);
if (v___x_3961_ == 0)
{
goto v___jp_3953_;
}
else
{
lean_object* v___x_3962_; 
lean_inc_ref(v___x_3895_);
v___x_3962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3962_, 0, v___x_3895_);
v___y_3897_ = v___x_3962_;
goto v___jp_3896_;
}
}
}
else
{
lean_object* v_a_3983_; lean_object* v_a_3984_; lean_object* v___x_3986_; uint8_t v_isShared_3987_; uint8_t v_isSharedCheck_3991_; 
lean_del_object(v___x_3881_);
lean_dec(v_a_3878_);
v_a_3983_ = lean_ctor_get(v___x_3892_, 0);
v_a_3984_ = lean_ctor_get(v___x_3892_, 1);
v_isSharedCheck_3991_ = !lean_is_exclusive(v___x_3892_);
if (v_isSharedCheck_3991_ == 0)
{
v___x_3986_ = v___x_3892_;
v_isShared_3987_ = v_isSharedCheck_3991_;
goto v_resetjp_3985_;
}
else
{
lean_inc(v_a_3984_);
lean_inc(v_a_3983_);
lean_dec(v___x_3892_);
v___x_3986_ = lean_box(0);
v_isShared_3987_ = v_isSharedCheck_3991_;
goto v_resetjp_3985_;
}
v_resetjp_3985_:
{
lean_object* v___x_3989_; 
if (v_isShared_3987_ == 0)
{
v___x_3989_ = v___x_3986_;
goto v_reusejp_3988_;
}
else
{
lean_object* v_reuseFailAlloc_3990_; 
v_reuseFailAlloc_3990_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3990_, 0, v_a_3983_);
lean_ctor_set(v_reuseFailAlloc_3990_, 1, v_a_3984_);
v___x_3989_ = v_reuseFailAlloc_3990_;
goto v_reusejp_3988_;
}
v_reusejp_3988_:
{
return v___x_3989_;
}
}
}
v___jp_3883_:
{
lean_object* v___x_3887_; lean_object* v___x_3889_; 
v___x_3887_ = l_Lean_Fmt_Layouts_postfixOperator(v_a_3878_, v___y_3885_, v___y_3886_);
if (v_isShared_3882_ == 0)
{
lean_ctor_set(v___x_3881_, 1, v___y_3884_);
lean_ctor_set(v___x_3881_, 0, v___x_3887_);
v___x_3889_ = v___x_3881_;
goto v_reusejp_3888_;
}
else
{
lean_object* v_reuseFailAlloc_3890_; 
v_reuseFailAlloc_3890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3890_, 0, v___x_3887_);
lean_ctor_set(v_reuseFailAlloc_3890_, 1, v___y_3884_);
v___x_3889_ = v_reuseFailAlloc_3890_;
goto v_reusejp_3888_;
}
v_reusejp_3888_:
{
return v___x_3889_;
}
}
}
}
else
{
return v___x_3877_;
}
}
else
{
lean_object* v_a_3993_; lean_object* v_a_3994_; lean_object* v___x_3996_; uint8_t v_isShared_3997_; uint8_t v_isSharedCheck_4001_; 
v_a_3993_ = lean_ctor_get(v___x_3874_, 0);
v_a_3994_ = lean_ctor_get(v___x_3874_, 1);
v_isSharedCheck_4001_ = !lean_is_exclusive(v___x_3874_);
if (v_isSharedCheck_4001_ == 0)
{
v___x_3996_ = v___x_3874_;
v_isShared_3997_ = v_isSharedCheck_4001_;
goto v_resetjp_3995_;
}
else
{
lean_inc(v_a_3994_);
lean_inc(v_a_3993_);
lean_dec(v___x_3874_);
v___x_3996_ = lean_box(0);
v_isShared_3997_ = v_isSharedCheck_4001_;
goto v_resetjp_3995_;
}
v_resetjp_3995_:
{
lean_object* v___x_3999_; 
if (v_isShared_3997_ == 0)
{
v___x_3999_ = v___x_3996_;
goto v_reusejp_3998_;
}
else
{
lean_object* v_reuseFailAlloc_4000_; 
v_reuseFailAlloc_4000_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4000_, 0, v_a_3993_);
lean_ctor_set(v_reuseFailAlloc_4000_, 1, v_a_3994_);
v___x_3999_ = v_reuseFailAlloc_4000_;
goto v_reusejp_3998_;
}
v_reusejp_3998_:
{
return v___x_3999_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixOperator___boxed(lean_object* v_stx_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_){
_start:
{
lean_object* v_res_4005_; 
v_res_4005_ = l_Lean_Fmt_fmtPostfixOperator(v_stx_4002_, v_a_4003_, v_a_4004_);
lean_dec_ref(v_a_4003_);
lean_dec(v_stx_4002_);
return v_res_4005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(size_t v_sz_4006_, size_t v_i_4007_, lean_object* v_bs_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_){
_start:
{
uint8_t v___x_4011_; 
v___x_4011_ = lean_usize_dec_lt(v_i_4007_, v_sz_4006_);
if (v___x_4011_ == 0)
{
lean_object* v___x_4012_; 
v___x_4012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4012_, 0, v_bs_4008_);
lean_ctor_set(v___x_4012_, 1, v___y_4010_);
return v___x_4012_;
}
else
{
lean_object* v_v_4013_; lean_object* v_elseTk_4014_; lean_object* v_ifTk_4015_; lean_object* v_cond_4016_; lean_object* v_thenTk_4017_; lean_object* v_body_4018_; lean_object* v___x_4020_; uint8_t v_isShared_4021_; uint8_t v_isSharedCheck_4079_; 
v_v_4013_ = lean_array_uget(v_bs_4008_, v_i_4007_);
v_elseTk_4014_ = lean_ctor_get(v_v_4013_, 0);
v_ifTk_4015_ = lean_ctor_get(v_v_4013_, 1);
v_cond_4016_ = lean_ctor_get(v_v_4013_, 2);
v_thenTk_4017_ = lean_ctor_get(v_v_4013_, 3);
v_body_4018_ = lean_ctor_get(v_v_4013_, 4);
v_isSharedCheck_4079_ = !lean_is_exclusive(v_v_4013_);
if (v_isSharedCheck_4079_ == 0)
{
v___x_4020_ = v_v_4013_;
v_isShared_4021_ = v_isSharedCheck_4079_;
goto v_resetjp_4019_;
}
else
{
lean_inc(v_body_4018_);
lean_inc(v_thenTk_4017_);
lean_inc(v_cond_4016_);
lean_inc(v_ifTk_4015_);
lean_inc(v_elseTk_4014_);
lean_dec(v_v_4013_);
v___x_4020_ = lean_box(0);
v_isShared_4021_ = v_isSharedCheck_4079_;
goto v_resetjp_4019_;
}
v_resetjp_4019_:
{
lean_object* v___x_4022_; 
v___x_4022_ = l_Lean_Fmt_fmt(v_elseTk_4014_, v___y_4009_, v___y_4010_);
if (lean_obj_tag(v___x_4022_) == 0)
{
lean_object* v_a_4023_; lean_object* v_a_4024_; lean_object* v___x_4025_; 
v_a_4023_ = lean_ctor_get(v___x_4022_, 0);
lean_inc(v_a_4023_);
v_a_4024_ = lean_ctor_get(v___x_4022_, 1);
lean_inc(v_a_4024_);
lean_dec_ref_known(v___x_4022_, 2);
v___x_4025_ = l_Lean_Fmt_fmt(v_ifTk_4015_, v___y_4009_, v_a_4024_);
if (lean_obj_tag(v___x_4025_) == 0)
{
lean_object* v_a_4026_; lean_object* v_a_4027_; lean_object* v___x_4028_; 
v_a_4026_ = lean_ctor_get(v___x_4025_, 0);
lean_inc(v_a_4026_);
v_a_4027_ = lean_ctor_get(v___x_4025_, 1);
lean_inc(v_a_4027_);
lean_dec_ref_known(v___x_4025_, 2);
v___x_4028_ = l_Lean_Fmt_fmt(v_thenTk_4017_, v___y_4009_, v_a_4027_);
if (lean_obj_tag(v___x_4028_) == 0)
{
lean_object* v_a_4029_; lean_object* v_a_4030_; lean_object* v___x_4031_; 
v_a_4029_ = lean_ctor_get(v___x_4028_, 0);
lean_inc(v_a_4029_);
v_a_4030_ = lean_ctor_get(v___x_4028_, 1);
lean_inc(v_a_4030_);
lean_dec_ref_known(v___x_4028_, 2);
v___x_4031_ = l_Lean_Fmt_fmt(v_body_4018_, v___y_4009_, v_a_4030_);
if (lean_obj_tag(v___x_4031_) == 0)
{
lean_object* v_a_4032_; lean_object* v_a_4033_; lean_object* v___x_4034_; lean_object* v_bs_x27_4035_; lean_object* v___x_4037_; 
v_a_4032_ = lean_ctor_get(v___x_4031_, 0);
lean_inc(v_a_4032_);
v_a_4033_ = lean_ctor_get(v___x_4031_, 1);
lean_inc(v_a_4033_);
lean_dec_ref_known(v___x_4031_, 2);
v___x_4034_ = lean_unsigned_to_nat(0u);
v_bs_x27_4035_ = lean_array_uset(v_bs_4008_, v_i_4007_, v___x_4034_);
if (v_isShared_4021_ == 0)
{
lean_ctor_set(v___x_4020_, 4, v_a_4032_);
lean_ctor_set(v___x_4020_, 3, v_a_4029_);
lean_ctor_set(v___x_4020_, 1, v_a_4026_);
lean_ctor_set(v___x_4020_, 0, v_a_4023_);
v___x_4037_ = v___x_4020_;
goto v_reusejp_4036_;
}
else
{
lean_object* v_reuseFailAlloc_4042_; 
v_reuseFailAlloc_4042_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4042_, 0, v_a_4023_);
lean_ctor_set(v_reuseFailAlloc_4042_, 1, v_a_4026_);
lean_ctor_set(v_reuseFailAlloc_4042_, 2, v_cond_4016_);
lean_ctor_set(v_reuseFailAlloc_4042_, 3, v_a_4029_);
lean_ctor_set(v_reuseFailAlloc_4042_, 4, v_a_4032_);
v___x_4037_ = v_reuseFailAlloc_4042_;
goto v_reusejp_4036_;
}
v_reusejp_4036_:
{
size_t v___x_4038_; size_t v___x_4039_; lean_object* v___x_4040_; 
v___x_4038_ = ((size_t)1ULL);
v___x_4039_ = lean_usize_add(v_i_4007_, v___x_4038_);
v___x_4040_ = lean_array_uset(v_bs_x27_4035_, v_i_4007_, v___x_4037_);
v_i_4007_ = v___x_4039_;
v_bs_4008_ = v___x_4040_;
v___y_4010_ = v_a_4033_;
goto _start;
}
}
else
{
lean_object* v_a_4043_; lean_object* v_a_4044_; lean_object* v___x_4046_; uint8_t v_isShared_4047_; uint8_t v_isSharedCheck_4051_; 
lean_dec(v_a_4029_);
lean_dec(v_a_4026_);
lean_dec(v_a_4023_);
lean_del_object(v___x_4020_);
lean_dec_ref(v_cond_4016_);
lean_dec_ref(v_bs_4008_);
v_a_4043_ = lean_ctor_get(v___x_4031_, 0);
v_a_4044_ = lean_ctor_get(v___x_4031_, 1);
v_isSharedCheck_4051_ = !lean_is_exclusive(v___x_4031_);
if (v_isSharedCheck_4051_ == 0)
{
v___x_4046_ = v___x_4031_;
v_isShared_4047_ = v_isSharedCheck_4051_;
goto v_resetjp_4045_;
}
else
{
lean_inc(v_a_4044_);
lean_inc(v_a_4043_);
lean_dec(v___x_4031_);
v___x_4046_ = lean_box(0);
v_isShared_4047_ = v_isSharedCheck_4051_;
goto v_resetjp_4045_;
}
v_resetjp_4045_:
{
lean_object* v___x_4049_; 
if (v_isShared_4047_ == 0)
{
v___x_4049_ = v___x_4046_;
goto v_reusejp_4048_;
}
else
{
lean_object* v_reuseFailAlloc_4050_; 
v_reuseFailAlloc_4050_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4050_, 0, v_a_4043_);
lean_ctor_set(v_reuseFailAlloc_4050_, 1, v_a_4044_);
v___x_4049_ = v_reuseFailAlloc_4050_;
goto v_reusejp_4048_;
}
v_reusejp_4048_:
{
return v___x_4049_;
}
}
}
}
else
{
lean_object* v_a_4052_; lean_object* v_a_4053_; lean_object* v___x_4055_; uint8_t v_isShared_4056_; uint8_t v_isSharedCheck_4060_; 
lean_dec(v_a_4026_);
lean_dec(v_a_4023_);
lean_del_object(v___x_4020_);
lean_dec(v_body_4018_);
lean_dec_ref(v_cond_4016_);
lean_dec_ref(v_bs_4008_);
v_a_4052_ = lean_ctor_get(v___x_4028_, 0);
v_a_4053_ = lean_ctor_get(v___x_4028_, 1);
v_isSharedCheck_4060_ = !lean_is_exclusive(v___x_4028_);
if (v_isSharedCheck_4060_ == 0)
{
v___x_4055_ = v___x_4028_;
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
else
{
lean_inc(v_a_4053_);
lean_inc(v_a_4052_);
lean_dec(v___x_4028_);
v___x_4055_ = lean_box(0);
v_isShared_4056_ = v_isSharedCheck_4060_;
goto v_resetjp_4054_;
}
v_resetjp_4054_:
{
lean_object* v___x_4058_; 
if (v_isShared_4056_ == 0)
{
v___x_4058_ = v___x_4055_;
goto v_reusejp_4057_;
}
else
{
lean_object* v_reuseFailAlloc_4059_; 
v_reuseFailAlloc_4059_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4059_, 0, v_a_4052_);
lean_ctor_set(v_reuseFailAlloc_4059_, 1, v_a_4053_);
v___x_4058_ = v_reuseFailAlloc_4059_;
goto v_reusejp_4057_;
}
v_reusejp_4057_:
{
return v___x_4058_;
}
}
}
}
else
{
lean_object* v_a_4061_; lean_object* v_a_4062_; lean_object* v___x_4064_; uint8_t v_isShared_4065_; uint8_t v_isSharedCheck_4069_; 
lean_dec(v_a_4023_);
lean_del_object(v___x_4020_);
lean_dec(v_body_4018_);
lean_dec(v_thenTk_4017_);
lean_dec_ref(v_cond_4016_);
lean_dec_ref(v_bs_4008_);
v_a_4061_ = lean_ctor_get(v___x_4025_, 0);
v_a_4062_ = lean_ctor_get(v___x_4025_, 1);
v_isSharedCheck_4069_ = !lean_is_exclusive(v___x_4025_);
if (v_isSharedCheck_4069_ == 0)
{
v___x_4064_ = v___x_4025_;
v_isShared_4065_ = v_isSharedCheck_4069_;
goto v_resetjp_4063_;
}
else
{
lean_inc(v_a_4062_);
lean_inc(v_a_4061_);
lean_dec(v___x_4025_);
v___x_4064_ = lean_box(0);
v_isShared_4065_ = v_isSharedCheck_4069_;
goto v_resetjp_4063_;
}
v_resetjp_4063_:
{
lean_object* v___x_4067_; 
if (v_isShared_4065_ == 0)
{
v___x_4067_ = v___x_4064_;
goto v_reusejp_4066_;
}
else
{
lean_object* v_reuseFailAlloc_4068_; 
v_reuseFailAlloc_4068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4068_, 0, v_a_4061_);
lean_ctor_set(v_reuseFailAlloc_4068_, 1, v_a_4062_);
v___x_4067_ = v_reuseFailAlloc_4068_;
goto v_reusejp_4066_;
}
v_reusejp_4066_:
{
return v___x_4067_;
}
}
}
}
else
{
lean_object* v_a_4070_; lean_object* v_a_4071_; lean_object* v___x_4073_; uint8_t v_isShared_4074_; uint8_t v_isSharedCheck_4078_; 
lean_del_object(v___x_4020_);
lean_dec(v_body_4018_);
lean_dec(v_thenTk_4017_);
lean_dec_ref(v_cond_4016_);
lean_dec(v_ifTk_4015_);
lean_dec_ref(v_bs_4008_);
v_a_4070_ = lean_ctor_get(v___x_4022_, 0);
v_a_4071_ = lean_ctor_get(v___x_4022_, 1);
v_isSharedCheck_4078_ = !lean_is_exclusive(v___x_4022_);
if (v_isSharedCheck_4078_ == 0)
{
v___x_4073_ = v___x_4022_;
v_isShared_4074_ = v_isSharedCheck_4078_;
goto v_resetjp_4072_;
}
else
{
lean_inc(v_a_4071_);
lean_inc(v_a_4070_);
lean_dec(v___x_4022_);
v___x_4073_ = lean_box(0);
v_isShared_4074_ = v_isSharedCheck_4078_;
goto v_resetjp_4072_;
}
v_resetjp_4072_:
{
lean_object* v___x_4076_; 
if (v_isShared_4074_ == 0)
{
v___x_4076_ = v___x_4073_;
goto v_reusejp_4075_;
}
else
{
lean_object* v_reuseFailAlloc_4077_; 
v_reuseFailAlloc_4077_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4077_, 0, v_a_4070_);
lean_ctor_set(v_reuseFailAlloc_4077_, 1, v_a_4071_);
v___x_4076_ = v_reuseFailAlloc_4077_;
goto v_reusejp_4075_;
}
v_reusejp_4075_:
{
return v___x_4076_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1___boxed(lean_object* v_sz_4080_, lean_object* v_i_4081_, lean_object* v_bs_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_){
_start:
{
size_t v_sz_boxed_4085_; size_t v_i_boxed_4086_; lean_object* v_res_4087_; 
v_sz_boxed_4085_ = lean_unbox_usize(v_sz_4080_);
lean_dec(v_sz_4080_);
v_i_boxed_4086_ = lean_unbox_usize(v_i_4081_);
lean_dec(v_i_4081_);
v_res_4087_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(v_sz_boxed_4085_, v_i_boxed_4086_, v_bs_4082_, v___y_4083_, v___y_4084_);
lean_dec_ref(v___y_4083_);
return v_res_4087_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(lean_object* v_a_4088_, lean_object* v_x_4089_, lean_object* v___y_4090_, lean_object* v___y_4091_){
_start:
{
lean_object* v___x_4092_; lean_object* v___x_4093_; 
v___x_4092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4092_, 0, v_a_4088_);
v___x_4093_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4093_, 0, v___x_4092_);
lean_ctor_set(v___x_4093_, 1, v___y_4091_);
return v___x_4093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0___boxed(lean_object* v_a_4094_, lean_object* v_x_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_){
_start:
{
lean_object* v_res_4098_; 
v_res_4098_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4094_, v_x_4095_, v___y_4096_, v___y_4097_);
lean_dec_ref(v___y_4096_);
lean_dec_ref(v_x_4095_);
return v_res_4098_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(lean_object* v___x_4099_, lean_object* v_val_4100_, lean_object* v_elseIfs_4101_, lean_object* v_ifTk_4102_, lean_object* v_cond_4103_, lean_object* v_thenTk_4104_, lean_object* v_thenBody_4105_, lean_object* v_a_4106_, lean_object* v_____r_4107_, lean_object* v_elseBody_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_){
_start:
{
lean_object* v___x_4111_; lean_object* v___x_4112_; 
lean_inc(v_elseBody_4108_);
v___x_4111_ = l_Lean_Syntax_getKind(v_elseBody_4108_);
v___x_4112_ = l_Lean_Fmt_getConditionalFormatter_x3f(v___x_4099_, v___x_4111_);
lean_dec(v___x_4111_);
if (lean_obj_tag(v___x_4112_) == 1)
{
lean_object* v_val_4113_; lean_object* v___x_4115_; uint8_t v_isShared_4116_; uint8_t v_isSharedCheck_4173_; 
v_val_4113_ = lean_ctor_get(v___x_4112_, 0);
v_isSharedCheck_4173_ = !lean_is_exclusive(v___x_4112_);
if (v_isSharedCheck_4173_ == 0)
{
v___x_4115_ = v___x_4112_;
v_isShared_4116_ = v_isSharedCheck_4173_;
goto v_resetjp_4114_;
}
else
{
lean_inc(v_val_4113_);
lean_dec(v___x_4112_);
v___x_4115_ = lean_box(0);
v_isShared_4116_ = v_isSharedCheck_4173_;
goto v_resetjp_4114_;
}
v_resetjp_4114_:
{
lean_object* v___x_4117_; 
lean_inc_ref(v___y_4109_);
v___x_4117_ = lean_apply_3(v_val_4113_, v_elseBody_4108_, v___y_4109_, v___y_4110_);
if (lean_obj_tag(v___x_4117_) == 0)
{
lean_object* v_a_4118_; 
v_a_4118_ = lean_ctor_get(v___x_4117_, 0);
lean_inc(v_a_4118_);
if (lean_obj_tag(v_a_4118_) == 1)
{
lean_object* v_val_4119_; lean_object* v___x_4121_; uint8_t v_isShared_4122_; uint8_t v_isSharedCheck_4151_; 
lean_del_object(v___x_4115_);
lean_dec_ref(v_a_4106_);
v_val_4119_ = lean_ctor_get(v_a_4118_, 0);
v_isSharedCheck_4151_ = !lean_is_exclusive(v_a_4118_);
if (v_isSharedCheck_4151_ == 0)
{
v___x_4121_ = v_a_4118_;
v_isShared_4122_ = v_isSharedCheck_4151_;
goto v_resetjp_4120_;
}
else
{
lean_inc(v_val_4119_);
lean_dec(v_a_4118_);
v___x_4121_ = lean_box(0);
v_isShared_4122_ = v_isSharedCheck_4151_;
goto v_resetjp_4120_;
}
v_resetjp_4120_:
{
lean_object* v_a_4123_; lean_object* v___x_4125_; uint8_t v_isShared_4126_; uint8_t v_isSharedCheck_4149_; 
v_a_4123_ = lean_ctor_get(v___x_4117_, 1);
v_isSharedCheck_4149_ = !lean_is_exclusive(v___x_4117_);
if (v_isSharedCheck_4149_ == 0)
{
lean_object* v_unused_4150_; 
v_unused_4150_ = lean_ctor_get(v___x_4117_, 0);
lean_dec(v_unused_4150_);
v___x_4125_ = v___x_4117_;
v_isShared_4126_ = v_isSharedCheck_4149_;
goto v_resetjp_4124_;
}
else
{
lean_inc(v_a_4123_);
lean_dec(v___x_4117_);
v___x_4125_ = lean_box(0);
v_isShared_4126_ = v_isSharedCheck_4149_;
goto v_resetjp_4124_;
}
v_resetjp_4124_:
{
lean_object* v_ifTk_4127_; lean_object* v_cond_4128_; lean_object* v_thenTk_4129_; lean_object* v_thenBody_4130_; lean_object* v_elseTk_x3f_4131_; lean_object* v_elseBody_x3f_4132_; lean_object* v___x_4134_; uint8_t v_isShared_4135_; uint8_t v_isSharedCheck_4147_; 
v_ifTk_4127_ = lean_ctor_get(v_val_4119_, 0);
v_cond_4128_ = lean_ctor_get(v_val_4119_, 1);
v_thenTk_4129_ = lean_ctor_get(v_val_4119_, 2);
v_thenBody_4130_ = lean_ctor_get(v_val_4119_, 3);
v_elseTk_x3f_4131_ = lean_ctor_get(v_val_4119_, 5);
v_elseBody_x3f_4132_ = lean_ctor_get(v_val_4119_, 6);
v_isSharedCheck_4147_ = !lean_is_exclusive(v_val_4119_);
if (v_isSharedCheck_4147_ == 0)
{
lean_object* v_unused_4148_; 
v_unused_4148_ = lean_ctor_get(v_val_4119_, 4);
lean_dec(v_unused_4148_);
v___x_4134_ = v_val_4119_;
v_isShared_4135_ = v_isSharedCheck_4147_;
goto v_resetjp_4133_;
}
else
{
lean_inc(v_elseBody_x3f_4132_);
lean_inc(v_elseTk_x3f_4131_);
lean_inc(v_thenBody_4130_);
lean_inc(v_thenTk_4129_);
lean_inc(v_cond_4128_);
lean_inc(v_ifTk_4127_);
lean_dec(v_val_4119_);
v___x_4134_ = lean_box(0);
v_isShared_4135_ = v_isSharedCheck_4147_;
goto v_resetjp_4133_;
}
v_resetjp_4133_:
{
lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v___x_4139_; 
v___x_4136_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4136_, 0, v_val_4100_);
lean_ctor_set(v___x_4136_, 1, v_ifTk_4127_);
lean_ctor_set(v___x_4136_, 2, v_cond_4128_);
lean_ctor_set(v___x_4136_, 3, v_thenTk_4129_);
lean_ctor_set(v___x_4136_, 4, v_thenBody_4130_);
v___x_4137_ = lean_array_push(v_elseIfs_4101_, v___x_4136_);
if (v_isShared_4135_ == 0)
{
lean_ctor_set(v___x_4134_, 4, v___x_4137_);
lean_ctor_set(v___x_4134_, 3, v_thenBody_4105_);
lean_ctor_set(v___x_4134_, 2, v_thenTk_4104_);
lean_ctor_set(v___x_4134_, 1, v_cond_4103_);
lean_ctor_set(v___x_4134_, 0, v_ifTk_4102_);
v___x_4139_ = v___x_4134_;
goto v_reusejp_4138_;
}
else
{
lean_object* v_reuseFailAlloc_4146_; 
v_reuseFailAlloc_4146_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4146_, 0, v_ifTk_4102_);
lean_ctor_set(v_reuseFailAlloc_4146_, 1, v_cond_4103_);
lean_ctor_set(v_reuseFailAlloc_4146_, 2, v_thenTk_4104_);
lean_ctor_set(v_reuseFailAlloc_4146_, 3, v_thenBody_4105_);
lean_ctor_set(v_reuseFailAlloc_4146_, 4, v___x_4137_);
lean_ctor_set(v_reuseFailAlloc_4146_, 5, v_elseTk_x3f_4131_);
lean_ctor_set(v_reuseFailAlloc_4146_, 6, v_elseBody_x3f_4132_);
v___x_4139_ = v_reuseFailAlloc_4146_;
goto v_reusejp_4138_;
}
v_reusejp_4138_:
{
lean_object* v___x_4141_; 
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 0, v___x_4139_);
v___x_4141_ = v___x_4121_;
goto v_reusejp_4140_;
}
else
{
lean_object* v_reuseFailAlloc_4145_; 
v_reuseFailAlloc_4145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4145_, 0, v___x_4139_);
v___x_4141_ = v_reuseFailAlloc_4145_;
goto v_reusejp_4140_;
}
v_reusejp_4140_:
{
lean_object* v___x_4143_; 
if (v_isShared_4126_ == 0)
{
lean_ctor_set(v___x_4125_, 0, v___x_4141_);
v___x_4143_ = v___x_4125_;
goto v_reusejp_4142_;
}
else
{
lean_object* v_reuseFailAlloc_4144_; 
v_reuseFailAlloc_4144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4144_, 0, v___x_4141_);
lean_ctor_set(v_reuseFailAlloc_4144_, 1, v_a_4123_);
v___x_4143_ = v_reuseFailAlloc_4144_;
goto v_reusejp_4142_;
}
v_reusejp_4142_:
{
return v___x_4143_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4152_; lean_object* v___x_4154_; uint8_t v_isShared_4155_; uint8_t v_isSharedCheck_4162_; 
lean_dec(v_a_4118_);
lean_dec(v_thenBody_4105_);
lean_dec(v_thenTk_4104_);
lean_dec_ref(v_cond_4103_);
lean_dec(v_ifTk_4102_);
lean_dec_ref(v_elseIfs_4101_);
lean_dec(v_val_4100_);
v_a_4152_ = lean_ctor_get(v___x_4117_, 1);
v_isSharedCheck_4162_ = !lean_is_exclusive(v___x_4117_);
if (v_isSharedCheck_4162_ == 0)
{
lean_object* v_unused_4163_; 
v_unused_4163_ = lean_ctor_get(v___x_4117_, 0);
lean_dec(v_unused_4163_);
v___x_4154_ = v___x_4117_;
v_isShared_4155_ = v_isSharedCheck_4162_;
goto v_resetjp_4153_;
}
else
{
lean_inc(v_a_4152_);
lean_dec(v___x_4117_);
v___x_4154_ = lean_box(0);
v_isShared_4155_ = v_isSharedCheck_4162_;
goto v_resetjp_4153_;
}
v_resetjp_4153_:
{
lean_object* v___x_4157_; 
if (v_isShared_4116_ == 0)
{
lean_ctor_set_tag(v___x_4115_, 0);
lean_ctor_set(v___x_4115_, 0, v_a_4106_);
v___x_4157_ = v___x_4115_;
goto v_reusejp_4156_;
}
else
{
lean_object* v_reuseFailAlloc_4161_; 
v_reuseFailAlloc_4161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4161_, 0, v_a_4106_);
v___x_4157_ = v_reuseFailAlloc_4161_;
goto v_reusejp_4156_;
}
v_reusejp_4156_:
{
lean_object* v___x_4159_; 
if (v_isShared_4155_ == 0)
{
lean_ctor_set(v___x_4154_, 0, v___x_4157_);
v___x_4159_ = v___x_4154_;
goto v_reusejp_4158_;
}
else
{
lean_object* v_reuseFailAlloc_4160_; 
v_reuseFailAlloc_4160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4160_, 0, v___x_4157_);
lean_ctor_set(v_reuseFailAlloc_4160_, 1, v_a_4152_);
v___x_4159_ = v_reuseFailAlloc_4160_;
goto v_reusejp_4158_;
}
v_reusejp_4158_:
{
return v___x_4159_;
}
}
}
}
}
else
{
lean_object* v_a_4164_; lean_object* v_a_4165_; lean_object* v___x_4167_; uint8_t v_isShared_4168_; uint8_t v_isSharedCheck_4172_; 
lean_del_object(v___x_4115_);
lean_dec_ref(v_a_4106_);
lean_dec(v_thenBody_4105_);
lean_dec(v_thenTk_4104_);
lean_dec_ref(v_cond_4103_);
lean_dec(v_ifTk_4102_);
lean_dec_ref(v_elseIfs_4101_);
lean_dec(v_val_4100_);
v_a_4164_ = lean_ctor_get(v___x_4117_, 0);
v_a_4165_ = lean_ctor_get(v___x_4117_, 1);
v_isSharedCheck_4172_ = !lean_is_exclusive(v___x_4117_);
if (v_isSharedCheck_4172_ == 0)
{
v___x_4167_ = v___x_4117_;
v_isShared_4168_ = v_isSharedCheck_4172_;
goto v_resetjp_4166_;
}
else
{
lean_inc(v_a_4165_);
lean_inc(v_a_4164_);
lean_dec(v___x_4117_);
v___x_4167_ = lean_box(0);
v_isShared_4168_ = v_isSharedCheck_4172_;
goto v_resetjp_4166_;
}
v_resetjp_4166_:
{
lean_object* v___x_4170_; 
if (v_isShared_4168_ == 0)
{
v___x_4170_ = v___x_4167_;
goto v_reusejp_4169_;
}
else
{
lean_object* v_reuseFailAlloc_4171_; 
v_reuseFailAlloc_4171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4171_, 0, v_a_4164_);
lean_ctor_set(v_reuseFailAlloc_4171_, 1, v_a_4165_);
v___x_4170_ = v_reuseFailAlloc_4171_;
goto v_reusejp_4169_;
}
v_reusejp_4169_:
{
return v___x_4170_;
}
}
}
}
}
else
{
lean_object* v___x_4174_; lean_object* v___x_4175_; 
lean_dec(v___x_4112_);
lean_dec(v_elseBody_4108_);
lean_dec(v_thenBody_4105_);
lean_dec(v_thenTk_4104_);
lean_dec_ref(v_cond_4103_);
lean_dec(v_ifTk_4102_);
lean_dec_ref(v_elseIfs_4101_);
lean_dec(v_val_4100_);
v___x_4174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4174_, 0, v_a_4106_);
v___x_4175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4175_, 0, v___x_4174_);
lean_ctor_set(v___x_4175_, 1, v___y_4110_);
return v___x_4175_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1___boxed(lean_object* v___x_4176_, lean_object* v_val_4177_, lean_object* v_elseIfs_4178_, lean_object* v_ifTk_4179_, lean_object* v_cond_4180_, lean_object* v_thenTk_4181_, lean_object* v_thenBody_4182_, lean_object* v_a_4183_, lean_object* v_____r_4184_, lean_object* v_elseBody_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_){
_start:
{
lean_object* v_res_4188_; 
v_res_4188_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4176_, v_val_4177_, v_elseIfs_4178_, v_ifTk_4179_, v_cond_4180_, v_thenTk_4181_, v_thenBody_4182_, v_a_4183_, v_____r_4184_, v_elseBody_4185_, v___y_4186_, v___y_4187_);
lean_dec_ref(v___y_4186_);
return v_res_4188_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(lean_object* v___x_4203_, lean_object* v_a_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_){
_start:
{
lean_object* v___y_4208_; lean_object* v_elseTk_x3f_4232_; 
v_elseTk_x3f_4232_ = lean_ctor_get(v_a_4204_, 5);
if (lean_obj_tag(v_elseTk_x3f_4232_) == 1)
{
lean_object* v_elseBody_x3f_4233_; 
v_elseBody_x3f_4233_ = lean_ctor_get(v_a_4204_, 6);
if (lean_obj_tag(v_elseBody_x3f_4233_) == 1)
{
lean_object* v_ifTk_4234_; lean_object* v_cond_4235_; lean_object* v_thenTk_4236_; lean_object* v_thenBody_4237_; lean_object* v_elseIfs_4238_; lean_object* v_val_4239_; lean_object* v_val_4240_; lean_object* v___x_4241_; uint8_t v___x_4242_; 
v_ifTk_4234_ = lean_ctor_get(v_a_4204_, 0);
lean_inc(v_ifTk_4234_);
v_cond_4235_ = lean_ctor_get(v_a_4204_, 1);
lean_inc_ref(v_cond_4235_);
v_thenTk_4236_ = lean_ctor_get(v_a_4204_, 2);
lean_inc(v_thenTk_4236_);
v_thenBody_4237_ = lean_ctor_get(v_a_4204_, 3);
lean_inc(v_thenBody_4237_);
v_elseIfs_4238_ = lean_ctor_get(v_a_4204_, 4);
lean_inc_ref(v_elseIfs_4238_);
v_val_4239_ = lean_ctor_get(v_elseTk_x3f_4232_, 0);
lean_inc(v_val_4239_);
v_val_4240_ = lean_ctor_get(v_elseBody_x3f_4233_, 0);
v___x_4241_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3));
lean_inc(v_val_4240_);
v___x_4242_ = l_Lean_Syntax_isOfKind(v_val_4240_, v___x_4241_);
if (v___x_4242_ == 0)
{
lean_object* v___x_4243_; lean_object* v___x_4244_; 
lean_inc(v_val_4240_);
v___x_4243_ = lean_box(0);
lean_inc_ref(v___x_4203_);
v___x_4244_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4203_, v_val_4239_, v_elseIfs_4238_, v_ifTk_4234_, v_cond_4235_, v_thenTk_4236_, v_thenBody_4237_, v_a_4204_, v___x_4243_, v_val_4240_, v___y_4205_, v___y_4206_);
v___y_4208_ = v___x_4244_;
goto v___jp_4207_;
}
else
{
lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; uint8_t v___x_4248_; 
v___x_4245_ = lean_unsigned_to_nat(0u);
v___x_4246_ = l_Lean_Syntax_getArg(v_val_4240_, v___x_4245_);
v___x_4247_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5));
lean_inc(v___x_4246_);
v___x_4248_ = l_Lean_Syntax_isOfKind(v___x_4246_, v___x_4247_);
if (v___x_4248_ == 0)
{
lean_object* v___x_4249_; lean_object* v___x_4250_; 
lean_inc(v_val_4240_);
lean_dec(v___x_4246_);
v___x_4249_ = lean_box(0);
lean_inc_ref(v___x_4203_);
v___x_4250_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4203_, v_val_4239_, v_elseIfs_4238_, v_ifTk_4234_, v_cond_4235_, v_thenTk_4236_, v_thenBody_4237_, v_a_4204_, v___x_4249_, v_val_4240_, v___y_4205_, v___y_4206_);
v___y_4208_ = v___x_4250_;
goto v___jp_4207_;
}
else
{
lean_object* v___x_4251_; lean_object* v___x_4252_; uint8_t v___x_4253_; 
v___x_4251_ = l_Lean_Syntax_getArg(v___x_4246_, v___x_4245_);
lean_dec(v___x_4246_);
v___x_4252_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_4251_);
v___x_4253_ = l_Lean_Syntax_matchesNull(v___x_4251_, v___x_4252_);
if (v___x_4253_ == 0)
{
lean_object* v___x_4254_; lean_object* v___x_4255_; 
lean_inc(v_val_4240_);
lean_dec(v___x_4251_);
v___x_4254_ = lean_box(0);
lean_inc_ref(v___x_4203_);
v___x_4255_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4203_, v_val_4239_, v_elseIfs_4238_, v_ifTk_4234_, v_cond_4235_, v_thenTk_4236_, v_thenBody_4237_, v_a_4204_, v___x_4254_, v_val_4240_, v___y_4205_, v___y_4206_);
v___y_4208_ = v___x_4255_;
goto v___jp_4207_;
}
else
{
lean_object* v___x_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; 
v___x_4256_ = l_Lean_Syntax_getArg(v___x_4251_, v___x_4245_);
lean_dec(v___x_4251_);
v___x_4257_ = lean_box(0);
lean_inc_ref(v___x_4203_);
v___x_4258_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4203_, v_val_4239_, v_elseIfs_4238_, v_ifTk_4234_, v_cond_4235_, v_thenTk_4236_, v_thenBody_4237_, v_a_4204_, v___x_4257_, v___x_4256_, v___y_4205_, v___y_4206_);
v___y_4208_ = v___x_4258_;
goto v___jp_4207_;
}
}
}
}
else
{
lean_object* v___x_4259_; lean_object* v___x_4260_; 
lean_inc(v_elseBody_x3f_4233_);
lean_inc_ref(v_elseTk_x3f_4232_);
v___x_4259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4259_, 0, v_elseTk_x3f_4232_);
lean_ctor_set(v___x_4259_, 1, v_elseBody_x3f_4233_);
v___x_4260_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4204_, v___x_4259_, v___y_4205_, v___y_4206_);
lean_dec_ref_known(v___x_4259_, 2);
v___y_4208_ = v___x_4260_;
goto v___jp_4207_;
}
}
else
{
lean_object* v_elseBody_x3f_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; 
v_elseBody_x3f_4261_ = lean_ctor_get(v_a_4204_, 6);
lean_inc(v_elseBody_x3f_4261_);
lean_inc(v_elseTk_x3f_4232_);
v___x_4262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4262_, 0, v_elseTk_x3f_4232_);
lean_ctor_set(v___x_4262_, 1, v_elseBody_x3f_4261_);
v___x_4263_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4204_, v___x_4262_, v___y_4205_, v___y_4206_);
lean_dec_ref_known(v___x_4262_, 2);
v___y_4208_ = v___x_4263_;
goto v___jp_4207_;
}
v___jp_4207_:
{
if (lean_obj_tag(v___y_4208_) == 0)
{
lean_object* v_a_4209_; 
v_a_4209_ = lean_ctor_get(v___y_4208_, 0);
lean_inc(v_a_4209_);
if (lean_obj_tag(v_a_4209_) == 0)
{
lean_object* v_a_4210_; lean_object* v___x_4212_; uint8_t v_isShared_4213_; uint8_t v_isSharedCheck_4218_; 
lean_dec_ref(v___x_4203_);
v_a_4210_ = lean_ctor_get(v___y_4208_, 1);
v_isSharedCheck_4218_ = !lean_is_exclusive(v___y_4208_);
if (v_isSharedCheck_4218_ == 0)
{
lean_object* v_unused_4219_; 
v_unused_4219_ = lean_ctor_get(v___y_4208_, 0);
lean_dec(v_unused_4219_);
v___x_4212_ = v___y_4208_;
v_isShared_4213_ = v_isSharedCheck_4218_;
goto v_resetjp_4211_;
}
else
{
lean_inc(v_a_4210_);
lean_dec(v___y_4208_);
v___x_4212_ = lean_box(0);
v_isShared_4213_ = v_isSharedCheck_4218_;
goto v_resetjp_4211_;
}
v_resetjp_4211_:
{
lean_object* v_a_4214_; lean_object* v___x_4216_; 
v_a_4214_ = lean_ctor_get(v_a_4209_, 0);
lean_inc(v_a_4214_);
lean_dec_ref_known(v_a_4209_, 1);
if (v_isShared_4213_ == 0)
{
lean_ctor_set(v___x_4212_, 0, v_a_4214_);
v___x_4216_ = v___x_4212_;
goto v_reusejp_4215_;
}
else
{
lean_object* v_reuseFailAlloc_4217_; 
v_reuseFailAlloc_4217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4217_, 0, v_a_4214_);
lean_ctor_set(v_reuseFailAlloc_4217_, 1, v_a_4210_);
v___x_4216_ = v_reuseFailAlloc_4217_;
goto v_reusejp_4215_;
}
v_reusejp_4215_:
{
return v___x_4216_;
}
}
}
else
{
lean_object* v_a_4220_; lean_object* v_a_4221_; 
v_a_4220_ = lean_ctor_get(v___y_4208_, 1);
lean_inc(v_a_4220_);
lean_dec_ref_known(v___y_4208_, 2);
v_a_4221_ = lean_ctor_get(v_a_4209_, 0);
lean_inc(v_a_4221_);
lean_dec_ref_known(v_a_4209_, 1);
v_a_4204_ = v_a_4221_;
v___y_4206_ = v_a_4220_;
goto _start;
}
}
else
{
lean_object* v_a_4223_; lean_object* v_a_4224_; lean_object* v___x_4226_; uint8_t v_isShared_4227_; uint8_t v_isSharedCheck_4231_; 
lean_dec_ref(v___x_4203_);
v_a_4223_ = lean_ctor_get(v___y_4208_, 0);
v_a_4224_ = lean_ctor_get(v___y_4208_, 1);
v_isSharedCheck_4231_ = !lean_is_exclusive(v___y_4208_);
if (v_isSharedCheck_4231_ == 0)
{
v___x_4226_ = v___y_4208_;
v_isShared_4227_ = v_isSharedCheck_4231_;
goto v_resetjp_4225_;
}
else
{
lean_inc(v_a_4224_);
lean_inc(v_a_4223_);
lean_dec(v___y_4208_);
v___x_4226_ = lean_box(0);
v_isShared_4227_ = v_isSharedCheck_4231_;
goto v_resetjp_4225_;
}
v_resetjp_4225_:
{
lean_object* v___x_4229_; 
if (v_isShared_4227_ == 0)
{
v___x_4229_ = v___x_4226_;
goto v_reusejp_4228_;
}
else
{
lean_object* v_reuseFailAlloc_4230_; 
v_reuseFailAlloc_4230_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4230_, 0, v_a_4223_);
lean_ctor_set(v_reuseFailAlloc_4230_, 1, v_a_4224_);
v___x_4229_ = v_reuseFailAlloc_4230_;
goto v_reusejp_4228_;
}
v_reusejp_4228_:
{
return v___x_4229_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___boxed(lean_object* v___x_4264_, lean_object* v_a_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_){
_start:
{
lean_object* v_res_4268_; 
v_res_4268_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v___x_4264_, v_a_4265_, v___y_4266_, v___y_4267_);
lean_dec_ref(v___y_4266_);
return v_res_4268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConditional(lean_object* v_initialFmt_4269_, lean_object* v_stx_4270_, lean_object* v_a_4271_, lean_object* v_a_4272_){
_start:
{
lean_object* v___y_4274_; lean_object* v___y_4275_; lean_object* v___y_4276_; lean_object* v___y_4277_; lean_object* v___y_4278_; uint8_t v___y_4279_; lean_object* v___y_4280_; lean_object* v___y_4281_; lean_object* v___y_4282_; lean_object* v___y_4286_; lean_object* v___y_4287_; lean_object* v___y_4288_; lean_object* v___y_4289_; lean_object* v___y_4290_; lean_object* v___y_4291_; uint8_t v___y_4292_; lean_object* v___y_4293_; lean_object* v___y_4294_; lean_object* v_env_4300_; lean_object* v___x_4301_; 
v_env_4300_ = lean_ctor_get(v_a_4271_, 0);
lean_inc_ref(v_a_4271_);
lean_inc(v_stx_4270_);
v___x_4301_ = lean_apply_3(v_initialFmt_4269_, v_stx_4270_, v_a_4271_, v_a_4272_);
if (lean_obj_tag(v___x_4301_) == 0)
{
lean_object* v_a_4302_; 
v_a_4302_ = lean_ctor_get(v___x_4301_, 0);
lean_inc(v_a_4302_);
if (lean_obj_tag(v_a_4302_) == 1)
{
lean_object* v_a_4303_; lean_object* v_val_4304_; lean_object* v___x_4305_; 
v_a_4303_ = lean_ctor_get(v___x_4301_, 1);
lean_inc(v_a_4303_);
lean_dec_ref_known(v___x_4301_, 2);
v_val_4304_ = lean_ctor_get(v_a_4302_, 0);
lean_inc(v_val_4304_);
lean_dec_ref_known(v_a_4302_, 1);
v___x_4305_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(v_stx_4270_, v_a_4271_, v_a_4303_);
lean_dec(v_stx_4270_);
if (lean_obj_tag(v___x_4305_) == 0)
{
lean_object* v_a_4306_; lean_object* v_a_4307_; uint8_t v___y_4309_; uint8_t v___x_4359_; 
v_a_4306_ = lean_ctor_get(v___x_4305_, 0);
lean_inc(v_a_4306_);
v_a_4307_ = lean_ctor_get(v___x_4305_, 1);
lean_inc(v_a_4307_);
lean_dec_ref_known(v___x_4305_, 2);
v___x_4359_ = lean_unbox(v_a_4306_);
lean_dec(v_a_4306_);
if (v___x_4359_ == 0)
{
uint8_t v___x_4360_; 
v___x_4360_ = 1;
v___y_4309_ = v___x_4360_;
goto v___jp_4308_;
}
else
{
uint8_t v___x_4361_; 
v___x_4361_ = 0;
v___y_4309_ = v___x_4361_;
goto v___jp_4308_;
}
v___jp_4308_:
{
lean_object* v___x_4310_; 
lean_inc_ref(v_env_4300_);
v___x_4310_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v_env_4300_, v_val_4304_, v_a_4271_, v_a_4307_);
if (lean_obj_tag(v___x_4310_) == 0)
{
lean_object* v_a_4311_; lean_object* v_a_4312_; lean_object* v_ifTk_4313_; lean_object* v_cond_4314_; lean_object* v_thenTk_4315_; lean_object* v_thenBody_4316_; lean_object* v_elseIfs_4317_; lean_object* v_elseTk_x3f_4318_; lean_object* v_elseBody_x3f_4319_; lean_object* v___x_4320_; 
v_a_4311_ = lean_ctor_get(v___x_4310_, 0);
lean_inc(v_a_4311_);
v_a_4312_ = lean_ctor_get(v___x_4310_, 1);
lean_inc(v_a_4312_);
lean_dec_ref_known(v___x_4310_, 2);
v_ifTk_4313_ = lean_ctor_get(v_a_4311_, 0);
lean_inc(v_ifTk_4313_);
v_cond_4314_ = lean_ctor_get(v_a_4311_, 1);
lean_inc_ref(v_cond_4314_);
v_thenTk_4315_ = lean_ctor_get(v_a_4311_, 2);
lean_inc(v_thenTk_4315_);
v_thenBody_4316_ = lean_ctor_get(v_a_4311_, 3);
lean_inc(v_thenBody_4316_);
v_elseIfs_4317_ = lean_ctor_get(v_a_4311_, 4);
lean_inc_ref(v_elseIfs_4317_);
v_elseTk_x3f_4318_ = lean_ctor_get(v_a_4311_, 5);
lean_inc(v_elseTk_x3f_4318_);
v_elseBody_x3f_4319_ = lean_ctor_get(v_a_4311_, 6);
lean_inc(v_elseBody_x3f_4319_);
lean_dec(v_a_4311_);
v___x_4320_ = l_Lean_Fmt_fmt(v_ifTk_4313_, v_a_4271_, v_a_4312_);
if (lean_obj_tag(v___x_4320_) == 0)
{
lean_object* v_a_4321_; lean_object* v_a_4322_; lean_object* v___x_4323_; 
v_a_4321_ = lean_ctor_get(v___x_4320_, 0);
lean_inc(v_a_4321_);
v_a_4322_ = lean_ctor_get(v___x_4320_, 1);
lean_inc(v_a_4322_);
lean_dec_ref_known(v___x_4320_, 2);
v___x_4323_ = l_Lean_Fmt_fmt(v_thenTk_4315_, v_a_4271_, v_a_4322_);
if (lean_obj_tag(v___x_4323_) == 0)
{
lean_object* v_a_4324_; lean_object* v_a_4325_; lean_object* v___x_4326_; 
v_a_4324_ = lean_ctor_get(v___x_4323_, 0);
lean_inc(v_a_4324_);
v_a_4325_ = lean_ctor_get(v___x_4323_, 1);
lean_inc(v_a_4325_);
lean_dec_ref_known(v___x_4323_, 2);
v___x_4326_ = l_Lean_Fmt_fmt(v_thenBody_4316_, v_a_4271_, v_a_4325_);
if (lean_obj_tag(v___x_4326_) == 0)
{
lean_object* v_a_4327_; lean_object* v_a_4328_; size_t v_sz_4329_; size_t v___x_4330_; lean_object* v___x_4331_; 
v_a_4327_ = lean_ctor_get(v___x_4326_, 0);
lean_inc(v_a_4327_);
v_a_4328_ = lean_ctor_get(v___x_4326_, 1);
lean_inc(v_a_4328_);
lean_dec_ref_known(v___x_4326_, 2);
v_sz_4329_ = lean_array_size(v_elseIfs_4317_);
v___x_4330_ = ((size_t)0ULL);
v___x_4331_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(v_sz_4329_, v___x_4330_, v_elseIfs_4317_, v_a_4271_, v_a_4328_);
if (lean_obj_tag(v___x_4331_) == 0)
{
if (lean_obj_tag(v_elseTk_x3f_4318_) == 0)
{
lean_object* v_a_4332_; lean_object* v_a_4333_; lean_object* v___x_4334_; 
v_a_4332_ = lean_ctor_get(v___x_4331_, 0);
lean_inc(v_a_4332_);
v_a_4333_ = lean_ctor_get(v___x_4331_, 1);
lean_inc(v_a_4333_);
lean_dec_ref_known(v___x_4331_, 2);
v___x_4334_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4286_ = v_a_4324_;
v___y_4287_ = v_a_4333_;
v___y_4288_ = v_elseBody_x3f_4319_;
v___y_4289_ = v_a_4321_;
v___y_4290_ = v_cond_4314_;
v___y_4291_ = v_a_4332_;
v___y_4292_ = v___y_4309_;
v___y_4293_ = v_a_4327_;
v___y_4294_ = v___x_4334_;
goto v___jp_4285_;
}
else
{
lean_object* v_a_4335_; lean_object* v_a_4336_; lean_object* v_val_4337_; lean_object* v___x_4338_; 
v_a_4335_ = lean_ctor_get(v___x_4331_, 0);
lean_inc(v_a_4335_);
v_a_4336_ = lean_ctor_get(v___x_4331_, 1);
lean_inc(v_a_4336_);
lean_dec_ref_known(v___x_4331_, 2);
v_val_4337_ = lean_ctor_get(v_elseTk_x3f_4318_, 0);
lean_inc(v_val_4337_);
lean_dec_ref_known(v_elseTk_x3f_4318_, 1);
v___x_4338_ = l_Lean_Fmt_fmt(v_val_4337_, v_a_4271_, v_a_4336_);
if (lean_obj_tag(v___x_4338_) == 0)
{
lean_object* v_a_4339_; lean_object* v_a_4340_; 
v_a_4339_ = lean_ctor_get(v___x_4338_, 0);
lean_inc(v_a_4339_);
v_a_4340_ = lean_ctor_get(v___x_4338_, 1);
lean_inc(v_a_4340_);
lean_dec_ref_known(v___x_4338_, 2);
v___y_4286_ = v_a_4324_;
v___y_4287_ = v_a_4340_;
v___y_4288_ = v_elseBody_x3f_4319_;
v___y_4289_ = v_a_4321_;
v___y_4290_ = v_cond_4314_;
v___y_4291_ = v_a_4335_;
v___y_4292_ = v___y_4309_;
v___y_4293_ = v_a_4327_;
v___y_4294_ = v_a_4339_;
goto v___jp_4285_;
}
else
{
lean_dec(v_a_4335_);
lean_dec(v_a_4327_);
lean_dec(v_a_4324_);
lean_dec(v_a_4321_);
lean_dec(v_elseBody_x3f_4319_);
lean_dec_ref(v_cond_4314_);
return v___x_4338_;
}
}
}
else
{
lean_object* v_a_4341_; lean_object* v_a_4342_; lean_object* v___x_4344_; uint8_t v_isShared_4345_; uint8_t v_isSharedCheck_4349_; 
lean_dec(v_a_4327_);
lean_dec(v_a_4324_);
lean_dec(v_a_4321_);
lean_dec(v_elseBody_x3f_4319_);
lean_dec(v_elseTk_x3f_4318_);
lean_dec_ref(v_cond_4314_);
v_a_4341_ = lean_ctor_get(v___x_4331_, 0);
v_a_4342_ = lean_ctor_get(v___x_4331_, 1);
v_isSharedCheck_4349_ = !lean_is_exclusive(v___x_4331_);
if (v_isSharedCheck_4349_ == 0)
{
v___x_4344_ = v___x_4331_;
v_isShared_4345_ = v_isSharedCheck_4349_;
goto v_resetjp_4343_;
}
else
{
lean_inc(v_a_4342_);
lean_inc(v_a_4341_);
lean_dec(v___x_4331_);
v___x_4344_ = lean_box(0);
v_isShared_4345_ = v_isSharedCheck_4349_;
goto v_resetjp_4343_;
}
v_resetjp_4343_:
{
lean_object* v___x_4347_; 
if (v_isShared_4345_ == 0)
{
v___x_4347_ = v___x_4344_;
goto v_reusejp_4346_;
}
else
{
lean_object* v_reuseFailAlloc_4348_; 
v_reuseFailAlloc_4348_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4348_, 0, v_a_4341_);
lean_ctor_set(v_reuseFailAlloc_4348_, 1, v_a_4342_);
v___x_4347_ = v_reuseFailAlloc_4348_;
goto v_reusejp_4346_;
}
v_reusejp_4346_:
{
return v___x_4347_;
}
}
}
}
else
{
lean_dec(v_a_4324_);
lean_dec(v_a_4321_);
lean_dec(v_elseBody_x3f_4319_);
lean_dec(v_elseTk_x3f_4318_);
lean_dec_ref(v_elseIfs_4317_);
lean_dec_ref(v_cond_4314_);
return v___x_4326_;
}
}
else
{
lean_dec(v_a_4321_);
lean_dec(v_elseBody_x3f_4319_);
lean_dec(v_elseTk_x3f_4318_);
lean_dec_ref(v_elseIfs_4317_);
lean_dec(v_thenBody_4316_);
lean_dec_ref(v_cond_4314_);
return v___x_4323_;
}
}
else
{
lean_dec(v_elseBody_x3f_4319_);
lean_dec(v_elseTk_x3f_4318_);
lean_dec_ref(v_elseIfs_4317_);
lean_dec(v_thenBody_4316_);
lean_dec(v_thenTk_4315_);
lean_dec_ref(v_cond_4314_);
return v___x_4320_;
}
}
else
{
lean_object* v_a_4350_; lean_object* v_a_4351_; lean_object* v___x_4353_; uint8_t v_isShared_4354_; uint8_t v_isSharedCheck_4358_; 
v_a_4350_ = lean_ctor_get(v___x_4310_, 0);
v_a_4351_ = lean_ctor_get(v___x_4310_, 1);
v_isSharedCheck_4358_ = !lean_is_exclusive(v___x_4310_);
if (v_isSharedCheck_4358_ == 0)
{
v___x_4353_ = v___x_4310_;
v_isShared_4354_ = v_isSharedCheck_4358_;
goto v_resetjp_4352_;
}
else
{
lean_inc(v_a_4351_);
lean_inc(v_a_4350_);
lean_dec(v___x_4310_);
v___x_4353_ = lean_box(0);
v_isShared_4354_ = v_isSharedCheck_4358_;
goto v_resetjp_4352_;
}
v_resetjp_4352_:
{
lean_object* v___x_4356_; 
if (v_isShared_4354_ == 0)
{
v___x_4356_ = v___x_4353_;
goto v_reusejp_4355_;
}
else
{
lean_object* v_reuseFailAlloc_4357_; 
v_reuseFailAlloc_4357_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4357_, 0, v_a_4350_);
lean_ctor_set(v_reuseFailAlloc_4357_, 1, v_a_4351_);
v___x_4356_ = v_reuseFailAlloc_4357_;
goto v_reusejp_4355_;
}
v_reusejp_4355_:
{
return v___x_4356_;
}
}
}
}
}
else
{
lean_object* v_a_4362_; lean_object* v_a_4363_; lean_object* v___x_4365_; uint8_t v_isShared_4366_; uint8_t v_isSharedCheck_4370_; 
lean_dec(v_val_4304_);
v_a_4362_ = lean_ctor_get(v___x_4305_, 0);
v_a_4363_ = lean_ctor_get(v___x_4305_, 1);
v_isSharedCheck_4370_ = !lean_is_exclusive(v___x_4305_);
if (v_isSharedCheck_4370_ == 0)
{
v___x_4365_ = v___x_4305_;
v_isShared_4366_ = v_isSharedCheck_4370_;
goto v_resetjp_4364_;
}
else
{
lean_inc(v_a_4363_);
lean_inc(v_a_4362_);
lean_dec(v___x_4305_);
v___x_4365_ = lean_box(0);
v_isShared_4366_ = v_isSharedCheck_4370_;
goto v_resetjp_4364_;
}
v_resetjp_4364_:
{
lean_object* v___x_4368_; 
if (v_isShared_4366_ == 0)
{
v___x_4368_ = v___x_4365_;
goto v_reusejp_4367_;
}
else
{
lean_object* v_reuseFailAlloc_4369_; 
v_reuseFailAlloc_4369_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4369_, 0, v_a_4362_);
lean_ctor_set(v_reuseFailAlloc_4369_, 1, v_a_4363_);
v___x_4368_ = v_reuseFailAlloc_4369_;
goto v_reusejp_4367_;
}
v_reusejp_4367_:
{
return v___x_4368_;
}
}
}
}
else
{
lean_object* v_a_4371_; lean_object* v___x_4373_; uint8_t v_isShared_4374_; uint8_t v_isSharedCheck_4379_; 
lean_dec(v_a_4302_);
lean_dec(v_stx_4270_);
v_a_4371_ = lean_ctor_get(v___x_4301_, 1);
v_isSharedCheck_4379_ = !lean_is_exclusive(v___x_4301_);
if (v_isSharedCheck_4379_ == 0)
{
lean_object* v_unused_4380_; 
v_unused_4380_ = lean_ctor_get(v___x_4301_, 0);
lean_dec(v_unused_4380_);
v___x_4373_ = v___x_4301_;
v_isShared_4374_ = v_isSharedCheck_4379_;
goto v_resetjp_4372_;
}
else
{
lean_inc(v_a_4371_);
lean_dec(v___x_4301_);
v___x_4373_ = lean_box(0);
v_isShared_4374_ = v_isSharedCheck_4379_;
goto v_resetjp_4372_;
}
v_resetjp_4372_:
{
lean_object* v___x_4375_; lean_object* v___x_4377_; 
v___x_4375_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_4374_ == 0)
{
lean_ctor_set_tag(v___x_4373_, 1);
lean_ctor_set(v___x_4373_, 0, v___x_4375_);
v___x_4377_ = v___x_4373_;
goto v_reusejp_4376_;
}
else
{
lean_object* v_reuseFailAlloc_4378_; 
v_reuseFailAlloc_4378_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4378_, 0, v___x_4375_);
lean_ctor_set(v_reuseFailAlloc_4378_, 1, v_a_4371_);
v___x_4377_ = v_reuseFailAlloc_4378_;
goto v_reusejp_4376_;
}
v_reusejp_4376_:
{
return v___x_4377_;
}
}
}
}
else
{
lean_object* v_a_4381_; lean_object* v_a_4382_; lean_object* v___x_4384_; uint8_t v_isShared_4385_; uint8_t v_isSharedCheck_4389_; 
lean_dec(v_stx_4270_);
v_a_4381_ = lean_ctor_get(v___x_4301_, 0);
v_a_4382_ = lean_ctor_get(v___x_4301_, 1);
v_isSharedCheck_4389_ = !lean_is_exclusive(v___x_4301_);
if (v_isSharedCheck_4389_ == 0)
{
v___x_4384_ = v___x_4301_;
v_isShared_4385_ = v_isSharedCheck_4389_;
goto v_resetjp_4383_;
}
else
{
lean_inc(v_a_4382_);
lean_inc(v_a_4381_);
lean_dec(v___x_4301_);
v___x_4384_ = lean_box(0);
v_isShared_4385_ = v_isSharedCheck_4389_;
goto v_resetjp_4383_;
}
v_resetjp_4383_:
{
lean_object* v___x_4387_; 
if (v_isShared_4385_ == 0)
{
v___x_4387_ = v___x_4384_;
goto v_reusejp_4386_;
}
else
{
lean_object* v_reuseFailAlloc_4388_; 
v_reuseFailAlloc_4388_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4388_, 0, v_a_4381_);
lean_ctor_set(v_reuseFailAlloc_4388_, 1, v_a_4382_);
v___x_4387_ = v_reuseFailAlloc_4388_;
goto v_reusejp_4386_;
}
v_reusejp_4386_:
{
return v___x_4387_;
}
}
}
v___jp_4273_:
{
lean_object* v___x_4283_; lean_object* v___x_4284_; 
v___x_4283_ = l_Lean_Fmt_Layouts_conditional(v___y_4276_, v___y_4277_, v___y_4275_, v___y_4280_, v___y_4278_, v___y_4281_, v___y_4282_, v___y_4279_);
lean_dec_ref(v___y_4278_);
v___x_4284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4284_, 0, v___x_4283_);
lean_ctor_set(v___x_4284_, 1, v___y_4274_);
return v___x_4284_;
}
v___jp_4285_:
{
if (lean_obj_tag(v___y_4288_) == 0)
{
lean_object* v___x_4295_; 
v___x_4295_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4274_ = v___y_4287_;
v___y_4275_ = v___y_4286_;
v___y_4276_ = v___y_4289_;
v___y_4277_ = v___y_4290_;
v___y_4278_ = v___y_4291_;
v___y_4279_ = v___y_4292_;
v___y_4280_ = v___y_4293_;
v___y_4281_ = v___y_4294_;
v___y_4282_ = v___x_4295_;
goto v___jp_4273_;
}
else
{
lean_object* v_val_4296_; lean_object* v___x_4297_; 
v_val_4296_ = lean_ctor_get(v___y_4288_, 0);
lean_inc(v_val_4296_);
lean_dec_ref_known(v___y_4288_, 1);
v___x_4297_ = l_Lean_Fmt_fmt(v_val_4296_, v_a_4271_, v___y_4287_);
if (lean_obj_tag(v___x_4297_) == 0)
{
lean_object* v_a_4298_; lean_object* v_a_4299_; 
v_a_4298_ = lean_ctor_get(v___x_4297_, 0);
lean_inc(v_a_4298_);
v_a_4299_ = lean_ctor_get(v___x_4297_, 1);
lean_inc(v_a_4299_);
lean_dec_ref_known(v___x_4297_, 2);
v___y_4274_ = v_a_4299_;
v___y_4275_ = v___y_4286_;
v___y_4276_ = v___y_4289_;
v___y_4277_ = v___y_4290_;
v___y_4278_ = v___y_4291_;
v___y_4279_ = v___y_4292_;
v___y_4280_ = v___y_4293_;
v___y_4281_ = v___y_4294_;
v___y_4282_ = v_a_4298_;
goto v___jp_4273_;
}
else
{
lean_dec_ref(v___y_4294_);
lean_dec_ref(v___y_4293_);
lean_dec_ref(v___y_4291_);
lean_dec_ref(v___y_4290_);
lean_dec_ref(v___y_4289_);
lean_dec_ref(v___y_4286_);
return v___x_4297_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConditional___boxed(lean_object* v_initialFmt_4390_, lean_object* v_stx_4391_, lean_object* v_a_4392_, lean_object* v_a_4393_){
_start:
{
lean_object* v_res_4394_; 
v_res_4394_ = l_Lean_Fmt_fmtConditional(v_initialFmt_4390_, v_stx_4391_, v_a_4392_, v_a_4393_);
lean_dec_ref(v_a_4392_);
return v_res_4394_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0(lean_object* v___x_4395_, lean_object* v_inst_4396_, lean_object* v_a_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_){
_start:
{
lean_object* v___x_4400_; 
v___x_4400_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v___x_4395_, v_a_4397_, v___y_4398_, v___y_4399_);
return v___x_4400_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___boxed(lean_object* v___x_4401_, lean_object* v_inst_4402_, lean_object* v_a_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_){
_start:
{
lean_object* v_res_4406_; 
v_res_4406_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0(v___x_4401_, v_inst_4402_, v_a_4403_, v___y_4404_, v___y_4405_);
lean_dec_ref(v___y_4404_);
return v_res_4406_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(size_t v_sz_4407_, size_t v_i_4408_, lean_object* v_bs_4409_, lean_object* v___y_4410_, lean_object* v___y_4411_){
_start:
{
uint8_t v___x_4412_; 
v___x_4412_ = lean_usize_dec_lt(v_i_4408_, v_sz_4407_);
if (v___x_4412_ == 0)
{
lean_object* v___x_4413_; 
v___x_4413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4413_, 0, v_bs_4409_);
lean_ctor_set(v___x_4413_, 1, v___y_4411_);
return v___x_4413_;
}
else
{
lean_object* v_v_4414_; size_t v_sz_4415_; size_t v___x_4416_; lean_object* v___x_4417_; 
v_v_4414_ = lean_array_uget_borrowed(v_bs_4409_, v_i_4408_);
v_sz_4415_ = lean_array_size(v_v_4414_);
v___x_4416_ = ((size_t)0ULL);
lean_inc(v_v_4414_);
v___x_4417_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_4415_, v___x_4416_, v_v_4414_, v___y_4410_, v___y_4411_);
if (lean_obj_tag(v___x_4417_) == 0)
{
lean_object* v_a_4418_; lean_object* v_a_4419_; lean_object* v___x_4420_; lean_object* v_bs_x27_4421_; size_t v___x_4422_; size_t v___x_4423_; lean_object* v___x_4424_; 
v_a_4418_ = lean_ctor_get(v___x_4417_, 0);
lean_inc(v_a_4418_);
v_a_4419_ = lean_ctor_get(v___x_4417_, 1);
lean_inc(v_a_4419_);
lean_dec_ref_known(v___x_4417_, 2);
v___x_4420_ = lean_unsigned_to_nat(0u);
v_bs_x27_4421_ = lean_array_uset(v_bs_4409_, v_i_4408_, v___x_4420_);
v___x_4422_ = ((size_t)1ULL);
v___x_4423_ = lean_usize_add(v_i_4408_, v___x_4422_);
v___x_4424_ = lean_array_uset(v_bs_x27_4421_, v_i_4408_, v_a_4418_);
v_i_4408_ = v___x_4423_;
v_bs_4409_ = v___x_4424_;
v___y_4411_ = v_a_4419_;
goto _start;
}
else
{
lean_dec_ref(v_bs_4409_);
return v___x_4417_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0___boxed(lean_object* v_sz_4426_, lean_object* v_i_4427_, lean_object* v_bs_4428_, lean_object* v___y_4429_, lean_object* v___y_4430_){
_start:
{
size_t v_sz_boxed_4431_; size_t v_i_boxed_4432_; lean_object* v_res_4433_; 
v_sz_boxed_4431_ = lean_unbox_usize(v_sz_4426_);
lean_dec(v_sz_4426_);
v_i_boxed_4432_ = lean_unbox_usize(v_i_4427_);
lean_dec(v_i_4427_);
v_res_4433_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(v_sz_boxed_4431_, v_i_boxed_4432_, v_bs_4428_, v___y_4429_, v___y_4430_);
lean_dec_ref(v___y_4429_);
return v_res_4433_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(size_t v_sz_4434_, size_t v_i_4435_, lean_object* v_bs_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_){
_start:
{
uint8_t v___x_4439_; 
v___x_4439_ = lean_usize_dec_lt(v_i_4435_, v_sz_4434_);
if (v___x_4439_ == 0)
{
lean_object* v___x_4440_; 
v___x_4440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4440_, 0, v_bs_4436_);
lean_ctor_set(v___x_4440_, 1, v___y_4438_);
return v___x_4440_;
}
else
{
lean_object* v_v_4441_; size_t v_sz_4442_; size_t v___x_4443_; lean_object* v___x_4444_; 
v_v_4441_ = lean_array_uget_borrowed(v_bs_4436_, v_i_4435_);
v_sz_4442_ = lean_array_size(v_v_4441_);
v___x_4443_ = ((size_t)0ULL);
lean_inc(v_v_4441_);
v___x_4444_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(v_sz_4442_, v___x_4443_, v_v_4441_, v___y_4437_, v___y_4438_);
if (lean_obj_tag(v___x_4444_) == 0)
{
lean_object* v_a_4445_; lean_object* v_a_4446_; lean_object* v___x_4447_; lean_object* v_bs_x27_4448_; size_t v___x_4449_; size_t v___x_4450_; lean_object* v___x_4451_; 
v_a_4445_ = lean_ctor_get(v___x_4444_, 0);
lean_inc(v_a_4445_);
v_a_4446_ = lean_ctor_get(v___x_4444_, 1);
lean_inc(v_a_4446_);
lean_dec_ref_known(v___x_4444_, 2);
v___x_4447_ = lean_unsigned_to_nat(0u);
v_bs_x27_4448_ = lean_array_uset(v_bs_4436_, v_i_4435_, v___x_4447_);
v___x_4449_ = ((size_t)1ULL);
v___x_4450_ = lean_usize_add(v_i_4435_, v___x_4449_);
v___x_4451_ = lean_array_uset(v_bs_x27_4448_, v_i_4435_, v_a_4445_);
v_i_4435_ = v___x_4450_;
v_bs_4436_ = v___x_4451_;
v___y_4438_ = v_a_4446_;
goto _start;
}
else
{
lean_dec_ref(v_bs_4436_);
return v___x_4444_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1___boxed(lean_object* v_sz_4453_, lean_object* v_i_4454_, lean_object* v_bs_4455_, lean_object* v___y_4456_, lean_object* v___y_4457_){
_start:
{
size_t v_sz_boxed_4458_; size_t v_i_boxed_4459_; lean_object* v_res_4460_; 
v_sz_boxed_4458_ = lean_unbox_usize(v_sz_4453_);
lean_dec(v_sz_4453_);
v_i_boxed_4459_ = lean_unbox_usize(v_i_4454_);
lean_dec(v_i_4454_);
v_res_4460_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(v_sz_boxed_4458_, v_i_boxed_4459_, v_bs_4455_, v___y_4456_, v___y_4457_);
lean_dec_ref(v___y_4456_);
return v_res_4460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderGroups(lean_object* v_bgs_4461_, lean_object* v_a_4462_, lean_object* v_a_4463_){
_start:
{
size_t v_sz_4464_; size_t v___x_4465_; lean_object* v___x_4466_; 
v_sz_4464_ = lean_array_size(v_bgs_4461_);
v___x_4465_ = ((size_t)0ULL);
v___x_4466_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(v_sz_4464_, v___x_4465_, v_bgs_4461_, v_a_4462_, v_a_4463_);
return v___x_4466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderGroups___boxed(lean_object* v_bgs_4467_, lean_object* v_a_4468_, lean_object* v_a_4469_){
_start:
{
lean_object* v_res_4470_; 
v_res_4470_ = l_Lean_Fmt_fmtBinderGroups(v_bgs_4467_, v_a_4468_, v_a_4469_);
lean_dec_ref(v_a_4468_);
return v_res_4470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithBinderPred(lean_object* v_lhs_4471_, lean_object* v_rhs_4472_, lean_object* v_a_4473_, lean_object* v_a_4474_){
_start:
{
lean_object* v___x_4475_; 
v___x_4475_ = l_Lean_Fmt_fmt(v_lhs_4471_, v_a_4473_, v_a_4474_);
if (lean_obj_tag(v___x_4475_) == 0)
{
lean_object* v_a_4476_; lean_object* v_a_4477_; lean_object* v___x_4478_; 
v_a_4476_ = lean_ctor_get(v___x_4475_, 0);
lean_inc(v_a_4476_);
v_a_4477_ = lean_ctor_get(v___x_4475_, 1);
lean_inc(v_a_4477_);
lean_dec_ref_known(v___x_4475_, 2);
v___x_4478_ = l_Lean_Fmt_fmt(v_rhs_4472_, v_a_4473_, v_a_4477_);
if (lean_obj_tag(v___x_4478_) == 0)
{
lean_object* v_a_4479_; lean_object* v_a_4480_; lean_object* v___x_4482_; uint8_t v_isShared_4483_; uint8_t v_isSharedCheck_4494_; 
v_a_4479_ = lean_ctor_get(v___x_4478_, 0);
v_a_4480_ = lean_ctor_get(v___x_4478_, 1);
v_isSharedCheck_4494_ = !lean_is_exclusive(v___x_4478_);
if (v_isSharedCheck_4494_ == 0)
{
v___x_4482_ = v___x_4478_;
v_isShared_4483_ = v_isSharedCheck_4494_;
goto v_resetjp_4481_;
}
else
{
lean_inc(v_a_4480_);
lean_inc(v_a_4479_);
lean_dec(v___x_4478_);
v___x_4482_ = lean_box(0);
v_isShared_4483_ = v_isSharedCheck_4494_;
goto v_resetjp_4481_;
}
v_resetjp_4481_:
{
lean_object* v___x_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; lean_object* v___x_4487_; uint8_t v___x_4488_; lean_object* v___x_4489_; lean_object* v___x_4490_; lean_object* v___x_4492_; 
v___x_4484_ = lean_unsigned_to_nat(2u);
v___x_4485_ = lean_mk_empty_array_with_capacity(v___x_4484_);
v___x_4486_ = lean_array_push(v___x_4485_, v_a_4476_);
v___x_4487_ = lean_array_push(v___x_4486_, v_a_4479_);
v___x_4488_ = 1;
v___x_4489_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_4487_, v___x_4488_);
lean_dec_ref(v___x_4487_);
v___x_4490_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4489_);
if (v_isShared_4483_ == 0)
{
lean_ctor_set(v___x_4482_, 0, v___x_4490_);
v___x_4492_ = v___x_4482_;
goto v_reusejp_4491_;
}
else
{
lean_object* v_reuseFailAlloc_4493_; 
v_reuseFailAlloc_4493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4493_, 0, v___x_4490_);
lean_ctor_set(v_reuseFailAlloc_4493_, 1, v_a_4480_);
v___x_4492_ = v_reuseFailAlloc_4493_;
goto v_reusejp_4491_;
}
v_reusejp_4491_:
{
return v___x_4492_;
}
}
}
else
{
lean_dec(v_a_4476_);
return v___x_4478_;
}
}
else
{
lean_dec(v_rhs_4472_);
return v___x_4475_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithBinderPred___boxed(lean_object* v_lhs_4495_, lean_object* v_rhs_4496_, lean_object* v_a_4497_, lean_object* v_a_4498_){
_start:
{
lean_object* v_res_4499_; 
v_res_4499_ = l_Lean_Fmt_fmtWithBinderPred(v_lhs_4495_, v_rhs_4496_, v_a_4497_, v_a_4498_);
lean_dec_ref(v_a_4497_);
return v_res_4499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifierHead(lean_object* v_head_4500_, lean_object* v_a_4501_, lean_object* v_a_4502_){
_start:
{
lean_object* v_quantifier_4503_; lean_object* v_binders_4504_; lean_object* v_typeAscriptionTk_x3f_4505_; lean_object* v_type_x3f_4506_; lean_object* v_commaTk_4507_; lean_object* v___x_4509_; uint8_t v_isShared_4510_; uint8_t v_isSharedCheck_4620_; 
v_quantifier_4503_ = lean_ctor_get(v_head_4500_, 0);
v_binders_4504_ = lean_ctor_get(v_head_4500_, 1);
v_typeAscriptionTk_x3f_4505_ = lean_ctor_get(v_head_4500_, 2);
v_type_x3f_4506_ = lean_ctor_get(v_head_4500_, 3);
v_commaTk_4507_ = lean_ctor_get(v_head_4500_, 4);
v_isSharedCheck_4620_ = !lean_is_exclusive(v_head_4500_);
if (v_isSharedCheck_4620_ == 0)
{
v___x_4509_ = v_head_4500_;
v_isShared_4510_ = v_isSharedCheck_4620_;
goto v_resetjp_4508_;
}
else
{
lean_inc(v_commaTk_4507_);
lean_inc(v_type_x3f_4506_);
lean_inc(v_typeAscriptionTk_x3f_4505_);
lean_inc(v_binders_4504_);
lean_inc(v_quantifier_4503_);
lean_dec(v_head_4500_);
v___x_4509_ = lean_box(0);
v_isShared_4510_ = v_isSharedCheck_4620_;
goto v_resetjp_4508_;
}
v_resetjp_4508_:
{
lean_object* v___x_4511_; 
v___x_4511_ = l_Lean_Fmt_fmt(v_quantifier_4503_, v_a_4501_, v_a_4502_);
if (lean_obj_tag(v___x_4511_) == 0)
{
lean_object* v_a_4512_; lean_object* v_a_4513_; lean_object* v___y_4515_; lean_object* v___y_4516_; lean_object* v___y_4517_; lean_object* v___y_4518_; lean_object* v___y_4519_; lean_object* v___y_4543_; lean_object* v___y_4544_; lean_object* v___y_4545_; lean_object* v___y_4546_; lean_object* v_binderGroups_4562_; lean_object* v___y_4563_; lean_object* v___y_4564_; 
v_a_4512_ = lean_ctor_get(v___x_4511_, 0);
lean_inc(v_a_4512_);
v_a_4513_ = lean_ctor_get(v___x_4511_, 1);
lean_inc(v_a_4513_);
lean_dec_ref_known(v___x_4511_, 2);
if (lean_obj_tag(v_binders_4504_) == 0)
{
lean_object* v_group_4579_; lean_object* v___x_4580_; 
v_group_4579_ = lean_ctor_get(v_binders_4504_, 0);
lean_inc_ref(v_group_4579_);
lean_dec_ref_known(v_binders_4504_, 1);
v___x_4580_ = l_Lean_Fmt_fmtBinderGroups(v_group_4579_, v_a_4501_, v_a_4513_);
if (lean_obj_tag(v___x_4580_) == 0)
{
lean_object* v_a_4581_; lean_object* v_a_4582_; 
v_a_4581_ = lean_ctor_get(v___x_4580_, 0);
lean_inc(v_a_4581_);
v_a_4582_ = lean_ctor_get(v___x_4580_, 1);
lean_inc(v_a_4582_);
lean_dec_ref_known(v___x_4580_, 2);
v_binderGroups_4562_ = v_a_4581_;
v___y_4563_ = v_a_4501_;
v___y_4564_ = v_a_4582_;
goto v___jp_4561_;
}
else
{
lean_object* v_a_4583_; lean_object* v_a_4584_; lean_object* v___x_4586_; uint8_t v_isShared_4587_; uint8_t v_isSharedCheck_4591_; 
lean_dec(v_a_4512_);
lean_del_object(v___x_4509_);
lean_dec(v_commaTk_4507_);
lean_dec(v_type_x3f_4506_);
lean_dec(v_typeAscriptionTk_x3f_4505_);
v_a_4583_ = lean_ctor_get(v___x_4580_, 0);
v_a_4584_ = lean_ctor_get(v___x_4580_, 1);
v_isSharedCheck_4591_ = !lean_is_exclusive(v___x_4580_);
if (v_isSharedCheck_4591_ == 0)
{
v___x_4586_ = v___x_4580_;
v_isShared_4587_ = v_isSharedCheck_4591_;
goto v_resetjp_4585_;
}
else
{
lean_inc(v_a_4584_);
lean_inc(v_a_4583_);
lean_dec(v___x_4580_);
v___x_4586_ = lean_box(0);
v_isShared_4587_ = v_isSharedCheck_4591_;
goto v_resetjp_4585_;
}
v_resetjp_4585_:
{
lean_object* v___x_4589_; 
if (v_isShared_4587_ == 0)
{
v___x_4589_ = v___x_4586_;
goto v_reusejp_4588_;
}
else
{
lean_object* v_reuseFailAlloc_4590_; 
v_reuseFailAlloc_4590_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4590_, 0, v_a_4583_);
lean_ctor_set(v_reuseFailAlloc_4590_, 1, v_a_4584_);
v___x_4589_ = v_reuseFailAlloc_4590_;
goto v_reusejp_4588_;
}
v_reusejp_4588_:
{
return v___x_4589_;
}
}
}
}
else
{
lean_object* v_lhs_4592_; lean_object* v_rhs_4593_; lean_object* v___x_4594_; 
v_lhs_4592_ = lean_ctor_get(v_binders_4504_, 0);
lean_inc(v_lhs_4592_);
v_rhs_4593_ = lean_ctor_get(v_binders_4504_, 1);
lean_inc(v_rhs_4593_);
lean_dec_ref_known(v_binders_4504_, 2);
v___x_4594_ = l_Lean_Fmt_fmtWithBinderPred(v_lhs_4592_, v_rhs_4593_, v_a_4501_, v_a_4513_);
if (lean_obj_tag(v___x_4594_) == 0)
{
lean_object* v_a_4595_; lean_object* v_a_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; lean_object* v___x_4601_; 
v_a_4595_ = lean_ctor_get(v___x_4594_, 0);
lean_inc(v_a_4595_);
v_a_4596_ = lean_ctor_get(v___x_4594_, 1);
lean_inc(v_a_4596_);
lean_dec_ref_known(v___x_4594_, 2);
v___x_4597_ = lean_unsigned_to_nat(1u);
v___x_4598_ = lean_mk_empty_array_with_capacity(v___x_4597_);
lean_inc_ref_n(v___x_4598_, 2);
v___x_4599_ = lean_array_push(v___x_4598_, v_a_4595_);
v___x_4600_ = lean_array_push(v___x_4598_, v___x_4599_);
v___x_4601_ = lean_array_push(v___x_4598_, v___x_4600_);
v_binderGroups_4562_ = v___x_4601_;
v___y_4563_ = v_a_4501_;
v___y_4564_ = v_a_4596_;
goto v___jp_4561_;
}
else
{
lean_object* v_a_4602_; lean_object* v_a_4603_; lean_object* v___x_4605_; uint8_t v_isShared_4606_; uint8_t v_isSharedCheck_4610_; 
lean_dec(v_a_4512_);
lean_del_object(v___x_4509_);
lean_dec(v_commaTk_4507_);
lean_dec(v_type_x3f_4506_);
lean_dec(v_typeAscriptionTk_x3f_4505_);
v_a_4602_ = lean_ctor_get(v___x_4594_, 0);
v_a_4603_ = lean_ctor_get(v___x_4594_, 1);
v_isSharedCheck_4610_ = !lean_is_exclusive(v___x_4594_);
if (v_isSharedCheck_4610_ == 0)
{
v___x_4605_ = v___x_4594_;
v_isShared_4606_ = v_isSharedCheck_4610_;
goto v_resetjp_4604_;
}
else
{
lean_inc(v_a_4603_);
lean_inc(v_a_4602_);
lean_dec(v___x_4594_);
v___x_4605_ = lean_box(0);
v_isShared_4606_ = v_isSharedCheck_4610_;
goto v_resetjp_4604_;
}
v_resetjp_4604_:
{
lean_object* v___x_4608_; 
if (v_isShared_4606_ == 0)
{
v___x_4608_ = v___x_4605_;
goto v_reusejp_4607_;
}
else
{
lean_object* v_reuseFailAlloc_4609_; 
v_reuseFailAlloc_4609_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4609_, 0, v_a_4602_);
lean_ctor_set(v_reuseFailAlloc_4609_, 1, v_a_4603_);
v___x_4608_ = v_reuseFailAlloc_4609_;
goto v_reusejp_4607_;
}
v_reusejp_4607_:
{
return v___x_4608_;
}
}
}
}
v___jp_4514_:
{
lean_object* v___x_4520_; 
v___x_4520_ = l_Lean_Fmt_fmt(v_commaTk_4507_, v___y_4518_, v___y_4515_);
if (lean_obj_tag(v___x_4520_) == 0)
{
lean_object* v_a_4521_; lean_object* v_a_4522_; lean_object* v___x_4524_; uint8_t v_isShared_4525_; uint8_t v_isSharedCheck_4532_; 
v_a_4521_ = lean_ctor_get(v___x_4520_, 0);
v_a_4522_ = lean_ctor_get(v___x_4520_, 1);
v_isSharedCheck_4532_ = !lean_is_exclusive(v___x_4520_);
if (v_isSharedCheck_4532_ == 0)
{
v___x_4524_ = v___x_4520_;
v_isShared_4525_ = v_isSharedCheck_4532_;
goto v_resetjp_4523_;
}
else
{
lean_inc(v_a_4522_);
lean_inc(v_a_4521_);
lean_dec(v___x_4520_);
v___x_4524_ = lean_box(0);
v_isShared_4525_ = v_isSharedCheck_4532_;
goto v_resetjp_4523_;
}
v_resetjp_4523_:
{
lean_object* v___x_4527_; 
if (v_isShared_4510_ == 0)
{
lean_ctor_set(v___x_4509_, 4, v_a_4521_);
lean_ctor_set(v___x_4509_, 3, v___y_4519_);
lean_ctor_set(v___x_4509_, 2, v___y_4516_);
lean_ctor_set(v___x_4509_, 1, v___y_4517_);
lean_ctor_set(v___x_4509_, 0, v_a_4512_);
v___x_4527_ = v___x_4509_;
goto v_reusejp_4526_;
}
else
{
lean_object* v_reuseFailAlloc_4531_; 
v_reuseFailAlloc_4531_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4531_, 0, v_a_4512_);
lean_ctor_set(v_reuseFailAlloc_4531_, 1, v___y_4517_);
lean_ctor_set(v_reuseFailAlloc_4531_, 2, v___y_4516_);
lean_ctor_set(v_reuseFailAlloc_4531_, 3, v___y_4519_);
lean_ctor_set(v_reuseFailAlloc_4531_, 4, v_a_4521_);
v___x_4527_ = v_reuseFailAlloc_4531_;
goto v_reusejp_4526_;
}
v_reusejp_4526_:
{
lean_object* v___x_4529_; 
if (v_isShared_4525_ == 0)
{
lean_ctor_set(v___x_4524_, 0, v___x_4527_);
v___x_4529_ = v___x_4524_;
goto v_reusejp_4528_;
}
else
{
lean_object* v_reuseFailAlloc_4530_; 
v_reuseFailAlloc_4530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4530_, 0, v___x_4527_);
lean_ctor_set(v_reuseFailAlloc_4530_, 1, v_a_4522_);
v___x_4529_ = v_reuseFailAlloc_4530_;
goto v_reusejp_4528_;
}
v_reusejp_4528_:
{
return v___x_4529_;
}
}
}
}
else
{
lean_object* v_a_4533_; lean_object* v_a_4534_; lean_object* v___x_4536_; uint8_t v_isShared_4537_; uint8_t v_isSharedCheck_4541_; 
lean_dec_ref(v___y_4519_);
lean_dec_ref(v___y_4517_);
lean_dec_ref(v___y_4516_);
lean_dec(v_a_4512_);
lean_del_object(v___x_4509_);
v_a_4533_ = lean_ctor_get(v___x_4520_, 0);
v_a_4534_ = lean_ctor_get(v___x_4520_, 1);
v_isSharedCheck_4541_ = !lean_is_exclusive(v___x_4520_);
if (v_isSharedCheck_4541_ == 0)
{
v___x_4536_ = v___x_4520_;
v_isShared_4537_ = v_isSharedCheck_4541_;
goto v_resetjp_4535_;
}
else
{
lean_inc(v_a_4534_);
lean_inc(v_a_4533_);
lean_dec(v___x_4520_);
v___x_4536_ = lean_box(0);
v_isShared_4537_ = v_isSharedCheck_4541_;
goto v_resetjp_4535_;
}
v_resetjp_4535_:
{
lean_object* v___x_4539_; 
if (v_isShared_4537_ == 0)
{
v___x_4539_ = v___x_4536_;
goto v_reusejp_4538_;
}
else
{
lean_object* v_reuseFailAlloc_4540_; 
v_reuseFailAlloc_4540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4540_, 0, v_a_4533_);
lean_ctor_set(v_reuseFailAlloc_4540_, 1, v_a_4534_);
v___x_4539_ = v_reuseFailAlloc_4540_;
goto v_reusejp_4538_;
}
v_reusejp_4538_:
{
return v___x_4539_;
}
}
}
}
v___jp_4542_:
{
if (lean_obj_tag(v_type_x3f_4506_) == 0)
{
lean_object* v___x_4547_; 
v___x_4547_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4515_ = v___y_4545_;
v___y_4516_ = v___y_4546_;
v___y_4517_ = v___y_4543_;
v___y_4518_ = v___y_4544_;
v___y_4519_ = v___x_4547_;
goto v___jp_4514_;
}
else
{
lean_object* v_val_4548_; lean_object* v___x_4549_; 
v_val_4548_ = lean_ctor_get(v_type_x3f_4506_, 0);
lean_inc(v_val_4548_);
lean_dec_ref_known(v_type_x3f_4506_, 1);
v___x_4549_ = l_Lean_Fmt_fmt(v_val_4548_, v___y_4544_, v___y_4545_);
if (lean_obj_tag(v___x_4549_) == 0)
{
lean_object* v_a_4550_; lean_object* v_a_4551_; 
v_a_4550_ = lean_ctor_get(v___x_4549_, 0);
lean_inc(v_a_4550_);
v_a_4551_ = lean_ctor_get(v___x_4549_, 1);
lean_inc(v_a_4551_);
lean_dec_ref_known(v___x_4549_, 2);
v___y_4515_ = v_a_4551_;
v___y_4516_ = v___y_4546_;
v___y_4517_ = v___y_4543_;
v___y_4518_ = v___y_4544_;
v___y_4519_ = v_a_4550_;
goto v___jp_4514_;
}
else
{
lean_object* v_a_4552_; lean_object* v_a_4553_; lean_object* v___x_4555_; uint8_t v_isShared_4556_; uint8_t v_isSharedCheck_4560_; 
lean_dec_ref(v___y_4546_);
lean_dec_ref(v___y_4543_);
lean_dec(v_a_4512_);
lean_del_object(v___x_4509_);
lean_dec(v_commaTk_4507_);
v_a_4552_ = lean_ctor_get(v___x_4549_, 0);
v_a_4553_ = lean_ctor_get(v___x_4549_, 1);
v_isSharedCheck_4560_ = !lean_is_exclusive(v___x_4549_);
if (v_isSharedCheck_4560_ == 0)
{
v___x_4555_ = v___x_4549_;
v_isShared_4556_ = v_isSharedCheck_4560_;
goto v_resetjp_4554_;
}
else
{
lean_inc(v_a_4553_);
lean_inc(v_a_4552_);
lean_dec(v___x_4549_);
v___x_4555_ = lean_box(0);
v_isShared_4556_ = v_isSharedCheck_4560_;
goto v_resetjp_4554_;
}
v_resetjp_4554_:
{
lean_object* v___x_4558_; 
if (v_isShared_4556_ == 0)
{
v___x_4558_ = v___x_4555_;
goto v_reusejp_4557_;
}
else
{
lean_object* v_reuseFailAlloc_4559_; 
v_reuseFailAlloc_4559_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4559_, 0, v_a_4552_);
lean_ctor_set(v_reuseFailAlloc_4559_, 1, v_a_4553_);
v___x_4558_ = v_reuseFailAlloc_4559_;
goto v_reusejp_4557_;
}
v_reusejp_4557_:
{
return v___x_4558_;
}
}
}
}
}
v___jp_4561_:
{
if (lean_obj_tag(v_typeAscriptionTk_x3f_4505_) == 0)
{
lean_object* v___x_4565_; 
v___x_4565_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4543_ = v_binderGroups_4562_;
v___y_4544_ = v___y_4563_;
v___y_4545_ = v___y_4564_;
v___y_4546_ = v___x_4565_;
goto v___jp_4542_;
}
else
{
lean_object* v_val_4566_; lean_object* v___x_4567_; 
v_val_4566_ = lean_ctor_get(v_typeAscriptionTk_x3f_4505_, 0);
lean_inc(v_val_4566_);
lean_dec_ref_known(v_typeAscriptionTk_x3f_4505_, 1);
v___x_4567_ = l_Lean_Fmt_fmt(v_val_4566_, v___y_4563_, v___y_4564_);
if (lean_obj_tag(v___x_4567_) == 0)
{
lean_object* v_a_4568_; lean_object* v_a_4569_; 
v_a_4568_ = lean_ctor_get(v___x_4567_, 0);
lean_inc(v_a_4568_);
v_a_4569_ = lean_ctor_get(v___x_4567_, 1);
lean_inc(v_a_4569_);
lean_dec_ref_known(v___x_4567_, 2);
v___y_4543_ = v_binderGroups_4562_;
v___y_4544_ = v___y_4563_;
v___y_4545_ = v_a_4569_;
v___y_4546_ = v_a_4568_;
goto v___jp_4542_;
}
else
{
lean_object* v_a_4570_; lean_object* v_a_4571_; lean_object* v___x_4573_; uint8_t v_isShared_4574_; uint8_t v_isSharedCheck_4578_; 
lean_dec_ref(v_binderGroups_4562_);
lean_dec(v_a_4512_);
lean_del_object(v___x_4509_);
lean_dec(v_commaTk_4507_);
lean_dec(v_type_x3f_4506_);
v_a_4570_ = lean_ctor_get(v___x_4567_, 0);
v_a_4571_ = lean_ctor_get(v___x_4567_, 1);
v_isSharedCheck_4578_ = !lean_is_exclusive(v___x_4567_);
if (v_isSharedCheck_4578_ == 0)
{
v___x_4573_ = v___x_4567_;
v_isShared_4574_ = v_isSharedCheck_4578_;
goto v_resetjp_4572_;
}
else
{
lean_inc(v_a_4571_);
lean_inc(v_a_4570_);
lean_dec(v___x_4567_);
v___x_4573_ = lean_box(0);
v_isShared_4574_ = v_isSharedCheck_4578_;
goto v_resetjp_4572_;
}
v_resetjp_4572_:
{
lean_object* v___x_4576_; 
if (v_isShared_4574_ == 0)
{
v___x_4576_ = v___x_4573_;
goto v_reusejp_4575_;
}
else
{
lean_object* v_reuseFailAlloc_4577_; 
v_reuseFailAlloc_4577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4577_, 0, v_a_4570_);
lean_ctor_set(v_reuseFailAlloc_4577_, 1, v_a_4571_);
v___x_4576_ = v_reuseFailAlloc_4577_;
goto v_reusejp_4575_;
}
v_reusejp_4575_:
{
return v___x_4576_;
}
}
}
}
}
}
else
{
lean_object* v_a_4611_; lean_object* v_a_4612_; lean_object* v___x_4614_; uint8_t v_isShared_4615_; uint8_t v_isSharedCheck_4619_; 
lean_del_object(v___x_4509_);
lean_dec(v_commaTk_4507_);
lean_dec(v_type_x3f_4506_);
lean_dec(v_typeAscriptionTk_x3f_4505_);
lean_dec_ref(v_binders_4504_);
v_a_4611_ = lean_ctor_get(v___x_4511_, 0);
v_a_4612_ = lean_ctor_get(v___x_4511_, 1);
v_isSharedCheck_4619_ = !lean_is_exclusive(v___x_4511_);
if (v_isSharedCheck_4619_ == 0)
{
v___x_4614_ = v___x_4511_;
v_isShared_4615_ = v_isSharedCheck_4619_;
goto v_resetjp_4613_;
}
else
{
lean_inc(v_a_4612_);
lean_inc(v_a_4611_);
lean_dec(v___x_4511_);
v___x_4614_ = lean_box(0);
v_isShared_4615_ = v_isSharedCheck_4619_;
goto v_resetjp_4613_;
}
v_resetjp_4613_:
{
lean_object* v___x_4617_; 
if (v_isShared_4615_ == 0)
{
v___x_4617_ = v___x_4614_;
goto v_reusejp_4616_;
}
else
{
lean_object* v_reuseFailAlloc_4618_; 
v_reuseFailAlloc_4618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4618_, 0, v_a_4611_);
lean_ctor_set(v_reuseFailAlloc_4618_, 1, v_a_4612_);
v___x_4617_ = v_reuseFailAlloc_4618_;
goto v_reusejp_4616_;
}
v_reusejp_4616_:
{
return v___x_4617_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifierHead___boxed(lean_object* v_head_4621_, lean_object* v_a_4622_, lean_object* v_a_4623_){
_start:
{
lean_object* v_res_4624_; 
v_res_4624_ = l_Lean_Fmt_fmtQuantifierHead(v_head_4621_, v_a_4622_, v_a_4623_);
lean_dec_ref(v_a_4622_);
return v_res_4624_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(size_t v_sz_4625_, size_t v_i_4626_, lean_object* v_bs_4627_, lean_object* v___y_4628_, lean_object* v___y_4629_){
_start:
{
uint8_t v___x_4630_; 
v___x_4630_ = lean_usize_dec_lt(v_i_4626_, v_sz_4625_);
if (v___x_4630_ == 0)
{
lean_object* v___x_4631_; 
v___x_4631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4631_, 0, v_bs_4627_);
lean_ctor_set(v___x_4631_, 1, v___y_4629_);
return v___x_4631_;
}
else
{
lean_object* v_v_4632_; lean_object* v___x_4633_; 
v_v_4632_ = lean_array_uget_borrowed(v_bs_4627_, v_i_4626_);
lean_inc(v_v_4632_);
v___x_4633_ = l_Lean_Fmt_fmtQuantifierHead(v_v_4632_, v___y_4628_, v___y_4629_);
if (lean_obj_tag(v___x_4633_) == 0)
{
lean_object* v_a_4634_; lean_object* v_a_4635_; lean_object* v___x_4636_; lean_object* v_bs_x27_4637_; size_t v___x_4638_; size_t v___x_4639_; lean_object* v___x_4640_; 
v_a_4634_ = lean_ctor_get(v___x_4633_, 0);
lean_inc(v_a_4634_);
v_a_4635_ = lean_ctor_get(v___x_4633_, 1);
lean_inc(v_a_4635_);
lean_dec_ref_known(v___x_4633_, 2);
v___x_4636_ = lean_unsigned_to_nat(0u);
v_bs_x27_4637_ = lean_array_uset(v_bs_4627_, v_i_4626_, v___x_4636_);
v___x_4638_ = ((size_t)1ULL);
v___x_4639_ = lean_usize_add(v_i_4626_, v___x_4638_);
v___x_4640_ = lean_array_uset(v_bs_x27_4637_, v_i_4626_, v_a_4634_);
v_i_4626_ = v___x_4639_;
v_bs_4627_ = v___x_4640_;
v___y_4629_ = v_a_4635_;
goto _start;
}
else
{
lean_object* v_a_4642_; lean_object* v_a_4643_; lean_object* v___x_4645_; uint8_t v_isShared_4646_; uint8_t v_isSharedCheck_4650_; 
lean_dec_ref(v_bs_4627_);
v_a_4642_ = lean_ctor_get(v___x_4633_, 0);
v_a_4643_ = lean_ctor_get(v___x_4633_, 1);
v_isSharedCheck_4650_ = !lean_is_exclusive(v___x_4633_);
if (v_isSharedCheck_4650_ == 0)
{
v___x_4645_ = v___x_4633_;
v_isShared_4646_ = v_isSharedCheck_4650_;
goto v_resetjp_4644_;
}
else
{
lean_inc(v_a_4643_);
lean_inc(v_a_4642_);
lean_dec(v___x_4633_);
v___x_4645_ = lean_box(0);
v_isShared_4646_ = v_isSharedCheck_4650_;
goto v_resetjp_4644_;
}
v_resetjp_4644_:
{
lean_object* v___x_4648_; 
if (v_isShared_4646_ == 0)
{
v___x_4648_ = v___x_4645_;
goto v_reusejp_4647_;
}
else
{
lean_object* v_reuseFailAlloc_4649_; 
v_reuseFailAlloc_4649_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4649_, 0, v_a_4642_);
lean_ctor_set(v_reuseFailAlloc_4649_, 1, v_a_4643_);
v___x_4648_ = v_reuseFailAlloc_4649_;
goto v_reusejp_4647_;
}
v_reusejp_4647_:
{
return v___x_4648_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0___boxed(lean_object* v_sz_4651_, lean_object* v_i_4652_, lean_object* v_bs_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_){
_start:
{
size_t v_sz_boxed_4656_; size_t v_i_boxed_4657_; lean_object* v_res_4658_; 
v_sz_boxed_4656_ = lean_unbox_usize(v_sz_4651_);
lean_dec(v_sz_4651_);
v_i_boxed_4657_ = lean_unbox_usize(v_i_4652_);
lean_dec(v_i_4652_);
v_res_4658_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(v_sz_boxed_4656_, v_i_boxed_4657_, v_bs_4653_, v___y_4654_, v___y_4655_);
lean_dec_ref(v___y_4654_);
return v_res_4658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifier(lean_object* v_deconstructQuantifier_x3f_4659_, lean_object* v_stx_4660_, lean_object* v_a_4661_, lean_object* v_a_4662_){
_start:
{
lean_object* v_env_4663_; lean_object* v___x_4664_; lean_object* v_quantifiers_4665_; lean_object* v_body_4666_; lean_object* v___x_4668_; uint8_t v_isShared_4669_; uint8_t v_isSharedCheck_4702_; 
v_env_4663_ = lean_ctor_get(v_a_4661_, 0);
lean_inc_ref(v_env_4663_);
v___x_4664_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(v_env_4663_, v_deconstructQuantifier_x3f_4659_, v_stx_4660_);
v_quantifiers_4665_ = lean_ctor_get(v___x_4664_, 0);
v_body_4666_ = lean_ctor_get(v___x_4664_, 1);
v_isSharedCheck_4702_ = !lean_is_exclusive(v___x_4664_);
if (v_isSharedCheck_4702_ == 0)
{
v___x_4668_ = v___x_4664_;
v_isShared_4669_ = v_isSharedCheck_4702_;
goto v_resetjp_4667_;
}
else
{
lean_inc(v_body_4666_);
lean_inc(v_quantifiers_4665_);
lean_dec(v___x_4664_);
v___x_4668_ = lean_box(0);
v_isShared_4669_ = v_isSharedCheck_4702_;
goto v_resetjp_4667_;
}
v_resetjp_4667_:
{
lean_object* v___x_4670_; lean_object* v___x_4671_; uint8_t v___x_4672_; 
v___x_4670_ = lean_array_get_size(v_quantifiers_4665_);
v___x_4671_ = lean_unsigned_to_nat(0u);
v___x_4672_ = lean_nat_dec_eq(v___x_4670_, v___x_4671_);
if (v___x_4672_ == 0)
{
size_t v_sz_4673_; size_t v___x_4674_; lean_object* v___x_4675_; 
lean_del_object(v___x_4668_);
v_sz_4673_ = lean_array_size(v_quantifiers_4665_);
v___x_4674_ = ((size_t)0ULL);
v___x_4675_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(v_sz_4673_, v___x_4674_, v_quantifiers_4665_, v_a_4661_, v_a_4662_);
if (lean_obj_tag(v___x_4675_) == 0)
{
lean_object* v_a_4676_; lean_object* v_a_4677_; lean_object* v___x_4678_; 
v_a_4676_ = lean_ctor_get(v___x_4675_, 0);
lean_inc(v_a_4676_);
v_a_4677_ = lean_ctor_get(v___x_4675_, 1);
lean_inc(v_a_4677_);
lean_dec_ref_known(v___x_4675_, 2);
v___x_4678_ = l_Lean_Fmt_fmt(v_body_4666_, v_a_4661_, v_a_4677_);
if (lean_obj_tag(v___x_4678_) == 0)
{
lean_object* v_a_4679_; lean_object* v_a_4680_; lean_object* v___x_4682_; uint8_t v_isShared_4683_; uint8_t v_isSharedCheck_4688_; 
v_a_4679_ = lean_ctor_get(v___x_4678_, 0);
v_a_4680_ = lean_ctor_get(v___x_4678_, 1);
v_isSharedCheck_4688_ = !lean_is_exclusive(v___x_4678_);
if (v_isSharedCheck_4688_ == 0)
{
v___x_4682_ = v___x_4678_;
v_isShared_4683_ = v_isSharedCheck_4688_;
goto v_resetjp_4681_;
}
else
{
lean_inc(v_a_4680_);
lean_inc(v_a_4679_);
lean_dec(v___x_4678_);
v___x_4682_ = lean_box(0);
v_isShared_4683_ = v_isSharedCheck_4688_;
goto v_resetjp_4681_;
}
v_resetjp_4681_:
{
lean_object* v___x_4684_; lean_object* v___x_4686_; 
v___x_4684_ = l_Lean_Fmt_Layouts_quantified(v_a_4676_, v_a_4679_);
if (v_isShared_4683_ == 0)
{
lean_ctor_set(v___x_4682_, 0, v___x_4684_);
v___x_4686_ = v___x_4682_;
goto v_reusejp_4685_;
}
else
{
lean_object* v_reuseFailAlloc_4687_; 
v_reuseFailAlloc_4687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4687_, 0, v___x_4684_);
lean_ctor_set(v_reuseFailAlloc_4687_, 1, v_a_4680_);
v___x_4686_ = v_reuseFailAlloc_4687_;
goto v_reusejp_4685_;
}
v_reusejp_4685_:
{
return v___x_4686_;
}
}
}
else
{
lean_dec(v_a_4676_);
return v___x_4678_;
}
}
else
{
lean_object* v_a_4689_; lean_object* v_a_4690_; lean_object* v___x_4692_; uint8_t v_isShared_4693_; uint8_t v_isSharedCheck_4697_; 
lean_dec(v_body_4666_);
v_a_4689_ = lean_ctor_get(v___x_4675_, 0);
v_a_4690_ = lean_ctor_get(v___x_4675_, 1);
v_isSharedCheck_4697_ = !lean_is_exclusive(v___x_4675_);
if (v_isSharedCheck_4697_ == 0)
{
v___x_4692_ = v___x_4675_;
v_isShared_4693_ = v_isSharedCheck_4697_;
goto v_resetjp_4691_;
}
else
{
lean_inc(v_a_4690_);
lean_inc(v_a_4689_);
lean_dec(v___x_4675_);
v___x_4692_ = lean_box(0);
v_isShared_4693_ = v_isSharedCheck_4697_;
goto v_resetjp_4691_;
}
v_resetjp_4691_:
{
lean_object* v___x_4695_; 
if (v_isShared_4693_ == 0)
{
v___x_4695_ = v___x_4692_;
goto v_reusejp_4694_;
}
else
{
lean_object* v_reuseFailAlloc_4696_; 
v_reuseFailAlloc_4696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4696_, 0, v_a_4689_);
lean_ctor_set(v_reuseFailAlloc_4696_, 1, v_a_4690_);
v___x_4695_ = v_reuseFailAlloc_4696_;
goto v_reusejp_4694_;
}
v_reusejp_4694_:
{
return v___x_4695_;
}
}
}
}
else
{
lean_object* v___x_4698_; lean_object* v___x_4700_; 
lean_dec(v_body_4666_);
lean_dec_ref(v_quantifiers_4665_);
v___x_4698_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_4669_ == 0)
{
lean_ctor_set_tag(v___x_4668_, 1);
lean_ctor_set(v___x_4668_, 1, v_a_4662_);
lean_ctor_set(v___x_4668_, 0, v___x_4698_);
v___x_4700_ = v___x_4668_;
goto v_reusejp_4699_;
}
else
{
lean_object* v_reuseFailAlloc_4701_; 
v_reuseFailAlloc_4701_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4701_, 0, v___x_4698_);
lean_ctor_set(v_reuseFailAlloc_4701_, 1, v_a_4662_);
v___x_4700_ = v_reuseFailAlloc_4701_;
goto v_reusejp_4699_;
}
v_reusejp_4699_:
{
return v___x_4700_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifier___boxed(lean_object* v_deconstructQuantifier_x3f_4703_, lean_object* v_stx_4704_, lean_object* v_a_4705_, lean_object* v_a_4706_){
_start:
{
lean_object* v_res_4707_; 
v_res_4707_ = l_Lean_Fmt_fmtQuantifier(v_deconstructQuantifier_x3f_4703_, v_stx_4704_, v_a_4705_, v_a_4706_);
lean_dec_ref(v_a_4705_);
return v_res_4707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAtomic(lean_object* v_a_4708_, lean_object* v_a_4709_, lean_object* v_a_4710_){
_start:
{
uint8_t v___x_4711_; lean_object* v___x_4712_; 
v___x_4711_ = 0;
v___x_4712_ = l_Lean_Fmt_fmtRaw(v___x_4711_, v_a_4708_, v_a_4709_, v_a_4710_);
return v___x_4712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object* v_a_4713_, lean_object* v_a_4714_, lean_object* v_a_4715_){
_start:
{
lean_object* v_res_4716_; 
v_res_4716_ = l_Lean_Fmt_fmtAtomic(v_a_4713_, v_a_4714_, v_a_4715_);
lean_dec_ref(v_a_4714_);
return v_res_4716_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(lean_object* v_ctx_4717_, lean_object* v_choiceStx_4718_){
_start:
{
uint8_t v___x_4719_; lean_object* v___x_4720_; 
v___x_4719_ = 0;
v___x_4720_ = l_Lean_Syntax_getRange_x3f(v_choiceStx_4718_, v___x_4719_);
if (lean_obj_tag(v___x_4720_) == 0)
{
lean_object* v___x_4721_; 
lean_dec_ref(v_ctx_4717_);
v___x_4721_ = lean_box(0);
return v___x_4721_;
}
else
{
lean_object* v_val_4722_; lean_object* v_resolveChoiceNode_4723_; lean_object* v___x_4724_; 
v_val_4722_ = lean_ctor_get(v___x_4720_, 0);
lean_inc(v_val_4722_);
lean_dec_ref_known(v___x_4720_, 1);
v_resolveChoiceNode_4723_ = lean_ctor_get(v_ctx_4717_, 2);
lean_inc_ref(v_resolveChoiceNode_4723_);
lean_dec_ref(v_ctx_4717_);
v___x_4724_ = lean_apply_1(v_resolveChoiceNode_4723_, v_val_4722_);
if (lean_obj_tag(v___x_4724_) == 0)
{
lean_object* v___x_4725_; 
v___x_4725_ = lean_box(0);
return v___x_4725_;
}
else
{
lean_object* v_val_4726_; lean_object* v___x_4728_; uint8_t v_isShared_4729_; uint8_t v_isSharedCheck_4744_; 
v_val_4726_ = lean_ctor_get(v___x_4724_, 0);
v_isSharedCheck_4744_ = !lean_is_exclusive(v___x_4724_);
if (v_isSharedCheck_4744_ == 0)
{
v___x_4728_ = v___x_4724_;
v_isShared_4729_ = v_isSharedCheck_4744_;
goto v_resetjp_4727_;
}
else
{
lean_inc(v_val_4726_);
lean_dec(v___x_4724_);
v___x_4728_ = lean_box(0);
v_isShared_4729_ = v_isSharedCheck_4744_;
goto v_resetjp_4727_;
}
v_resetjp_4727_:
{
lean_object* v_stx_4730_; lean_object* v_chosenAltIdx_4731_; lean_object* v___x_4732_; lean_object* v___x_4733_; uint8_t v___x_4734_; 
v_stx_4730_ = lean_ctor_get(v_val_4726_, 0);
lean_inc(v_stx_4730_);
v_chosenAltIdx_4731_ = lean_ctor_get(v_val_4726_, 1);
lean_inc(v_chosenAltIdx_4731_);
lean_dec(v_val_4726_);
v___x_4732_ = l_Lean_Syntax_getNumArgs(v_stx_4730_);
lean_dec(v_stx_4730_);
v___x_4733_ = l_Lean_Syntax_getNumArgs(v_choiceStx_4718_);
v___x_4734_ = lean_nat_dec_eq(v___x_4732_, v___x_4733_);
lean_dec(v___x_4733_);
lean_dec(v___x_4732_);
if (v___x_4734_ == 0)
{
lean_object* v___x_4735_; 
lean_dec(v_chosenAltIdx_4731_);
lean_del_object(v___x_4728_);
v___x_4735_ = lean_box(0);
return v___x_4735_;
}
else
{
lean_object* v___x_4736_; lean_object* v___x_4737_; uint8_t v___x_4738_; 
v___x_4736_ = l_Lean_Syntax_getArgs(v_choiceStx_4718_);
v___x_4737_ = lean_array_get_size(v___x_4736_);
v___x_4738_ = lean_nat_dec_lt(v_chosenAltIdx_4731_, v___x_4737_);
if (v___x_4738_ == 0)
{
lean_object* v___x_4739_; 
lean_dec_ref(v___x_4736_);
lean_dec(v_chosenAltIdx_4731_);
lean_del_object(v___x_4728_);
v___x_4739_ = lean_box(0);
return v___x_4739_;
}
else
{
lean_object* v___x_4740_; lean_object* v___x_4742_; 
v___x_4740_ = lean_array_fget(v___x_4736_, v_chosenAltIdx_4731_);
lean_dec(v_chosenAltIdx_4731_);
lean_dec_ref(v___x_4736_);
if (v_isShared_4729_ == 0)
{
lean_ctor_set(v___x_4728_, 0, v___x_4740_);
v___x_4742_ = v___x_4728_;
goto v_reusejp_4741_;
}
else
{
lean_object* v_reuseFailAlloc_4743_; 
v_reuseFailAlloc_4743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4743_, 0, v___x_4740_);
v___x_4742_ = v_reuseFailAlloc_4743_;
goto v_reusejp_4741_;
}
v_reusejp_4741_:
{
return v___x_4742_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f___boxed(lean_object* v_ctx_4745_, lean_object* v_choiceStx_4746_){
_start:
{
lean_object* v_res_4747_; 
v_res_4747_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(v_ctx_4745_, v_choiceStx_4746_);
lean_dec(v_choiceStx_4746_);
return v_res_4747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_resolveChoiceNodes(lean_object* v_ctx_4748_, lean_object* v_x_4749_){
_start:
{
if (lean_obj_tag(v_x_4749_) == 1)
{
lean_object* v_info_4750_; lean_object* v_kind_4751_; lean_object* v_args_4752_; lean_object* v___x_4753_; uint8_t v___x_4754_; 
v_info_4750_ = lean_ctor_get(v_x_4749_, 0);
lean_inc(v_info_4750_);
v_kind_4751_ = lean_ctor_get(v_x_4749_, 1);
lean_inc(v_kind_4751_);
v_args_4752_ = lean_ctor_get(v_x_4749_, 2);
lean_inc_ref(v_args_4752_);
v___x_4753_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_4754_ = lean_name_eq(v_kind_4751_, v___x_4753_);
if (v___x_4754_ == 0)
{
lean_object* v___x_4756_; uint8_t v_isShared_4757_; uint8_t v_isSharedCheck_4764_; 
v_isSharedCheck_4764_ = !lean_is_exclusive(v_x_4749_);
if (v_isSharedCheck_4764_ == 0)
{
lean_object* v_unused_4765_; lean_object* v_unused_4766_; lean_object* v_unused_4767_; 
v_unused_4765_ = lean_ctor_get(v_x_4749_, 2);
lean_dec(v_unused_4765_);
v_unused_4766_ = lean_ctor_get(v_x_4749_, 1);
lean_dec(v_unused_4766_);
v_unused_4767_ = lean_ctor_get(v_x_4749_, 0);
lean_dec(v_unused_4767_);
v___x_4756_ = v_x_4749_;
v_isShared_4757_ = v_isSharedCheck_4764_;
goto v_resetjp_4755_;
}
else
{
lean_dec(v_x_4749_);
v___x_4756_ = lean_box(0);
v_isShared_4757_ = v_isSharedCheck_4764_;
goto v_resetjp_4755_;
}
v_resetjp_4755_:
{
size_t v_sz_4758_; size_t v___x_4759_; lean_object* v___x_4760_; lean_object* v___x_4762_; 
v_sz_4758_ = lean_array_size(v_args_4752_);
v___x_4759_ = ((size_t)0ULL);
v___x_4760_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4748_, v_sz_4758_, v___x_4759_, v_args_4752_);
if (v_isShared_4757_ == 0)
{
lean_ctor_set(v___x_4756_, 2, v___x_4760_);
v___x_4762_ = v___x_4756_;
goto v_reusejp_4761_;
}
else
{
lean_object* v_reuseFailAlloc_4763_; 
v_reuseFailAlloc_4763_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4763_, 0, v_info_4750_);
lean_ctor_set(v_reuseFailAlloc_4763_, 1, v_kind_4751_);
lean_ctor_set(v_reuseFailAlloc_4763_, 2, v___x_4760_);
v___x_4762_ = v_reuseFailAlloc_4763_;
goto v_reusejp_4761_;
}
v_reusejp_4761_:
{
return v___x_4762_;
}
}
}
else
{
lean_object* v___x_4768_; lean_object* v___x_4770_; uint8_t v_isShared_4771_; uint8_t v_isSharedCheck_4780_; 
lean_inc_ref(v_ctx_4748_);
v___x_4768_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(v_ctx_4748_, v_x_4749_);
v_isSharedCheck_4780_ = !lean_is_exclusive(v_x_4749_);
if (v_isSharedCheck_4780_ == 0)
{
lean_object* v_unused_4781_; lean_object* v_unused_4782_; lean_object* v_unused_4783_; 
v_unused_4781_ = lean_ctor_get(v_x_4749_, 2);
lean_dec(v_unused_4781_);
v_unused_4782_ = lean_ctor_get(v_x_4749_, 1);
lean_dec(v_unused_4782_);
v_unused_4783_ = lean_ctor_get(v_x_4749_, 0);
lean_dec(v_unused_4783_);
v___x_4770_ = v_x_4749_;
v_isShared_4771_ = v_isSharedCheck_4780_;
goto v_resetjp_4769_;
}
else
{
lean_dec(v_x_4749_);
v___x_4770_ = lean_box(0);
v_isShared_4771_ = v_isSharedCheck_4780_;
goto v_resetjp_4769_;
}
v_resetjp_4769_:
{
if (lean_obj_tag(v___x_4768_) == 0)
{
size_t v_sz_4772_; size_t v___x_4773_; lean_object* v___x_4774_; lean_object* v___x_4776_; 
v_sz_4772_ = lean_array_size(v_args_4752_);
v___x_4773_ = ((size_t)0ULL);
v___x_4774_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4748_, v_sz_4772_, v___x_4773_, v_args_4752_);
if (v_isShared_4771_ == 0)
{
lean_ctor_set(v___x_4770_, 2, v___x_4774_);
v___x_4776_ = v___x_4770_;
goto v_reusejp_4775_;
}
else
{
lean_object* v_reuseFailAlloc_4777_; 
v_reuseFailAlloc_4777_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4777_, 0, v_info_4750_);
lean_ctor_set(v_reuseFailAlloc_4777_, 1, v_kind_4751_);
lean_ctor_set(v_reuseFailAlloc_4777_, 2, v___x_4774_);
v___x_4776_ = v_reuseFailAlloc_4777_;
goto v_reusejp_4775_;
}
v_reusejp_4775_:
{
return v___x_4776_;
}
}
else
{
lean_object* v_val_4778_; 
lean_del_object(v___x_4770_);
lean_dec_ref(v_args_4752_);
lean_dec(v_kind_4751_);
lean_dec(v_info_4750_);
v_val_4778_ = lean_ctor_get(v___x_4768_, 0);
lean_inc(v_val_4778_);
lean_dec_ref_known(v___x_4768_, 1);
v_x_4749_ = v_val_4778_;
goto _start;
}
}
}
}
else
{
lean_dec_ref(v_ctx_4748_);
return v_x_4749_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(lean_object* v_ctx_4784_, size_t v_sz_4785_, size_t v_i_4786_, lean_object* v_bs_4787_){
_start:
{
uint8_t v___x_4788_; 
v___x_4788_ = lean_usize_dec_lt(v_i_4786_, v_sz_4785_);
if (v___x_4788_ == 0)
{
lean_dec_ref(v_ctx_4784_);
return v_bs_4787_;
}
else
{
lean_object* v_v_4789_; lean_object* v___x_4790_; lean_object* v_bs_x27_4791_; lean_object* v___x_4792_; size_t v___x_4793_; size_t v___x_4794_; lean_object* v___x_4795_; 
v_v_4789_ = lean_array_uget(v_bs_4787_, v_i_4786_);
v___x_4790_ = lean_unsigned_to_nat(0u);
v_bs_x27_4791_ = lean_array_uset(v_bs_4787_, v_i_4786_, v___x_4790_);
lean_inc_ref(v_ctx_4784_);
v___x_4792_ = l_Lean_Fmt_resolveChoiceNodes(v_ctx_4784_, v_v_4789_);
v___x_4793_ = ((size_t)1ULL);
v___x_4794_ = lean_usize_add(v_i_4786_, v___x_4793_);
v___x_4795_ = lean_array_uset(v_bs_x27_4791_, v_i_4786_, v___x_4792_);
v_i_4786_ = v___x_4794_;
v_bs_4787_ = v___x_4795_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0___boxed(lean_object* v_ctx_4797_, lean_object* v_sz_4798_, lean_object* v_i_4799_, lean_object* v_bs_4800_){
_start:
{
size_t v_sz_boxed_4801_; size_t v_i_boxed_4802_; lean_object* v_res_4803_; 
v_sz_boxed_4801_ = lean_unbox_usize(v_sz_4798_);
lean_dec(v_sz_4798_);
v_i_boxed_4802_ = lean_unbox_usize(v_i_4799_);
lean_dec(v_i_4799_);
v_res_4803_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4797_, v_sz_boxed_4801_, v_i_boxed_4802_, v_bs_4800_);
return v_res_4803_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3(void){
_start:
{
lean_object* v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; 
v___x_4810_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode___boxed), 3, 0);
v___x_4811_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2));
v___x_4812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4812_, 0, v___x_4811_);
lean_ctor_set(v___x_4812_, 1, v___x_4810_);
return v___x_4812_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4(void){
_start:
{
lean_object* v___x_4813_; lean_object* v___x_4814_; 
v___x_4813_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3);
v___x_4814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4814_, 0, v___x_4813_);
return v___x_4814_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(lean_object* v_kind_4815_){
_start:
{
lean_object* v___x_4816_; uint8_t v___x_4817_; 
v___x_4816_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_4817_ = lean_name_eq(v_kind_4815_, v___x_4816_);
if (v___x_4817_ == 0)
{
lean_object* v___x_4818_; 
v___x_4818_ = lean_box(0);
return v___x_4818_;
}
else
{
lean_object* v___x_4819_; 
v___x_4819_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4);
return v___x_4819_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___boxed(lean_object* v_kind_4820_){
_start:
{
lean_object* v_res_4821_; 
v_res_4821_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(v_kind_4820_);
lean_dec(v_kind_4820_);
return v_res_4821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider(lean_object* v_x_4822_, lean_object* v_x_4823_, lean_object* v_kind_4824_){
_start:
{
lean_object* v___x_4825_; 
v___x_4825_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(v_kind_4824_);
return v___x_4825_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___boxed(lean_object* v_x_4826_, lean_object* v_x_4827_, lean_object* v_kind_4828_){
_start:
{
lean_object* v_res_4829_; 
v_res_4829_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider(v_x_4826_, v_x_4827_, v_kind_4828_);
lean_dec(v_kind_4828_);
lean_dec_ref(v_x_4827_);
lean_dec_ref(v_x_4826_);
return v_res_4829_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(lean_object* v_x_4835_){
_start:
{
if (lean_obj_tag(v_x_4835_) == 1)
{
lean_object* v_pre_4836_; lean_object* v_str_4837_; lean_object* v___x_4838_; uint8_t v___x_4839_; 
v_pre_4836_ = lean_ctor_get(v_x_4835_, 0);
v_str_4837_ = lean_ctor_get(v_x_4835_, 1);
v___x_4838_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__0));
v___x_4839_ = lean_string_dec_eq(v_str_4837_, v___x_4838_);
if (v___x_4839_ == 0)
{
lean_object* v___x_4840_; uint8_t v___x_4841_; 
v___x_4840_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__1));
v___x_4841_ = lean_string_dec_eq(v_str_4837_, v___x_4840_);
if (v___x_4841_ == 0)
{
lean_object* v___x_4842_; uint8_t v___x_4843_; 
v___x_4842_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__2));
v___x_4843_ = lean_string_dec_eq(v_str_4837_, v___x_4842_);
if (v___x_4843_ == 0)
{
lean_object* v___x_4844_; uint8_t v___x_4845_; 
v___x_4844_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__3));
v___x_4845_ = lean_string_dec_eq(v_str_4837_, v___x_4844_);
if (v___x_4845_ == 0)
{
lean_object* v___x_4846_; uint8_t v___x_4847_; 
v___x_4846_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__4));
v___x_4847_ = lean_string_dec_eq(v_str_4837_, v___x_4846_);
if (v___x_4847_ == 0)
{
return v___x_4847_;
}
else
{
if (lean_obj_tag(v_pre_4836_) == 0)
{
return v___x_4847_;
}
else
{
return v___x_4845_;
}
}
}
else
{
return v___x_4845_;
}
}
else
{
return v___x_4843_;
}
}
else
{
return v___x_4841_;
}
}
else
{
return v___x_4839_;
}
}
else
{
uint8_t v___x_4848_; 
v___x_4848_ = 0;
return v___x_4848_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___boxed(lean_object* v_x_4849_){
_start:
{
uint8_t v_res_4850_; lean_object* v_r_4851_; 
v_res_4850_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(v_x_4849_);
lean_dec(v_x_4849_);
v_r_4851_ = lean_box(v_res_4850_);
return v_r_4851_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2(void){
_start:
{
lean_object* v___x_4857_; lean_object* v___x_4858_; lean_object* v___x_4859_; 
v___x_4857_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtAtomic___boxed), 3, 0);
v___x_4858_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1));
v___x_4859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4859_, 0, v___x_4858_);
lean_ctor_set(v___x_4859_, 1, v___x_4857_);
return v___x_4859_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3(void){
_start:
{
lean_object* v___x_4860_; lean_object* v___x_4861_; 
v___x_4860_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2);
v___x_4861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4861_, 0, v___x_4860_);
return v___x_4861_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(lean_object* v_kind_4862_){
_start:
{
uint8_t v___x_4863_; 
v___x_4863_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(v_kind_4862_);
if (v___x_4863_ == 0)
{
lean_object* v___x_4864_; 
v___x_4864_ = lean_box(0);
return v___x_4864_;
}
else
{
lean_object* v___x_4865_; 
v___x_4865_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3);
return v___x_4865_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___boxed(lean_object* v_kind_4866_){
_start:
{
lean_object* v_res_4867_; 
v_res_4867_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(v_kind_4866_);
lean_dec(v_kind_4866_);
return v_res_4867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider(lean_object* v_x_4868_, lean_object* v_x_4869_, lean_object* v_kind_4870_){
_start:
{
lean_object* v___x_4871_; 
v___x_4871_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(v_kind_4870_);
return v___x_4871_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___boxed(lean_object* v_x_4872_, lean_object* v_x_4873_, lean_object* v_kind_4874_){
_start:
{
lean_object* v_res_4875_; 
v_res_4875_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider(v_x_4872_, v_x_4873_, v_kind_4874_);
lean_dec(v_kind_4874_);
lean_dec_ref(v_x_4873_);
lean_dec_ref(v_x_4872_);
return v_res_4875_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4(void){
_start:
{
lean_object* v___x_4886_; lean_object* v___x_4887_; lean_object* v___x_4888_; 
v___x_4886_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPostfixOperator___boxed), 3, 0);
v___x_4887_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3));
v___x_4888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4888_, 0, v___x_4887_);
lean_ctor_set(v___x_4888_, 1, v___x_4886_);
return v___x_4888_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5(void){
_start:
{
lean_object* v___x_4889_; lean_object* v___x_4890_; 
v___x_4889_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4);
v___x_4890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4890_, 0, v___x_4889_);
return v___x_4890_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8(void){
_start:
{
lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; 
v___x_4896_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPrefixOperator___boxed), 3, 0);
v___x_4897_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7));
v___x_4898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4898_, 0, v___x_4897_);
lean_ctor_set(v___x_4898_, 1, v___x_4896_);
return v___x_4898_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9(void){
_start:
{
lean_object* v___x_4899_; lean_object* v___x_4900_; 
v___x_4899_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8);
v___x_4900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4900_, 0, v___x_4899_);
return v___x_4900_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider(lean_object* v_env_4901_, lean_object* v_opts_4902_, lean_object* v_kind_4903_){
_start:
{
lean_object* v___x_4904_; 
lean_inc(v_kind_4903_);
lean_inc_ref(v_env_4901_);
v___x_4904_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_4901_, v_opts_4902_, v_kind_4903_);
if (lean_obj_tag(v___x_4904_) == 1)
{
lean_object* v_val_4905_; lean_object* v___x_4907_; uint8_t v_isShared_4908_; uint8_t v_isSharedCheck_4915_; 
lean_dec(v_kind_4903_);
lean_dec_ref(v_env_4901_);
v_val_4905_ = lean_ctor_get(v___x_4904_, 0);
v_isSharedCheck_4915_ = !lean_is_exclusive(v___x_4904_);
if (v_isSharedCheck_4915_ == 0)
{
v___x_4907_ = v___x_4904_;
v_isShared_4908_ = v_isSharedCheck_4915_;
goto v_resetjp_4906_;
}
else
{
lean_inc(v_val_4905_);
lean_dec(v___x_4904_);
v___x_4907_ = lean_box(0);
v_isShared_4908_ = v_isSharedCheck_4915_;
goto v_resetjp_4906_;
}
v_resetjp_4906_:
{
lean_object* v___x_4909_; lean_object* v___x_4910_; lean_object* v___x_4911_; lean_object* v___x_4913_; 
v___x_4909_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1));
v___x_4910_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtInfixOperator___boxed), 4, 1);
lean_closure_set(v___x_4910_, 0, v_val_4905_);
v___x_4911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4911_, 0, v___x_4909_);
lean_ctor_set(v___x_4911_, 1, v___x_4910_);
if (v_isShared_4908_ == 0)
{
lean_ctor_set(v___x_4907_, 0, v___x_4911_);
v___x_4913_ = v___x_4907_;
goto v_reusejp_4912_;
}
else
{
lean_object* v_reuseFailAlloc_4914_; 
v_reuseFailAlloc_4914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4914_, 0, v___x_4911_);
v___x_4913_ = v_reuseFailAlloc_4914_;
goto v_reusejp_4912_;
}
v_reusejp_4912_:
{
return v___x_4913_;
}
}
}
else
{
uint8_t v___x_4916_; 
lean_dec(v___x_4904_);
lean_inc(v_kind_4903_);
lean_inc_ref(v_env_4901_);
v___x_4916_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(v_env_4901_, v_opts_4902_, v_kind_4903_);
if (v___x_4916_ == 0)
{
uint8_t v___x_4917_; 
v___x_4917_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(v_env_4901_, v_opts_4902_, v_kind_4903_);
if (v___x_4917_ == 0)
{
lean_object* v___x_4918_; 
v___x_4918_ = lean_box(0);
return v___x_4918_;
}
else
{
lean_object* v___x_4919_; 
v___x_4919_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5);
return v___x_4919_;
}
}
else
{
lean_object* v___x_4920_; 
lean_dec(v_kind_4903_);
lean_dec_ref(v_env_4901_);
v___x_4920_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9);
return v___x_4920_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___boxed(lean_object* v_env_4921_, lean_object* v_opts_4922_, lean_object* v_kind_4923_){
_start:
{
lean_object* v_res_4924_; 
v_res_4924_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider(v_env_4921_, v_opts_4922_, v_kind_4923_);
lean_dec_ref(v_opts_4922_);
return v_res_4924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider(lean_object* v_env_4925_, lean_object* v_opts_4926_, lean_object* v_kind_4927_){
_start:
{
uint8_t v___x_4928_; 
v___x_4928_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(v_env_4925_, v_opts_4926_, v_kind_4927_);
if (v___x_4928_ == 0)
{
lean_object* v___x_4929_; 
v___x_4929_ = lean_box(0);
return v___x_4929_;
}
else
{
lean_object* v___x_4930_; 
v___x_4930_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3);
return v___x_4930_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider___boxed(lean_object* v_env_4931_, lean_object* v_opts_4932_, lean_object* v_kind_4933_){
_start:
{
lean_object* v_res_4934_; 
v_res_4934_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider(v_env_4931_, v_opts_4932_, v_kind_4933_);
lean_dec_ref(v_opts_4932_);
return v_res_4934_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(lean_object* v_x_4935_, lean_object* v_x_4936_){
_start:
{
if (lean_obj_tag(v_x_4935_) == 0)
{
if (lean_obj_tag(v_x_4936_) == 0)
{
uint8_t v___x_4937_; 
v___x_4937_ = 1;
return v___x_4937_;
}
else
{
uint8_t v___x_4938_; 
v___x_4938_ = 0;
return v___x_4938_;
}
}
else
{
if (lean_obj_tag(v_x_4936_) == 0)
{
uint8_t v___x_4939_; 
v___x_4939_ = 0;
return v___x_4939_;
}
else
{
lean_object* v_val_4940_; lean_object* v_val_4941_; uint8_t v___x_4942_; 
v_val_4940_ = lean_ctor_get(v_x_4935_, 0);
v_val_4941_ = lean_ctor_get(v_x_4936_, 0);
v___x_4942_ = lean_nat_dec_eq(v_val_4940_, v_val_4941_);
return v___x_4942_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0___boxed(lean_object* v_x_4943_, lean_object* v_x_4944_){
_start:
{
uint8_t v_res_4945_; lean_object* v_r_4946_; 
v_res_4945_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(v_x_4943_, v_x_4944_);
lean_dec(v_x_4944_);
lean_dec(v_x_4943_);
v_r_4946_ = lean_box(v_res_4945_);
return v_r_4946_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2(lean_object* v_lineInfos_4947_, lean_object* v___f_4948_, lean_object* v___f_4949_, lean_object* v_pos_4950_){
_start:
{
lean_object* v___x_4951_; 
v___x_4951_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_4947_, v_pos_4950_, v___f_4948_, v___f_4949_);
if (lean_obj_tag(v___x_4951_) == 0)
{
lean_object* v___x_4952_; 
v___x_4952_ = lean_box(0);
return v___x_4952_;
}
else
{
lean_object* v_val_4953_; lean_object* v___x_4955_; uint8_t v_isShared_4956_; uint8_t v_isSharedCheck_4961_; 
v_val_4953_ = lean_ctor_get(v___x_4951_, 0);
v_isSharedCheck_4961_ = !lean_is_exclusive(v___x_4951_);
if (v_isSharedCheck_4961_ == 0)
{
v___x_4955_ = v___x_4951_;
v_isShared_4956_ = v_isSharedCheck_4961_;
goto v_resetjp_4954_;
}
else
{
lean_inc(v_val_4953_);
lean_dec(v___x_4951_);
v___x_4955_ = lean_box(0);
v_isShared_4956_ = v_isSharedCheck_4961_;
goto v_resetjp_4954_;
}
v_resetjp_4954_:
{
lean_object* v_fst_4957_; lean_object* v___x_4959_; 
v_fst_4957_ = lean_ctor_get(v_val_4953_, 0);
lean_inc(v_fst_4957_);
lean_dec(v_val_4953_);
if (v_isShared_4956_ == 0)
{
lean_ctor_set(v___x_4955_, 0, v_fst_4957_);
v___x_4959_ = v___x_4955_;
goto v_reusejp_4958_;
}
else
{
lean_object* v_reuseFailAlloc_4960_; 
v_reuseFailAlloc_4960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4960_, 0, v_fst_4957_);
v___x_4959_ = v_reuseFailAlloc_4960_;
goto v_reusejp_4958_;
}
v_reusejp_4958_:
{
return v___x_4959_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2___boxed(lean_object* v_lineInfos_4962_, lean_object* v___f_4963_, lean_object* v___f_4964_, lean_object* v_pos_4965_){
_start:
{
lean_object* v_res_4966_; 
v_res_4966_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2(v_lineInfos_4962_, v___f_4963_, v___f_4964_, v_pos_4965_);
lean_dec_ref(v_lineInfos_4962_);
return v_res_4966_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(lean_object* v_lineInfos_4967_, lean_object* v_a_4968_, lean_object* v_b_4969_){
_start:
{
lean_object* v___f_4970_; lean_object* v___f_4971_; lean_object* v___x_4972_; lean_object* v___x_4973_; uint8_t v___x_4974_; 
v___f_4970_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_4971_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_4972_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2(v_lineInfos_4967_, v___f_4970_, v___f_4971_, v_a_4968_);
v___x_4973_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2(v_lineInfos_4967_, v___f_4970_, v___f_4971_, v_b_4969_);
v___x_4974_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(v___x_4972_, v___x_4973_);
lean_dec(v___x_4973_);
lean_dec(v___x_4972_);
return v___x_4974_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___boxed(lean_object* v_lineInfos_4975_, lean_object* v_a_4976_, lean_object* v_b_4977_){
_start:
{
uint8_t v_res_4978_; lean_object* v_r_4979_; 
v_res_4978_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_4975_, v_a_4976_, v_b_4977_);
lean_dec_ref(v_lineInfos_4975_);
v_r_4979_ = lean_box(v_res_4978_);
return v_r_4979_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(lean_object* v_val_4980_, uint8_t v_opOnLhsLine_4981_, lean_object* v_val_4982_, uint8_t v_opOnRhsLine_4983_, lean_object* v___x_4984_, lean_object* v___x_4985_, lean_object* v_as_4986_, size_t v_sz_4987_, size_t v_i_4988_, lean_object* v_b_4989_){
_start:
{
lean_object* v_a_4991_; uint8_t v___x_4995_; 
v___x_4995_ = lean_usize_dec_lt(v_i_4988_, v_sz_4987_);
if (v___x_4995_ == 0)
{
lean_dec_ref(v_val_4982_);
lean_dec_ref(v_val_4980_);
return v_b_4989_;
}
else
{
lean_object* v_a_4996_; uint8_t v_kind_4997_; uint8_t v_placement_4998_; lean_object* v_originalTokenRange_4999_; lean_object* v_originalWhitespaceRange_5000_; uint8_t v_originalWhitespaceKind_5001_; lean_object* v_content_5002_; uint8_t v_emptyLineBefore_5003_; uint8_t v___y_5010_; 
v_a_4996_ = lean_array_uget_borrowed(v_as_4986_, v_i_4988_);
v_kind_4997_ = lean_ctor_get_uint8(v_a_4996_, sizeof(void*)*3);
v_placement_4998_ = lean_ctor_get_uint8(v_a_4996_, sizeof(void*)*3 + 1);
v_originalTokenRange_4999_ = lean_ctor_get(v_a_4996_, 0);
v_originalWhitespaceRange_5000_ = lean_ctor_get(v_a_4996_, 1);
v_originalWhitespaceKind_5001_ = lean_ctor_get_uint8(v_a_4996_, sizeof(void*)*3 + 2);
v_content_5002_ = lean_ctor_get(v_a_4996_, 2);
v_emptyLineBefore_5003_ = lean_ctor_get_uint8(v_a_4996_, sizeof(void*)*3 + 3);
if (v_placement_4998_ == 0)
{
lean_object* v___x_5013_; uint8_t v___x_5014_; 
v___x_5013_ = lean_unsigned_to_nat(3u);
v___x_5014_ = lean_nat_dec_eq(v___x_4984_, v___x_5013_);
v___y_5010_ = v___x_5014_;
goto v___jp_5009_;
}
else
{
lean_object* v___x_5015_; uint8_t v___x_5016_; 
v___x_5015_ = lean_unsigned_to_nat(0u);
v___x_5016_ = lean_nat_dec_eq(v___x_4985_, v___x_5015_);
v___y_5010_ = v___x_5016_;
goto v___jp_5009_;
}
v___jp_5004_:
{
uint8_t v___x_5005_; lean_object* v___x_5006_; lean_object* v___x_5007_; lean_object* v___x_5008_; 
v___x_5005_ = 1;
lean_inc_ref(v_content_5002_);
lean_inc_ref(v_originalWhitespaceRange_5000_);
lean_inc_ref(v_originalTokenRange_4999_);
v___x_5006_ = lean_alloc_ctor(0, 3, 4);
lean_ctor_set(v___x_5006_, 0, v_originalTokenRange_4999_);
lean_ctor_set(v___x_5006_, 1, v_originalWhitespaceRange_5000_);
lean_ctor_set(v___x_5006_, 2, v_content_5002_);
lean_ctor_set_uint8(v___x_5006_, sizeof(void*)*3, v_kind_4997_);
lean_ctor_set_uint8(v___x_5006_, sizeof(void*)*3 + 1, v___x_5005_);
lean_ctor_set_uint8(v___x_5006_, sizeof(void*)*3 + 2, v_originalWhitespaceKind_5001_);
lean_ctor_set_uint8(v___x_5006_, sizeof(void*)*3 + 3, v_emptyLineBefore_5003_);
lean_inc_ref(v_val_4980_);
v___x_5007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5007_, 0, v___x_5006_);
lean_ctor_set(v___x_5007_, 1, v_val_4980_);
v___x_5008_ = lean_array_push(v_b_4989_, v___x_5007_);
v_a_4991_ = v___x_5008_;
goto v___jp_4990_;
}
v___jp_5009_:
{
if (v___y_5010_ == 0)
{
goto v___jp_5004_;
}
else
{
if (v_opOnRhsLine_4983_ == 0)
{
if (v_opOnLhsLine_4981_ == 0)
{
goto v___jp_5004_;
}
else
{
lean_object* v___x_5011_; lean_object* v___x_5012_; 
lean_inc_ref(v_val_4982_);
lean_inc(v_a_4996_);
v___x_5011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5011_, 0, v_a_4996_);
lean_ctor_set(v___x_5011_, 1, v_val_4982_);
v___x_5012_ = lean_array_push(v_b_4989_, v___x_5011_);
v_a_4991_ = v___x_5012_;
goto v___jp_4990_;
}
}
else
{
v_a_4991_ = v_b_4989_;
goto v___jp_4990_;
}
}
}
}
v___jp_4990_:
{
size_t v___x_4992_; size_t v___x_4993_; 
v___x_4992_ = ((size_t)1ULL);
v___x_4993_ = lean_usize_add(v_i_4988_, v___x_4992_);
v_i_4988_ = v___x_4993_;
v_b_4989_ = v_a_4991_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0___boxed(lean_object* v_val_5017_, lean_object* v_opOnLhsLine_5018_, lean_object* v_val_5019_, lean_object* v_opOnRhsLine_5020_, lean_object* v___x_5021_, lean_object* v___x_5022_, lean_object* v_as_5023_, lean_object* v_sz_5024_, lean_object* v_i_5025_, lean_object* v_b_5026_){
_start:
{
uint8_t v_opOnLhsLine_boxed_5027_; uint8_t v_opOnRhsLine_boxed_5028_; size_t v_sz_boxed_5029_; size_t v_i_boxed_5030_; lean_object* v_res_5031_; 
v_opOnLhsLine_boxed_5027_ = lean_unbox(v_opOnLhsLine_5018_);
v_opOnRhsLine_boxed_5028_ = lean_unbox(v_opOnRhsLine_5020_);
v_sz_boxed_5029_ = lean_unbox_usize(v_sz_5024_);
lean_dec(v_sz_5024_);
v_i_boxed_5030_ = lean_unbox_usize(v_i_5025_);
lean_dec(v_i_5025_);
v_res_5031_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(v_val_5017_, v_opOnLhsLine_boxed_5027_, v_val_5019_, v_opOnRhsLine_boxed_5028_, v___x_5021_, v___x_5022_, v_as_5023_, v_sz_boxed_5029_, v_i_boxed_5030_, v_b_5026_);
lean_dec_ref(v_as_5023_);
lean_dec(v___x_5022_);
lean_dec(v___x_5021_);
return v_res_5031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector(lean_object* v_ctx_5034_, lean_object* v_stx_5035_){
_start:
{
lean_object* v___x_5038_; lean_object* v___x_5039_; uint8_t v___x_5040_; 
v___x_5038_ = l_Lean_Syntax_getNumArgs(v_stx_5035_);
v___x_5039_ = lean_unsigned_to_nat(3u);
v___x_5040_ = lean_nat_dec_eq(v___x_5038_, v___x_5039_);
if (v___x_5040_ == 0)
{
lean_object* v___x_5041_; 
lean_dec(v___x_5038_);
lean_dec(v_stx_5035_);
lean_dec_ref(v_ctx_5034_);
v___x_5041_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5041_;
}
else
{
lean_object* v___x_5042_; lean_object* v___x_5043_; uint8_t v___x_5044_; 
v___x_5042_ = lean_unsigned_to_nat(1u);
v___x_5043_ = l_Lean_Syntax_getArg(v_stx_5035_, v___x_5042_);
v___x_5044_ = l_Lean_Syntax_isAtom(v___x_5043_);
if (v___x_5044_ == 0)
{
lean_object* v___x_5045_; 
lean_dec(v___x_5043_);
lean_dec(v___x_5038_);
lean_dec(v_stx_5035_);
lean_dec_ref(v_ctx_5034_);
v___x_5045_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5045_;
}
else
{
lean_object* v_env_5046_; lean_object* v_opts_5047_; lean_object* v_lineInfos_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; lean_object* v___x_5052_; lean_object* v___x_5053_; lean_object* v___x_5054_; 
v_env_5046_ = lean_ctor_get(v_ctx_5034_, 0);
v_opts_5047_ = lean_ctor_get(v_ctx_5034_, 1);
v_lineInfos_5048_ = lean_ctor_get(v_ctx_5034_, 2);
lean_inc_ref(v_lineInfos_5048_);
v___x_5049_ = lean_unsigned_to_nat(0u);
v___x_5050_ = l_Lean_Syntax_getArg(v_stx_5035_, v___x_5049_);
v___x_5051_ = lean_unsigned_to_nat(2u);
v___x_5052_ = l_Lean_Syntax_getArg(v_stx_5035_, v___x_5051_);
v___x_5053_ = l_Lean_Syntax_getKind(v_stx_5035_);
lean_inc_ref(v_env_5046_);
v___x_5054_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_5046_, v_opts_5047_, v___x_5053_);
if (lean_obj_tag(v___x_5054_) == 0)
{
lean_object* v___x_5055_; 
lean_dec(v___x_5052_);
lean_dec(v___x_5050_);
lean_dec_ref(v_lineInfos_5048_);
lean_dec(v___x_5043_);
lean_dec(v___x_5038_);
lean_dec_ref(v_ctx_5034_);
v___x_5055_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5055_;
}
else
{
lean_object* v_comments_5056_; lean_object* v___x_5057_; uint8_t v___x_5058_; 
lean_dec_ref_known(v___x_5054_, 1);
v_comments_5056_ = l_Lean_Fmt_CommentCollector_Context_trailingComments(v_ctx_5034_, v___x_5043_);
lean_dec_ref(v_ctx_5034_);
v___x_5057_ = lean_array_get_size(v_comments_5056_);
v___x_5058_ = lean_nat_dec_eq(v___x_5057_, v___x_5049_);
if (v___x_5058_ == 0)
{
lean_object* v___x_5059_; lean_object* v___x_5060_; 
v___x_5059_ = l_Lean_Syntax_getTailInfo(v___x_5050_);
lean_dec(v___x_5050_);
v___x_5060_ = l_Lean_SourceInfo_getRange_x3f(v___x_5058_, v___x_5059_);
lean_dec(v___x_5059_);
if (lean_obj_tag(v___x_5060_) == 1)
{
lean_object* v_val_5061_; lean_object* v___x_5062_; 
v_val_5061_ = lean_ctor_get(v___x_5060_, 0);
lean_inc(v_val_5061_);
lean_dec_ref_known(v___x_5060_, 1);
v___x_5062_ = l_Lean_Syntax_getRange_x3f(v___x_5043_, v___x_5058_);
lean_dec(v___x_5043_);
if (lean_obj_tag(v___x_5062_) == 1)
{
lean_object* v_val_5063_; lean_object* v___x_5064_; 
v_val_5063_ = lean_ctor_get(v___x_5062_, 0);
lean_inc(v_val_5063_);
lean_dec_ref_known(v___x_5062_, 1);
v___x_5064_ = l_Lean_Syntax_getPos_x3f(v___x_5052_, v___x_5058_);
lean_dec(v___x_5052_);
if (lean_obj_tag(v___x_5064_) == 1)
{
lean_object* v_val_5065_; lean_object* v_stop_5066_; lean_object* v_start_5067_; lean_object* v_stop_5068_; uint8_t v_opOnLhsLine_5069_; uint8_t v_opOnRhsLine_5070_; lean_object* v_r_5071_; size_t v_sz_5072_; size_t v___x_5073_; lean_object* v___x_5074_; 
v_val_5065_ = lean_ctor_get(v___x_5064_, 0);
lean_inc(v_val_5065_);
lean_dec_ref_known(v___x_5064_, 1);
v_stop_5066_ = lean_ctor_get(v_val_5061_, 1);
v_start_5067_ = lean_ctor_get(v_val_5063_, 0);
v_stop_5068_ = lean_ctor_get(v_val_5063_, 1);
lean_inc(v_start_5067_);
lean_inc(v_stop_5066_);
v_opOnLhsLine_5069_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_5048_, v_stop_5066_, v_start_5067_);
lean_inc(v_stop_5068_);
v_opOnRhsLine_5070_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_5048_, v_stop_5068_, v_val_5065_);
lean_dec_ref(v_lineInfos_5048_);
v_r_5071_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
v_sz_5072_ = lean_array_size(v_comments_5056_);
v___x_5073_ = ((size_t)0ULL);
v___x_5074_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(v_val_5063_, v_opOnLhsLine_5069_, v_val_5061_, v_opOnRhsLine_5070_, v___x_5038_, v___x_5057_, v_comments_5056_, v_sz_5072_, v___x_5073_, v_r_5071_);
lean_dec_ref(v_comments_5056_);
lean_dec(v___x_5038_);
return v___x_5074_;
}
else
{
lean_dec(v___x_5064_);
lean_dec(v_val_5063_);
lean_dec(v_val_5061_);
lean_dec_ref(v_comments_5056_);
lean_dec_ref(v_lineInfos_5048_);
lean_dec(v___x_5038_);
goto v___jp_5036_;
}
}
else
{
lean_dec(v___x_5062_);
lean_dec(v_val_5061_);
lean_dec_ref(v_comments_5056_);
lean_dec(v___x_5052_);
lean_dec_ref(v_lineInfos_5048_);
lean_dec(v___x_5038_);
goto v___jp_5036_;
}
}
else
{
lean_dec(v___x_5060_);
lean_dec_ref(v_comments_5056_);
lean_dec(v___x_5052_);
lean_dec_ref(v_lineInfos_5048_);
lean_dec(v___x_5043_);
lean_dec(v___x_5038_);
goto v___jp_5036_;
}
}
else
{
lean_object* v___x_5075_; 
lean_dec_ref(v_comments_5056_);
lean_dec(v___x_5052_);
lean_dec(v___x_5050_);
lean_dec_ref(v_lineInfos_5048_);
lean_dec(v___x_5043_);
lean_dec(v___x_5038_);
v___x_5075_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5075_;
}
}
}
}
v___jp_5036_:
{
lean_object* v___x_5037_; 
v___x_5037_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5037_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(lean_object* v___y_5076_, lean_object* v___y_5077_, lean_object* v___y_5078_, lean_object* v___y_5079_){
_start:
{
lean_object* v___x_5080_; 
lean_inc_ref(v___y_5078_);
v___x_5080_ = lean_apply_3(v___y_5076_, v___y_5077_, v___y_5078_, v___y_5079_);
return v___x_5080_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_){
_start:
{
lean_object* v_res_5085_; 
v_res_5085_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(v___y_5081_, v___y_5082_, v___y_5083_, v___y_5084_);
lean_dec_ref(v___y_5083_);
return v_res_5085_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_5088_; lean_object* v___x_5089_; lean_object* v___x_5090_; 
v___f_5088_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__1_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5089_ = l_Lean_Fmt_fmtAttribute;
v___x_5090_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5090_, 0, lean_box(0));
lean_closure_set(v___x_5090_, 1, v___x_5089_);
lean_closure_set(v___x_5090_, 2, v___f_5088_);
return v___x_5090_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_5091_; lean_object* v___x_5092_; lean_object* v___x_5093_; 
v___f_5091_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5092_ = l_Lean_Fmt_infixFmtAttribute;
v___x_5093_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5093_, 0, lean_box(0));
lean_closure_set(v___x_5093_, 1, v___x_5092_);
lean_closure_set(v___x_5093_, 2, v___f_5091_);
return v___x_5093_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5095_; lean_object* v___x_5096_; lean_object* v___x_5097_; 
v___x_5095_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__4_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5096_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_5097_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5097_, 0, lean_box(0));
lean_closure_set(v___x_5097_, 1, v___x_5096_);
lean_closure_set(v___x_5097_, 2, v___x_5095_);
return v___x_5097_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; 
v___x_5099_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__6_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5100_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_5101_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5101_, 0, lean_box(0));
lean_closure_set(v___x_5101_, 1, v___x_5100_);
lean_closure_set(v___x_5101_, 2, v___x_5099_);
return v___x_5101_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5103_; lean_object* v___x_5104_; lean_object* v___x_5105_; 
v___x_5103_ = lean_unsigned_to_nat(1100u);
v___x_5104_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___boxed), 3, 0);
v___x_5105_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5103_, v___x_5104_);
if (lean_obj_tag(v___x_5105_) == 0)
{
lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; 
lean_dec_ref_known(v___x_5105_, 1);
v___x_5106_ = lean_unsigned_to_nat(1000u);
v___x_5107_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5108_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5106_, v___x_5107_);
if (lean_obj_tag(v___x_5108_) == 0)
{
lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; 
lean_dec_ref_known(v___x_5108_, 1);
v___x_5109_ = lean_unsigned_to_nat(900u);
v___x_5110_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___boxed), 3, 0);
v___x_5111_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5109_, v___x_5110_);
if (lean_obj_tag(v___x_5111_) == 0)
{
lean_object* v___x_5112_; lean_object* v___x_5113_; lean_object* v___x_5114_; 
lean_dec_ref_known(v___x_5111_, 1);
v___x_5112_ = lean_unsigned_to_nat(800u);
v___x_5113_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5114_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5112_, v___x_5113_);
if (lean_obj_tag(v___x_5114_) == 0)
{
lean_object* v___x_5115_; lean_object* v___x_5116_; 
lean_dec_ref_known(v___x_5114_, 1);
v___x_5115_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5116_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5112_, v___x_5115_);
if (lean_obj_tag(v___x_5116_) == 0)
{
lean_object* v___x_5117_; lean_object* v___x_5118_; 
lean_dec_ref_known(v___x_5116_, 1);
v___x_5117_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5118_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5112_, v___x_5117_);
if (lean_obj_tag(v___x_5118_) == 0)
{
lean_object* v___x_5119_; lean_object* v___x_5120_; lean_object* v___x_5121_; 
lean_dec_ref_known(v___x_5118_, 1);
v___x_5119_ = lean_unsigned_to_nat(600u);
v___x_5120_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___boxed), 3, 0);
v___x_5121_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5119_, v___x_5120_);
if (lean_obj_tag(v___x_5121_) == 0)
{
lean_object* v___x_5122_; lean_object* v___x_5123_; lean_object* v___x_5124_; 
lean_dec_ref_known(v___x_5121_, 1);
v___x_5122_ = lean_unsigned_to_nat(400u);
v___x_5123_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider___boxed), 3, 0);
v___x_5124_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5122_, v___x_5123_);
return v___x_5124_;
}
else
{
return v___x_5121_;
}
}
else
{
return v___x_5118_;
}
}
else
{
return v___x_5116_;
}
}
else
{
return v___x_5114_;
}
}
else
{
return v___x_5111_;
}
}
else
{
return v___x_5108_;
}
}
else
{
return v___x_5105_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object* v_a_5125_){
_start:
{
lean_object* v_res_5126_; 
v_res_5126_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_();
return v_res_5126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5128_; lean_object* v___x_5129_; lean_object* v___x_5130_; 
v___x_5128_ = lean_unsigned_to_nat(500u);
v___x_5129_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector), 2, 0);
v___x_5130_ = l_Lean_Fmt_addBuiltinCommentCollector(v___x_5128_, v___x_5129_);
return v___x_5130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2____boxed(lean_object* v_a_5131_){
_start:
{
lean_object* v_res_5132_; 
v_res_5132_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_();
return v_res_5132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt_x3f(lean_object* v_stx_x3f_5133_, lean_object* v_a_5134_, lean_object* v_a_5135_){
_start:
{
if (lean_obj_tag(v_stx_x3f_5133_) == 1)
{
lean_object* v_val_5136_; lean_object* v___x_5137_; 
v_val_5136_ = lean_ctor_get(v_stx_x3f_5133_, 0);
lean_inc(v_val_5136_);
lean_dec_ref_known(v_stx_x3f_5133_, 1);
v___x_5137_ = l_Lean_Fmt_fmt(v_val_5136_, v_a_5134_, v_a_5135_);
return v___x_5137_;
}
else
{
lean_object* v___x_5138_; lean_object* v___x_5139_; 
lean_dec(v_stx_x3f_5133_);
v___x_5138_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5139_, 0, v___x_5138_);
lean_ctor_set(v___x_5139_, 1, v_a_5135_);
return v___x_5139_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt_x3f___boxed(lean_object* v_stx_x3f_5140_, lean_object* v_a_5141_, lean_object* v_a_5142_){
_start:
{
lean_object* v_res_5143_; 
v_res_5143_ = l_Lean_Fmt_fmt_x3f(v_stx_x3f_5140_, v_a_5141_, v_a_5142_);
lean_dec_ref(v_a_5141_);
return v_res_5143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith_x3f(lean_object* v_f_5144_, lean_object* v_formatterName_5145_, lean_object* v_stx_x3f_5146_, lean_object* v_a_5147_, lean_object* v_a_5148_){
_start:
{
if (lean_obj_tag(v_stx_x3f_5146_) == 1)
{
lean_object* v_val_5149_; lean_object* v___x_5150_; 
v_val_5149_ = lean_ctor_get(v_stx_x3f_5146_, 0);
lean_inc(v_val_5149_);
lean_dec_ref_known(v_stx_x3f_5146_, 1);
v___x_5150_ = l_Lean_Fmt_fmtWith(v_f_5144_, v_formatterName_5145_, v_val_5149_, v_a_5147_, v_a_5148_);
return v___x_5150_;
}
else
{
lean_object* v___x_5151_; lean_object* v___x_5152_; 
lean_dec(v_stx_x3f_5146_);
lean_dec(v_formatterName_5145_);
lean_dec_ref(v_f_5144_);
v___x_5151_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5152_, 0, v___x_5151_);
lean_ctor_set(v___x_5152_, 1, v_a_5148_);
return v___x_5152_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith_x3f___boxed(lean_object* v_f_5153_, lean_object* v_formatterName_5154_, lean_object* v_stx_x3f_5155_, lean_object* v_a_5156_, lean_object* v_a_5157_){
_start:
{
lean_object* v_res_5158_; 
v_res_5158_ = l_Lean_Fmt_fmtWith_x3f(v_f_5153_, v_formatterName_5154_, v_stx_x3f_5155_, v_a_5156_, v_a_5157_);
lean_dec_ref(v_a_5156_);
return v_res_5158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object* v_array_5159_, lean_object* v_a_5160_, lean_object* v_a_5161_){
_start:
{
size_t v_sz_5162_; size_t v___x_5163_; lean_object* v___x_5164_; 
v_sz_5162_ = lean_array_size(v_array_5159_);
v___x_5163_ = ((size_t)0ULL);
v___x_5164_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5162_, v___x_5163_, v_array_5159_, v_a_5160_, v_a_5161_);
return v___x_5164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___redArg___boxed(lean_object* v_array_5165_, lean_object* v_a_5166_, lean_object* v_a_5167_){
_start:
{
lean_object* v_res_5168_; 
v_res_5168_ = l_Lean_Fmt_fmtArray___redArg(v_array_5165_, v_a_5166_, v_a_5167_);
lean_dec_ref(v_a_5166_);
return v_res_5168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray(lean_object* v_ks_5169_, lean_object* v_array_5170_, lean_object* v_a_5171_, lean_object* v_a_5172_){
_start:
{
lean_object* v___x_5173_; 
v___x_5173_ = l_Lean_Fmt_fmtArray___redArg(v_array_5170_, v_a_5171_, v_a_5172_);
return v___x_5173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___boxed(lean_object* v_ks_5174_, lean_object* v_array_5175_, lean_object* v_a_5176_, lean_object* v_a_5177_){
_start:
{
lean_object* v_res_5178_; 
v_res_5178_ = l_Lean_Fmt_fmtArray(v_ks_5174_, v_array_5175_, v_a_5176_, v_a_5177_);
lean_dec_ref(v_a_5176_);
lean_dec(v_ks_5174_);
return v_res_5178_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(lean_object* v_f_5179_, lean_object* v_formatterName_5180_, size_t v_sz_5181_, size_t v_i_5182_, lean_object* v_bs_5183_, lean_object* v___y_5184_, lean_object* v___y_5185_){
_start:
{
uint8_t v___x_5186_; 
v___x_5186_ = lean_usize_dec_lt(v_i_5182_, v_sz_5181_);
if (v___x_5186_ == 0)
{
lean_object* v___x_5187_; 
lean_dec(v_formatterName_5180_);
lean_dec_ref(v_f_5179_);
v___x_5187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5187_, 0, v_bs_5183_);
lean_ctor_set(v___x_5187_, 1, v___y_5185_);
return v___x_5187_;
}
else
{
lean_object* v_v_5188_; lean_object* v___x_5189_; 
v_v_5188_ = lean_array_uget_borrowed(v_bs_5183_, v_i_5182_);
lean_inc(v_v_5188_);
lean_inc(v_formatterName_5180_);
lean_inc_ref(v_f_5179_);
v___x_5189_ = l_Lean_Fmt_fmtWith(v_f_5179_, v_formatterName_5180_, v_v_5188_, v___y_5184_, v___y_5185_);
if (lean_obj_tag(v___x_5189_) == 0)
{
lean_object* v_a_5190_; lean_object* v_a_5191_; lean_object* v___x_5192_; lean_object* v_bs_x27_5193_; size_t v___x_5194_; size_t v___x_5195_; lean_object* v___x_5196_; 
v_a_5190_ = lean_ctor_get(v___x_5189_, 0);
lean_inc(v_a_5190_);
v_a_5191_ = lean_ctor_get(v___x_5189_, 1);
lean_inc(v_a_5191_);
lean_dec_ref_known(v___x_5189_, 2);
v___x_5192_ = lean_unsigned_to_nat(0u);
v_bs_x27_5193_ = lean_array_uset(v_bs_5183_, v_i_5182_, v___x_5192_);
v___x_5194_ = ((size_t)1ULL);
v___x_5195_ = lean_usize_add(v_i_5182_, v___x_5194_);
v___x_5196_ = lean_array_uset(v_bs_x27_5193_, v_i_5182_, v_a_5190_);
v_i_5182_ = v___x_5195_;
v_bs_5183_ = v___x_5196_;
v___y_5185_ = v_a_5191_;
goto _start;
}
else
{
lean_object* v_a_5198_; lean_object* v_a_5199_; lean_object* v___x_5201_; uint8_t v_isShared_5202_; uint8_t v_isSharedCheck_5206_; 
lean_dec_ref(v_bs_5183_);
lean_dec(v_formatterName_5180_);
lean_dec_ref(v_f_5179_);
v_a_5198_ = lean_ctor_get(v___x_5189_, 0);
v_a_5199_ = lean_ctor_get(v___x_5189_, 1);
v_isSharedCheck_5206_ = !lean_is_exclusive(v___x_5189_);
if (v_isSharedCheck_5206_ == 0)
{
v___x_5201_ = v___x_5189_;
v_isShared_5202_ = v_isSharedCheck_5206_;
goto v_resetjp_5200_;
}
else
{
lean_inc(v_a_5199_);
lean_inc(v_a_5198_);
lean_dec(v___x_5189_);
v___x_5201_ = lean_box(0);
v_isShared_5202_ = v_isSharedCheck_5206_;
goto v_resetjp_5200_;
}
v_resetjp_5200_:
{
lean_object* v___x_5204_; 
if (v_isShared_5202_ == 0)
{
v___x_5204_ = v___x_5201_;
goto v_reusejp_5203_;
}
else
{
lean_object* v_reuseFailAlloc_5205_; 
v_reuseFailAlloc_5205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5205_, 0, v_a_5198_);
lean_ctor_set(v_reuseFailAlloc_5205_, 1, v_a_5199_);
v___x_5204_ = v_reuseFailAlloc_5205_;
goto v_reusejp_5203_;
}
v_reusejp_5203_:
{
return v___x_5204_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0___boxed(lean_object* v_f_5207_, lean_object* v_formatterName_5208_, lean_object* v_sz_5209_, lean_object* v_i_5210_, lean_object* v_bs_5211_, lean_object* v___y_5212_, lean_object* v___y_5213_){
_start:
{
size_t v_sz_boxed_5214_; size_t v_i_boxed_5215_; lean_object* v_res_5216_; 
v_sz_boxed_5214_ = lean_unbox_usize(v_sz_5209_);
lean_dec(v_sz_5209_);
v_i_boxed_5215_ = lean_unbox_usize(v_i_5210_);
lean_dec(v_i_5210_);
v_res_5216_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(v_f_5207_, v_formatterName_5208_, v_sz_boxed_5214_, v_i_boxed_5215_, v_bs_5211_, v___y_5212_, v___y_5213_);
lean_dec_ref(v___y_5212_);
return v_res_5216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___redArg(lean_object* v_f_5217_, lean_object* v_formatterName_5218_, lean_object* v_array_5219_, lean_object* v_a_5220_, lean_object* v_a_5221_){
_start:
{
size_t v_sz_5222_; size_t v___x_5223_; lean_object* v___x_5224_; 
v_sz_5222_ = lean_array_size(v_array_5219_);
v___x_5223_ = ((size_t)0ULL);
v___x_5224_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(v_f_5217_, v_formatterName_5218_, v_sz_5222_, v___x_5223_, v_array_5219_, v_a_5220_, v_a_5221_);
return v___x_5224_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___redArg___boxed(lean_object* v_f_5225_, lean_object* v_formatterName_5226_, lean_object* v_array_5227_, lean_object* v_a_5228_, lean_object* v_a_5229_){
_start:
{
lean_object* v_res_5230_; 
v_res_5230_ = l_Lean_Fmt_fmtArrayWith___redArg(v_f_5225_, v_formatterName_5226_, v_array_5227_, v_a_5228_, v_a_5229_);
lean_dec_ref(v_a_5228_);
return v_res_5230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith(lean_object* v_ks_5231_, lean_object* v_f_5232_, lean_object* v_formatterName_5233_, lean_object* v_array_5234_, lean_object* v_a_5235_, lean_object* v_a_5236_){
_start:
{
lean_object* v___x_5237_; 
v___x_5237_ = l_Lean_Fmt_fmtArrayWith___redArg(v_f_5232_, v_formatterName_5233_, v_array_5234_, v_a_5235_, v_a_5236_);
return v___x_5237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___boxed(lean_object* v_ks_5238_, lean_object* v_f_5239_, lean_object* v_formatterName_5240_, lean_object* v_array_5241_, lean_object* v_a_5242_, lean_object* v_a_5243_){
_start:
{
lean_object* v_res_5244_; 
v_res_5244_ = l_Lean_Fmt_fmtArrayWith(v_ks_5238_, v_f_5239_, v_formatterName_5240_, v_array_5241_, v_a_5242_, v_a_5243_);
lean_dec_ref(v_a_5242_);
lean_dec(v_ks_5238_);
return v_res_5244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___redArg(lean_object* v_sepArray_5245_, lean_object* v_a_5246_, lean_object* v_a_5247_){
_start:
{
size_t v_sz_5248_; size_t v___x_5249_; lean_object* v___x_5250_; 
v_sz_5248_ = lean_array_size(v_sepArray_5245_);
v___x_5249_ = ((size_t)0ULL);
v___x_5250_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5248_, v___x_5249_, v_sepArray_5245_, v_a_5246_, v_a_5247_);
if (lean_obj_tag(v___x_5250_) == 0)
{
lean_object* v_a_5251_; lean_object* v_a_5252_; lean_object* v___x_5254_; uint8_t v_isShared_5255_; uint8_t v_isSharedCheck_5259_; 
v_a_5251_ = lean_ctor_get(v___x_5250_, 0);
v_a_5252_ = lean_ctor_get(v___x_5250_, 1);
v_isSharedCheck_5259_ = !lean_is_exclusive(v___x_5250_);
if (v_isSharedCheck_5259_ == 0)
{
v___x_5254_ = v___x_5250_;
v_isShared_5255_ = v_isSharedCheck_5259_;
goto v_resetjp_5253_;
}
else
{
lean_inc(v_a_5252_);
lean_inc(v_a_5251_);
lean_dec(v___x_5250_);
v___x_5254_ = lean_box(0);
v_isShared_5255_ = v_isSharedCheck_5259_;
goto v_resetjp_5253_;
}
v_resetjp_5253_:
{
lean_object* v___x_5257_; 
if (v_isShared_5255_ == 0)
{
v___x_5257_ = v___x_5254_;
goto v_reusejp_5256_;
}
else
{
lean_object* v_reuseFailAlloc_5258_; 
v_reuseFailAlloc_5258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5258_, 0, v_a_5251_);
lean_ctor_set(v_reuseFailAlloc_5258_, 1, v_a_5252_);
v___x_5257_ = v_reuseFailAlloc_5258_;
goto v_reusejp_5256_;
}
v_reusejp_5256_:
{
return v___x_5257_;
}
}
}
else
{
lean_object* v_a_5260_; lean_object* v_a_5261_; lean_object* v___x_5263_; uint8_t v_isShared_5264_; uint8_t v_isSharedCheck_5268_; 
v_a_5260_ = lean_ctor_get(v___x_5250_, 0);
v_a_5261_ = lean_ctor_get(v___x_5250_, 1);
v_isSharedCheck_5268_ = !lean_is_exclusive(v___x_5250_);
if (v_isSharedCheck_5268_ == 0)
{
v___x_5263_ = v___x_5250_;
v_isShared_5264_ = v_isSharedCheck_5268_;
goto v_resetjp_5262_;
}
else
{
lean_inc(v_a_5261_);
lean_inc(v_a_5260_);
lean_dec(v___x_5250_);
v___x_5263_ = lean_box(0);
v_isShared_5264_ = v_isSharedCheck_5268_;
goto v_resetjp_5262_;
}
v_resetjp_5262_:
{
lean_object* v___x_5266_; 
if (v_isShared_5264_ == 0)
{
v___x_5266_ = v___x_5263_;
goto v_reusejp_5265_;
}
else
{
lean_object* v_reuseFailAlloc_5267_; 
v_reuseFailAlloc_5267_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5267_, 0, v_a_5260_);
lean_ctor_set(v_reuseFailAlloc_5267_, 1, v_a_5261_);
v___x_5266_ = v_reuseFailAlloc_5267_;
goto v_reusejp_5265_;
}
v_reusejp_5265_:
{
return v___x_5266_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___redArg___boxed(lean_object* v_sepArray_5269_, lean_object* v_a_5270_, lean_object* v_a_5271_){
_start:
{
lean_object* v_res_5272_; 
v_res_5272_ = l_Lean_Fmt_fmtSepArray___redArg(v_sepArray_5269_, v_a_5270_, v_a_5271_);
lean_dec_ref(v_a_5270_);
return v_res_5272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray(lean_object* v_sep_5273_, lean_object* v_sepArray_5274_, lean_object* v_a_5275_, lean_object* v_a_5276_){
_start:
{
lean_object* v___x_5277_; 
v___x_5277_ = l_Lean_Fmt_fmtSepArray___redArg(v_sepArray_5274_, v_a_5275_, v_a_5276_);
return v___x_5277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___boxed(lean_object* v_sep_5278_, lean_object* v_sepArray_5279_, lean_object* v_a_5280_, lean_object* v_a_5281_){
_start:
{
lean_object* v_res_5282_; 
v_res_5282_ = l_Lean_Fmt_fmtSepArray(v_sep_5278_, v_sepArray_5279_, v_a_5280_, v_a_5281_);
lean_dec_ref(v_a_5280_);
lean_dec_ref(v_sep_5278_);
return v_res_5282_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(lean_object* v_f_5283_, lean_object* v_formatterName_5284_, size_t v_sz_5285_, size_t v_i_5286_, lean_object* v_bs_5287_, lean_object* v___y_5288_, lean_object* v___y_5289_){
_start:
{
uint8_t v___x_5290_; 
v___x_5290_ = lean_usize_dec_lt(v_i_5286_, v_sz_5285_);
if (v___x_5290_ == 0)
{
lean_object* v___x_5291_; 
lean_dec(v_formatterName_5284_);
lean_dec_ref(v_f_5283_);
v___x_5291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5291_, 0, v_bs_5287_);
lean_ctor_set(v___x_5291_, 1, v___y_5289_);
return v___x_5291_;
}
else
{
lean_object* v_v_5292_; lean_object* v___x_5293_; lean_object* v_bs_x27_5294_; lean_object* v___y_5296_; lean_object* v___x_5312_; lean_object* v___x_5313_; lean_object* v___x_5314_; uint8_t v___x_5315_; 
v_v_5292_ = lean_array_uget(v_bs_5287_, v_i_5286_);
v___x_5293_ = lean_unsigned_to_nat(0u);
v_bs_x27_5294_ = lean_array_uset(v_bs_5287_, v_i_5286_, v___x_5293_);
v___x_5312_ = lean_usize_to_nat(v_i_5286_);
v___x_5313_ = lean_unsigned_to_nat(2u);
v___x_5314_ = lean_nat_mod(v___x_5312_, v___x_5313_);
lean_dec(v___x_5312_);
v___x_5315_ = lean_nat_dec_eq(v___x_5314_, v___x_5293_);
lean_dec(v___x_5314_);
if (v___x_5315_ == 0)
{
lean_object* v___x_5316_; 
v___x_5316_ = l_Lean_Fmt_fmt(v_v_5292_, v___y_5288_, v___y_5289_);
v___y_5296_ = v___x_5316_;
goto v___jp_5295_;
}
else
{
lean_object* v___x_5317_; 
lean_inc(v_formatterName_5284_);
lean_inc_ref(v_f_5283_);
v___x_5317_ = l_Lean_Fmt_fmtWith(v_f_5283_, v_formatterName_5284_, v_v_5292_, v___y_5288_, v___y_5289_);
v___y_5296_ = v___x_5317_;
goto v___jp_5295_;
}
v___jp_5295_:
{
if (lean_obj_tag(v___y_5296_) == 0)
{
lean_object* v_a_5297_; lean_object* v_a_5298_; size_t v___x_5299_; size_t v___x_5300_; lean_object* v___x_5301_; 
v_a_5297_ = lean_ctor_get(v___y_5296_, 0);
lean_inc(v_a_5297_);
v_a_5298_ = lean_ctor_get(v___y_5296_, 1);
lean_inc(v_a_5298_);
lean_dec_ref_known(v___y_5296_, 2);
v___x_5299_ = ((size_t)1ULL);
v___x_5300_ = lean_usize_add(v_i_5286_, v___x_5299_);
v___x_5301_ = lean_array_uset(v_bs_x27_5294_, v_i_5286_, v_a_5297_);
v_i_5286_ = v___x_5300_;
v_bs_5287_ = v___x_5301_;
v___y_5289_ = v_a_5298_;
goto _start;
}
else
{
lean_object* v_a_5303_; lean_object* v_a_5304_; lean_object* v___x_5306_; uint8_t v_isShared_5307_; uint8_t v_isSharedCheck_5311_; 
lean_dec_ref(v_bs_x27_5294_);
lean_dec(v_formatterName_5284_);
lean_dec_ref(v_f_5283_);
v_a_5303_ = lean_ctor_get(v___y_5296_, 0);
v_a_5304_ = lean_ctor_get(v___y_5296_, 1);
v_isSharedCheck_5311_ = !lean_is_exclusive(v___y_5296_);
if (v_isSharedCheck_5311_ == 0)
{
v___x_5306_ = v___y_5296_;
v_isShared_5307_ = v_isSharedCheck_5311_;
goto v_resetjp_5305_;
}
else
{
lean_inc(v_a_5304_);
lean_inc(v_a_5303_);
lean_dec(v___y_5296_);
v___x_5306_ = lean_box(0);
v_isShared_5307_ = v_isSharedCheck_5311_;
goto v_resetjp_5305_;
}
v_resetjp_5305_:
{
lean_object* v___x_5309_; 
if (v_isShared_5307_ == 0)
{
v___x_5309_ = v___x_5306_;
goto v_reusejp_5308_;
}
else
{
lean_object* v_reuseFailAlloc_5310_; 
v_reuseFailAlloc_5310_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5310_, 0, v_a_5303_);
lean_ctor_set(v_reuseFailAlloc_5310_, 1, v_a_5304_);
v___x_5309_ = v_reuseFailAlloc_5310_;
goto v_reusejp_5308_;
}
v_reusejp_5308_:
{
return v___x_5309_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg___boxed(lean_object* v_f_5318_, lean_object* v_formatterName_5319_, lean_object* v_sz_5320_, lean_object* v_i_5321_, lean_object* v_bs_5322_, lean_object* v___y_5323_, lean_object* v___y_5324_){
_start:
{
size_t v_sz_boxed_5325_; size_t v_i_boxed_5326_; lean_object* v_res_5327_; 
v_sz_boxed_5325_ = lean_unbox_usize(v_sz_5320_);
lean_dec(v_sz_5320_);
v_i_boxed_5326_ = lean_unbox_usize(v_i_5321_);
lean_dec(v_i_5321_);
v_res_5327_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5318_, v_formatterName_5319_, v_sz_boxed_5325_, v_i_boxed_5326_, v_bs_5322_, v___y_5323_, v___y_5324_);
lean_dec_ref(v___y_5323_);
return v_res_5327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___redArg(lean_object* v_f_5328_, lean_object* v_formatterName_5329_, lean_object* v_sepArray_5330_, lean_object* v_a_5331_, lean_object* v_a_5332_){
_start:
{
size_t v_sz_5333_; size_t v___x_5334_; lean_object* v___x_5335_; 
v_sz_5333_ = lean_array_size(v_sepArray_5330_);
v___x_5334_ = ((size_t)0ULL);
v___x_5335_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5328_, v_formatterName_5329_, v_sz_5333_, v___x_5334_, v_sepArray_5330_, v_a_5331_, v_a_5332_);
if (lean_obj_tag(v___x_5335_) == 0)
{
lean_object* v_a_5336_; lean_object* v_a_5337_; lean_object* v___x_5339_; uint8_t v_isShared_5340_; uint8_t v_isSharedCheck_5344_; 
v_a_5336_ = lean_ctor_get(v___x_5335_, 0);
v_a_5337_ = lean_ctor_get(v___x_5335_, 1);
v_isSharedCheck_5344_ = !lean_is_exclusive(v___x_5335_);
if (v_isSharedCheck_5344_ == 0)
{
v___x_5339_ = v___x_5335_;
v_isShared_5340_ = v_isSharedCheck_5344_;
goto v_resetjp_5338_;
}
else
{
lean_inc(v_a_5337_);
lean_inc(v_a_5336_);
lean_dec(v___x_5335_);
v___x_5339_ = lean_box(0);
v_isShared_5340_ = v_isSharedCheck_5344_;
goto v_resetjp_5338_;
}
v_resetjp_5338_:
{
lean_object* v___x_5342_; 
if (v_isShared_5340_ == 0)
{
v___x_5342_ = v___x_5339_;
goto v_reusejp_5341_;
}
else
{
lean_object* v_reuseFailAlloc_5343_; 
v_reuseFailAlloc_5343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5343_, 0, v_a_5336_);
lean_ctor_set(v_reuseFailAlloc_5343_, 1, v_a_5337_);
v___x_5342_ = v_reuseFailAlloc_5343_;
goto v_reusejp_5341_;
}
v_reusejp_5341_:
{
return v___x_5342_;
}
}
}
else
{
lean_object* v_a_5345_; lean_object* v_a_5346_; lean_object* v___x_5348_; uint8_t v_isShared_5349_; uint8_t v_isSharedCheck_5353_; 
v_a_5345_ = lean_ctor_get(v___x_5335_, 0);
v_a_5346_ = lean_ctor_get(v___x_5335_, 1);
v_isSharedCheck_5353_ = !lean_is_exclusive(v___x_5335_);
if (v_isSharedCheck_5353_ == 0)
{
v___x_5348_ = v___x_5335_;
v_isShared_5349_ = v_isSharedCheck_5353_;
goto v_resetjp_5347_;
}
else
{
lean_inc(v_a_5346_);
lean_inc(v_a_5345_);
lean_dec(v___x_5335_);
v___x_5348_ = lean_box(0);
v_isShared_5349_ = v_isSharedCheck_5353_;
goto v_resetjp_5347_;
}
v_resetjp_5347_:
{
lean_object* v___x_5351_; 
if (v_isShared_5349_ == 0)
{
v___x_5351_ = v___x_5348_;
goto v_reusejp_5350_;
}
else
{
lean_object* v_reuseFailAlloc_5352_; 
v_reuseFailAlloc_5352_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5352_, 0, v_a_5345_);
lean_ctor_set(v_reuseFailAlloc_5352_, 1, v_a_5346_);
v___x_5351_ = v_reuseFailAlloc_5352_;
goto v_reusejp_5350_;
}
v_reusejp_5350_:
{
return v___x_5351_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___redArg___boxed(lean_object* v_f_5354_, lean_object* v_formatterName_5355_, lean_object* v_sepArray_5356_, lean_object* v_a_5357_, lean_object* v_a_5358_){
_start:
{
lean_object* v_res_5359_; 
v_res_5359_ = l_Lean_Fmt_fmtSepArrayWith___redArg(v_f_5354_, v_formatterName_5355_, v_sepArray_5356_, v_a_5357_, v_a_5358_);
lean_dec_ref(v_a_5357_);
return v_res_5359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith(lean_object* v_sep_5360_, lean_object* v_f_5361_, lean_object* v_formatterName_5362_, lean_object* v_sepArray_5363_, lean_object* v_a_5364_, lean_object* v_a_5365_){
_start:
{
lean_object* v___x_5366_; 
v___x_5366_ = l_Lean_Fmt_fmtSepArrayWith___redArg(v_f_5361_, v_formatterName_5362_, v_sepArray_5363_, v_a_5364_, v_a_5365_);
return v___x_5366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___boxed(lean_object* v_sep_5367_, lean_object* v_f_5368_, lean_object* v_formatterName_5369_, lean_object* v_sepArray_5370_, lean_object* v_a_5371_, lean_object* v_a_5372_){
_start:
{
lean_object* v_res_5373_; 
v_res_5373_ = l_Lean_Fmt_fmtSepArrayWith(v_sep_5367_, v_f_5368_, v_formatterName_5369_, v_sepArray_5370_, v_a_5371_, v_a_5372_);
lean_dec_ref(v_a_5371_);
lean_dec_ref(v_sep_5367_);
return v_res_5373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0(lean_object* v_f_5374_, lean_object* v_formatterName_5375_, lean_object* v_as_5376_, size_t v_sz_5377_, size_t v_i_5378_, lean_object* v_bs_5379_, lean_object* v___y_5380_, lean_object* v___y_5381_){
_start:
{
lean_object* v___x_5382_; 
v___x_5382_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5374_, v_formatterName_5375_, v_sz_5377_, v_i_5378_, v_bs_5379_, v___y_5380_, v___y_5381_);
return v___x_5382_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___boxed(lean_object* v_f_5383_, lean_object* v_formatterName_5384_, lean_object* v_as_5385_, lean_object* v_sz_5386_, lean_object* v_i_5387_, lean_object* v_bs_5388_, lean_object* v___y_5389_, lean_object* v___y_5390_){
_start:
{
size_t v_sz_boxed_5391_; size_t v_i_boxed_5392_; lean_object* v_res_5393_; 
v_sz_boxed_5391_ = lean_unbox_usize(v_sz_5386_);
lean_dec(v_sz_5386_);
v_i_boxed_5392_ = lean_unbox_usize(v_i_5387_);
lean_dec(v_i_5387_);
v_res_5393_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0(v_f_5383_, v_formatterName_5384_, v_as_5385_, v_sz_boxed_5391_, v_i_boxed_5392_, v_bs_5388_, v___y_5389_, v___y_5390_);
lean_dec_ref(v___y_5389_);
lean_dec_ref(v_as_5385_);
return v_res_5393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object* v_sepArray_5394_, lean_object* v_a_5395_, lean_object* v_a_5396_){
_start:
{
size_t v_sz_5397_; size_t v___x_5398_; lean_object* v___x_5399_; 
v_sz_5397_ = lean_array_size(v_sepArray_5394_);
v___x_5398_ = ((size_t)0ULL);
v___x_5399_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5397_, v___x_5398_, v_sepArray_5394_, v_a_5395_, v_a_5396_);
if (lean_obj_tag(v___x_5399_) == 0)
{
lean_object* v_a_5400_; lean_object* v_a_5401_; lean_object* v___x_5403_; uint8_t v_isShared_5404_; uint8_t v_isSharedCheck_5408_; 
v_a_5400_ = lean_ctor_get(v___x_5399_, 0);
v_a_5401_ = lean_ctor_get(v___x_5399_, 1);
v_isSharedCheck_5408_ = !lean_is_exclusive(v___x_5399_);
if (v_isSharedCheck_5408_ == 0)
{
v___x_5403_ = v___x_5399_;
v_isShared_5404_ = v_isSharedCheck_5408_;
goto v_resetjp_5402_;
}
else
{
lean_inc(v_a_5401_);
lean_inc(v_a_5400_);
lean_dec(v___x_5399_);
v___x_5403_ = lean_box(0);
v_isShared_5404_ = v_isSharedCheck_5408_;
goto v_resetjp_5402_;
}
v_resetjp_5402_:
{
lean_object* v___x_5406_; 
if (v_isShared_5404_ == 0)
{
v___x_5406_ = v___x_5403_;
goto v_reusejp_5405_;
}
else
{
lean_object* v_reuseFailAlloc_5407_; 
v_reuseFailAlloc_5407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5407_, 0, v_a_5400_);
lean_ctor_set(v_reuseFailAlloc_5407_, 1, v_a_5401_);
v___x_5406_ = v_reuseFailAlloc_5407_;
goto v_reusejp_5405_;
}
v_reusejp_5405_:
{
return v___x_5406_;
}
}
}
else
{
lean_object* v_a_5409_; lean_object* v_a_5410_; lean_object* v___x_5412_; uint8_t v_isShared_5413_; uint8_t v_isSharedCheck_5417_; 
v_a_5409_ = lean_ctor_get(v___x_5399_, 0);
v_a_5410_ = lean_ctor_get(v___x_5399_, 1);
v_isSharedCheck_5417_ = !lean_is_exclusive(v___x_5399_);
if (v_isSharedCheck_5417_ == 0)
{
v___x_5412_ = v___x_5399_;
v_isShared_5413_ = v_isSharedCheck_5417_;
goto v_resetjp_5411_;
}
else
{
lean_inc(v_a_5410_);
lean_inc(v_a_5409_);
lean_dec(v___x_5399_);
v___x_5412_ = lean_box(0);
v_isShared_5413_ = v_isSharedCheck_5417_;
goto v_resetjp_5411_;
}
v_resetjp_5411_:
{
lean_object* v___x_5415_; 
if (v_isShared_5413_ == 0)
{
v___x_5415_ = v___x_5412_;
goto v_reusejp_5414_;
}
else
{
lean_object* v_reuseFailAlloc_5416_; 
v_reuseFailAlloc_5416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5416_, 0, v_a_5409_);
lean_ctor_set(v_reuseFailAlloc_5416_, 1, v_a_5410_);
v___x_5415_ = v_reuseFailAlloc_5416_;
goto v_reusejp_5414_;
}
v_reusejp_5414_:
{
return v___x_5415_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___redArg___boxed(lean_object* v_sepArray_5418_, lean_object* v_a_5419_, lean_object* v_a_5420_){
_start:
{
lean_object* v_res_5421_; 
v_res_5421_ = l_Lean_Fmt_fmtTSepArray___redArg(v_sepArray_5418_, v_a_5419_, v_a_5420_);
lean_dec_ref(v_a_5419_);
return v_res_5421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray(lean_object* v_ks_5422_, lean_object* v_sep_5423_, lean_object* v_sepArray_5424_, lean_object* v_a_5425_, lean_object* v_a_5426_){
_start:
{
lean_object* v___x_5427_; 
v___x_5427_ = l_Lean_Fmt_fmtTSepArray___redArg(v_sepArray_5424_, v_a_5425_, v_a_5426_);
return v___x_5427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___boxed(lean_object* v_ks_5428_, lean_object* v_sep_5429_, lean_object* v_sepArray_5430_, lean_object* v_a_5431_, lean_object* v_a_5432_){
_start:
{
lean_object* v_res_5433_; 
v_res_5433_ = l_Lean_Fmt_fmtTSepArray(v_ks_5428_, v_sep_5429_, v_sepArray_5430_, v_a_5431_, v_a_5432_);
lean_dec_ref(v_a_5431_);
lean_dec_ref(v_sep_5429_);
lean_dec(v_ks_5428_);
return v_res_5433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg(lean_object* v_f_5434_, lean_object* v_formatterName_5435_, lean_object* v_sepArray_5436_, lean_object* v_a_5437_, lean_object* v_a_5438_){
_start:
{
size_t v_sz_5439_; size_t v___x_5440_; lean_object* v___x_5441_; 
v_sz_5439_ = lean_array_size(v_sepArray_5436_);
v___x_5440_ = ((size_t)0ULL);
v___x_5441_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5434_, v_formatterName_5435_, v_sz_5439_, v___x_5440_, v_sepArray_5436_, v_a_5437_, v_a_5438_);
if (lean_obj_tag(v___x_5441_) == 0)
{
lean_object* v_a_5442_; lean_object* v_a_5443_; lean_object* v___x_5445_; uint8_t v_isShared_5446_; uint8_t v_isSharedCheck_5450_; 
v_a_5442_ = lean_ctor_get(v___x_5441_, 0);
v_a_5443_ = lean_ctor_get(v___x_5441_, 1);
v_isSharedCheck_5450_ = !lean_is_exclusive(v___x_5441_);
if (v_isSharedCheck_5450_ == 0)
{
v___x_5445_ = v___x_5441_;
v_isShared_5446_ = v_isSharedCheck_5450_;
goto v_resetjp_5444_;
}
else
{
lean_inc(v_a_5443_);
lean_inc(v_a_5442_);
lean_dec(v___x_5441_);
v___x_5445_ = lean_box(0);
v_isShared_5446_ = v_isSharedCheck_5450_;
goto v_resetjp_5444_;
}
v_resetjp_5444_:
{
lean_object* v___x_5448_; 
if (v_isShared_5446_ == 0)
{
v___x_5448_ = v___x_5445_;
goto v_reusejp_5447_;
}
else
{
lean_object* v_reuseFailAlloc_5449_; 
v_reuseFailAlloc_5449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5449_, 0, v_a_5442_);
lean_ctor_set(v_reuseFailAlloc_5449_, 1, v_a_5443_);
v___x_5448_ = v_reuseFailAlloc_5449_;
goto v_reusejp_5447_;
}
v_reusejp_5447_:
{
return v___x_5448_;
}
}
}
else
{
lean_object* v_a_5451_; lean_object* v_a_5452_; lean_object* v___x_5454_; uint8_t v_isShared_5455_; uint8_t v_isSharedCheck_5459_; 
v_a_5451_ = lean_ctor_get(v___x_5441_, 0);
v_a_5452_ = lean_ctor_get(v___x_5441_, 1);
v_isSharedCheck_5459_ = !lean_is_exclusive(v___x_5441_);
if (v_isSharedCheck_5459_ == 0)
{
v___x_5454_ = v___x_5441_;
v_isShared_5455_ = v_isSharedCheck_5459_;
goto v_resetjp_5453_;
}
else
{
lean_inc(v_a_5452_);
lean_inc(v_a_5451_);
lean_dec(v___x_5441_);
v___x_5454_ = lean_box(0);
v_isShared_5455_ = v_isSharedCheck_5459_;
goto v_resetjp_5453_;
}
v_resetjp_5453_:
{
lean_object* v___x_5457_; 
if (v_isShared_5455_ == 0)
{
v___x_5457_ = v___x_5454_;
goto v_reusejp_5456_;
}
else
{
lean_object* v_reuseFailAlloc_5458_; 
v_reuseFailAlloc_5458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5458_, 0, v_a_5451_);
lean_ctor_set(v_reuseFailAlloc_5458_, 1, v_a_5452_);
v___x_5457_ = v_reuseFailAlloc_5458_;
goto v_reusejp_5456_;
}
v_reusejp_5456_:
{
return v___x_5457_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg___boxed(lean_object* v_f_5460_, lean_object* v_formatterName_5461_, lean_object* v_sepArray_5462_, lean_object* v_a_5463_, lean_object* v_a_5464_){
_start:
{
lean_object* v_res_5465_; 
v_res_5465_ = l_Lean_Fmt_fmtTSepArrayWith___redArg(v_f_5460_, v_formatterName_5461_, v_sepArray_5462_, v_a_5463_, v_a_5464_);
lean_dec_ref(v_a_5463_);
return v_res_5465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith(lean_object* v_ks_5466_, lean_object* v_sep_5467_, lean_object* v_f_5468_, lean_object* v_formatterName_5469_, lean_object* v_sepArray_5470_, lean_object* v_a_5471_, lean_object* v_a_5472_){
_start:
{
lean_object* v___x_5473_; 
v___x_5473_ = l_Lean_Fmt_fmtTSepArrayWith___redArg(v_f_5468_, v_formatterName_5469_, v_sepArray_5470_, v_a_5471_, v_a_5472_);
return v___x_5473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___boxed(lean_object* v_ks_5474_, lean_object* v_sep_5475_, lean_object* v_f_5476_, lean_object* v_formatterName_5477_, lean_object* v_sepArray_5478_, lean_object* v_a_5479_, lean_object* v_a_5480_){
_start:
{
lean_object* v_res_5481_; 
v_res_5481_ = l_Lean_Fmt_fmtTSepArrayWith(v_ks_5474_, v_sep_5475_, v_f_5476_, v_formatterName_5477_, v_sepArray_5478_, v_a_5479_, v_a_5480_);
lean_dec_ref(v_a_5479_);
lean_dec_ref(v_sep_5475_);
lean_dec(v_ks_5474_);
return v_res_5481_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(uint8_t v___x_5482_, lean_object* v___x_5483_, lean_object* v___x_5484_, lean_object* v___x_5485_, lean_object* v_a_5486_, lean_object* v_b_5487_){
_start:
{
lean_object* v___x_5488_; uint8_t v_decide_5489_; 
v___x_5488_ = lean_nat_sub(v___x_5483_, v___x_5484_);
v_decide_5489_ = lean_nat_dec_eq(v_a_5486_, v___x_5488_);
lean_dec(v___x_5488_);
if (v_decide_5489_ == 0)
{
uint32_t v___x_5490_; lean_object* v___x_5491_; uint32_t v___x_5492_; uint8_t v___x_5493_; 
v___x_5490_ = 10;
v___x_5491_ = lean_nat_add(v___x_5484_, v_a_5486_);
v___x_5492_ = lean_string_utf8_get_fast(v___x_5485_, v___x_5491_);
v___x_5493_ = lean_uint32_dec_eq(v___x_5492_, v___x_5490_);
if (v___x_5493_ == 0)
{
lean_object* v___x_5494_; lean_object* v___x_5495_; 
lean_dec(v_a_5486_);
v___x_5494_ = lean_string_utf8_next_fast(v___x_5485_, v___x_5491_);
lean_dec(v___x_5491_);
v___x_5495_ = lean_nat_sub(v___x_5494_, v___x_5484_);
v_a_5486_ = v___x_5495_;
goto _start;
}
else
{
lean_object* v___x_5497_; lean_object* v___x_5498_; lean_object* v___x_5499_; 
v___x_5497_ = lean_string_utf8_next_fast(v___x_5485_, v___x_5491_);
v___x_5498_ = lean_nat_sub(v___x_5497_, v___x_5491_);
lean_dec(v___x_5491_);
v___x_5499_ = lean_nat_add(v_a_5486_, v___x_5498_);
lean_dec(v___x_5498_);
lean_dec(v_a_5486_);
if (v___x_5482_ == 0)
{
v_a_5486_ = v___x_5499_;
goto _start;
}
else
{
lean_object* v___x_5501_; lean_object* v___x_5502_; 
v___x_5501_ = lean_unsigned_to_nat(1u);
v___x_5502_ = lean_nat_add(v_b_5487_, v___x_5501_);
lean_dec(v_b_5487_);
v_a_5486_ = v___x_5499_;
v_b_5487_ = v___x_5502_;
goto _start;
}
}
}
else
{
lean_dec(v_a_5486_);
return v_b_5487_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg___boxed(lean_object* v___x_5504_, lean_object* v___x_5505_, lean_object* v___x_5506_, lean_object* v___x_5507_, lean_object* v_a_5508_, lean_object* v_b_5509_){
_start:
{
uint8_t v___x_2013__boxed_5510_; lean_object* v_res_5511_; 
v___x_2013__boxed_5510_ = lean_unbox(v___x_5504_);
v_res_5511_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_2013__boxed_5510_, v___x_5505_, v___x_5506_, v___x_5507_, v_a_5508_, v_b_5509_);
lean_dec_ref(v___x_5507_);
lean_dec(v___x_5506_);
lean_dec(v___x_5505_);
return v_res_5511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0(lean_object* v_maxNewlines_5514_, lean_object* v_minNewlines_5515_, lean_object* v_leadingTk_5516_, lean_object* v_leading_5517_, lean_object* v___y_5518_, lean_object* v___y_5519_){
_start:
{
lean_object* v___y_5527_; lean_object* v___y_5538_; lean_object* v_str_5540_; lean_object* v_startPos_5541_; lean_object* v_stopPos_5542_; uint8_t v___x_5543_; 
v_str_5540_ = lean_ctor_get(v_leading_5517_, 0);
v_startPos_5541_ = lean_ctor_get(v_leading_5517_, 1);
v_stopPos_5542_ = lean_ctor_get(v_leading_5517_, 2);
v___x_5543_ = lean_string_is_valid_pos(v_str_5540_, v_startPos_5541_);
if (v___x_5543_ == 0)
{
lean_dec(v_minNewlines_5515_);
lean_dec(v_maxNewlines_5514_);
goto v___jp_5520_;
}
else
{
uint8_t v___x_5544_; 
v___x_5544_ = lean_string_is_valid_pos(v_str_5540_, v_stopPos_5542_);
if (v___x_5544_ == 0)
{
lean_dec(v_minNewlines_5515_);
lean_dec(v_maxNewlines_5514_);
goto v___jp_5520_;
}
else
{
uint8_t v___x_5545_; 
v___x_5545_ = lean_nat_dec_le(v_startPos_5541_, v_stopPos_5542_);
if (v___x_5545_ == 0)
{
lean_dec(v_minNewlines_5515_);
lean_dec(v_maxNewlines_5514_);
goto v___jp_5520_;
}
else
{
lean_object* v_searcher_5546_; lean_object* v_numNewlines_5547_; uint8_t v___x_5548_; 
lean_dec(v_leadingTk_5516_);
v_searcher_5546_ = lean_unsigned_to_nat(0u);
v_numNewlines_5547_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5545_, v_stopPos_5542_, v_startPos_5541_, v_str_5540_, v_searcher_5546_, v_searcher_5546_);
v___x_5548_ = lean_nat_dec_le(v_numNewlines_5547_, v_minNewlines_5515_);
if (v___x_5548_ == 0)
{
lean_dec(v_minNewlines_5515_);
v___y_5538_ = v_numNewlines_5547_;
goto v___jp_5537_;
}
else
{
lean_dec(v_numNewlines_5547_);
v___y_5538_ = v_minNewlines_5515_;
goto v___jp_5537_;
}
}
}
}
v___jp_5520_:
{
lean_object* v___x_5521_; lean_object* v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5524_; lean_object* v___x_5525_; 
v___x_5521_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_5522_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_5523_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5523_, 0, v_leadingTk_5516_);
lean_ctor_set(v___x_5523_, 1, v___x_5521_);
lean_ctor_set(v___x_5523_, 2, v___x_5522_);
v___x_5524_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5524_, 0, v___x_5523_);
v___x_5525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5525_, 0, v___x_5524_);
lean_ctor_set(v___x_5525_, 1, v___y_5519_);
return v___x_5525_;
}
v___jp_5526_:
{
lean_object* v___x_5528_; lean_object* v_nls_5529_; lean_object* v___x_5530_; lean_object* v___x_5531_; lean_object* v___x_5532_; lean_object* v___x_5533_; lean_object* v___x_5534_; lean_object* v___x_5535_; lean_object* v___x_5536_; 
v___x_5528_ = l_Lean_Fmt_TaggedDoc_hardNl;
v_nls_5529_ = lean_mk_array(v___y_5527_, v___x_5528_);
v___x_5530_ = l_Lean_Fmt_TaggedDoc_join(v_nls_5529_);
v___x_5531_ = lean_box(0);
v___x_5532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5532_, 0, v___x_5530_);
lean_ctor_set(v___x_5532_, 1, v___x_5531_);
v___x_5533_ = lean_unsigned_to_nat(1u);
v___x_5534_ = lean_mk_empty_array_with_capacity(v___x_5533_);
v___x_5535_ = lean_array_push(v___x_5534_, v___x_5532_);
v___x_5536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5536_, 0, v___x_5535_);
lean_ctor_set(v___x_5536_, 1, v___y_5519_);
return v___x_5536_;
}
v___jp_5537_:
{
uint8_t v___x_5539_; 
v___x_5539_ = lean_nat_dec_le(v___y_5538_, v_maxNewlines_5514_);
if (v___x_5539_ == 0)
{
lean_dec(v___y_5538_);
v___y_5527_ = v_maxNewlines_5514_;
goto v___jp_5526_;
}
else
{
lean_dec(v_maxNewlines_5514_);
v___y_5527_ = v___y_5538_;
goto v___jp_5526_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___boxed(lean_object* v_maxNewlines_5549_, lean_object* v_minNewlines_5550_, lean_object* v_leadingTk_5551_, lean_object* v_leading_5552_, lean_object* v___y_5553_, lean_object* v___y_5554_){
_start:
{
lean_object* v_res_5555_; 
v_res_5555_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0(v_maxNewlines_5549_, v_minNewlines_5550_, v_leadingTk_5551_, v_leading_5552_, v___y_5553_, v___y_5554_);
lean_dec_ref(v___y_5553_);
lean_dec_ref(v_leading_5552_);
return v_res_5555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines(lean_object* v_stx_5556_, lean_object* v_minNewlines_5557_, lean_object* v_maxNewlines_5558_, lean_object* v_a_5559_, lean_object* v_a_5560_){
_start:
{
lean_object* v___f_5561_; lean_object* v___x_5562_; 
v___f_5561_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___boxed), 6, 2);
lean_closure_set(v___f_5561_, 0, v_maxNewlines_5558_);
lean_closure_set(v___f_5561_, 1, v_minNewlines_5557_);
v___x_5562_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_5556_, v___f_5561_, v_a_5559_, v_a_5560_);
return v___x_5562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___boxed(lean_object* v_stx_5563_, lean_object* v_minNewlines_5564_, lean_object* v_maxNewlines_5565_, lean_object* v_a_5566_, lean_object* v_a_5567_){
_start:
{
lean_object* v_res_5568_; 
v_res_5568_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlines(v_stx_5563_, v_minNewlines_5564_, v_maxNewlines_5565_, v_a_5566_, v_a_5567_);
lean_dec_ref(v_a_5566_);
return v_res_5568_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0(uint8_t v___x_5569_, lean_object* v___x_5570_, lean_object* v___x_5571_, lean_object* v___x_5572_, lean_object* v___x_5573_, lean_object* v_inst_5574_, lean_object* v_R_5575_, lean_object* v_a_5576_, lean_object* v_b_5577_, lean_object* v_c_5578_){
_start:
{
lean_object* v___x_5579_; 
v___x_5579_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5569_, v___x_5570_, v___x_5571_, v___x_5573_, v_a_5576_, v_b_5577_);
return v___x_5579_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___boxed(lean_object* v___x_5580_, lean_object* v___x_5581_, lean_object* v___x_5582_, lean_object* v___x_5583_, lean_object* v___x_5584_, lean_object* v_inst_5585_, lean_object* v_R_5586_, lean_object* v_a_5587_, lean_object* v_b_5588_, lean_object* v_c_5589_){
_start:
{
uint8_t v___x_2122__boxed_5590_; lean_object* v_res_5591_; 
v___x_2122__boxed_5590_ = lean_unbox(v___x_5580_);
v_res_5591_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0(v___x_2122__boxed_5590_, v___x_5581_, v___x_5582_, v___x_5583_, v___x_5584_, v_inst_5585_, v_R_5586_, v_a_5587_, v_b_5588_, v_c_5589_);
lean_dec_ref(v___x_5584_);
lean_dec_ref(v___x_5583_);
lean_dec(v___x_5582_);
lean_dec(v___x_5581_);
return v_res_5591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0(lean_object* v_maxNewlines_5592_, lean_object* v_minNewlines_5593_, lean_object* v_trailingTk_5594_, lean_object* v_trailing_5595_, lean_object* v___y_5596_, lean_object* v___y_5597_){
_start:
{
lean_object* v___y_5605_; lean_object* v___y_5616_; lean_object* v_str_5618_; lean_object* v_startPos_5619_; lean_object* v_stopPos_5620_; uint8_t v___x_5621_; 
v_str_5618_ = lean_ctor_get(v_trailing_5595_, 0);
v_startPos_5619_ = lean_ctor_get(v_trailing_5595_, 1);
v_stopPos_5620_ = lean_ctor_get(v_trailing_5595_, 2);
v___x_5621_ = lean_string_is_valid_pos(v_str_5618_, v_startPos_5619_);
if (v___x_5621_ == 0)
{
lean_dec(v_minNewlines_5593_);
lean_dec(v_maxNewlines_5592_);
goto v___jp_5598_;
}
else
{
uint8_t v___x_5622_; 
v___x_5622_ = lean_string_is_valid_pos(v_str_5618_, v_stopPos_5620_);
if (v___x_5622_ == 0)
{
lean_dec(v_minNewlines_5593_);
lean_dec(v_maxNewlines_5592_);
goto v___jp_5598_;
}
else
{
uint8_t v___x_5623_; 
v___x_5623_ = lean_nat_dec_le(v_startPos_5619_, v_stopPos_5620_);
if (v___x_5623_ == 0)
{
lean_dec(v_minNewlines_5593_);
lean_dec(v_maxNewlines_5592_);
goto v___jp_5598_;
}
else
{
lean_object* v_searcher_5624_; lean_object* v_numNewlines_5625_; uint8_t v___x_5626_; 
lean_dec(v_trailingTk_5594_);
v_searcher_5624_ = lean_unsigned_to_nat(0u);
v_numNewlines_5625_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5623_, v_stopPos_5620_, v_startPos_5619_, v_str_5618_, v_searcher_5624_, v_searcher_5624_);
v___x_5626_ = lean_nat_dec_le(v_numNewlines_5625_, v_minNewlines_5593_);
if (v___x_5626_ == 0)
{
lean_dec(v_minNewlines_5593_);
v___y_5616_ = v_numNewlines_5625_;
goto v___jp_5615_;
}
else
{
lean_dec(v_numNewlines_5625_);
v___y_5616_ = v_minNewlines_5593_;
goto v___jp_5615_;
}
}
}
}
v___jp_5598_:
{
lean_object* v___x_5599_; lean_object* v___x_5600_; lean_object* v___x_5601_; lean_object* v___x_5602_; lean_object* v___x_5603_; 
v___x_5599_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_5600_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_5601_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5601_, 0, v_trailingTk_5594_);
lean_ctor_set(v___x_5601_, 1, v___x_5599_);
lean_ctor_set(v___x_5601_, 2, v___x_5600_);
v___x_5602_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5602_, 0, v___x_5601_);
v___x_5603_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5603_, 0, v___x_5602_);
lean_ctor_set(v___x_5603_, 1, v___y_5597_);
return v___x_5603_;
}
v___jp_5604_:
{
lean_object* v___x_5606_; lean_object* v_nls_5607_; lean_object* v___x_5608_; lean_object* v___x_5609_; lean_object* v___x_5610_; lean_object* v___x_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; lean_object* v___x_5614_; 
v___x_5606_ = l_Lean_Fmt_TaggedDoc_hardNl;
v_nls_5607_ = lean_mk_array(v___y_5605_, v___x_5606_);
v___x_5608_ = l_Lean_Fmt_TaggedDoc_join(v_nls_5607_);
v___x_5609_ = lean_box(0);
v___x_5610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5610_, 0, v___x_5608_);
lean_ctor_set(v___x_5610_, 1, v___x_5609_);
v___x_5611_ = lean_unsigned_to_nat(1u);
v___x_5612_ = lean_mk_empty_array_with_capacity(v___x_5611_);
v___x_5613_ = lean_array_push(v___x_5612_, v___x_5610_);
v___x_5614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5614_, 0, v___x_5613_);
lean_ctor_set(v___x_5614_, 1, v___y_5597_);
return v___x_5614_;
}
v___jp_5615_:
{
uint8_t v___x_5617_; 
v___x_5617_ = lean_nat_dec_le(v___y_5616_, v_maxNewlines_5592_);
if (v___x_5617_ == 0)
{
lean_dec(v___y_5616_);
v___y_5605_ = v_maxNewlines_5592_;
goto v___jp_5604_;
}
else
{
lean_dec(v_maxNewlines_5592_);
v___y_5605_ = v___y_5616_;
goto v___jp_5604_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0___boxed(lean_object* v_maxNewlines_5627_, lean_object* v_minNewlines_5628_, lean_object* v_trailingTk_5629_, lean_object* v_trailing_5630_, lean_object* v___y_5631_, lean_object* v___y_5632_){
_start:
{
lean_object* v_res_5633_; 
v_res_5633_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0(v_maxNewlines_5627_, v_minNewlines_5628_, v_trailingTk_5629_, v_trailing_5630_, v___y_5631_, v___y_5632_);
lean_dec_ref(v___y_5631_);
lean_dec_ref(v_trailing_5630_);
return v_res_5633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines(lean_object* v_stx_5634_, lean_object* v_minNewlines_5635_, lean_object* v_maxNewlines_5636_, lean_object* v_a_5637_, lean_object* v_a_5638_){
_start:
{
lean_object* v___f_5639_; lean_object* v___x_5640_; 
v___f_5639_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0___boxed), 6, 2);
lean_closure_set(v___f_5639_, 0, v_maxNewlines_5636_);
lean_closure_set(v___f_5639_, 1, v_minNewlines_5635_);
v___x_5640_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_5634_, v___f_5639_, v_a_5637_, v_a_5638_);
return v___x_5640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___boxed(lean_object* v_stx_5641_, lean_object* v_minNewlines_5642_, lean_object* v_maxNewlines_5643_, lean_object* v_a_5644_, lean_object* v_a_5645_){
_start:
{
lean_object* v_res_5646_; 
v_res_5646_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines(v_stx_5641_, v_minNewlines_5642_, v_maxNewlines_5643_, v_a_5644_, v_a_5645_);
lean_dec_ref(v_a_5644_);
return v_res_5646_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(lean_object* v_b_5647_, lean_object* v_a_5648_, lean_object* v_trailingDoc_5649_, lean_object* v___y_5650_, lean_object* v___y_5651_){
_start:
{
lean_object* v___y_5653_; uint8_t v___x_5657_; 
v___x_5657_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_5648_);
if (v___x_5657_ == 0)
{
uint8_t v___x_5658_; 
v___x_5658_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_trailingDoc_5649_);
if (v___x_5658_ == 0)
{
lean_object* v_doc_5659_; lean_object* v_doc_5660_; uint8_t v___x_5661_; 
v_doc_5659_ = lean_ctor_get(v_a_5648_, 0);
lean_inc(v_doc_5659_);
lean_dec_ref(v_a_5648_);
v_doc_5660_ = lean_ctor_get(v_trailingDoc_5649_, 0);
lean_inc(v_doc_5660_);
lean_dec_ref(v_trailingDoc_5649_);
v___x_5661_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_5659_);
if (v___x_5661_ == 0)
{
uint8_t v___x_5662_; 
v___x_5662_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_5660_);
if (v___x_5662_ == 0)
{
lean_object* v___x_5663_; lean_object* v___x_5664_; 
v___x_5663_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_5659_, v_doc_5660_);
v___x_5664_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_5663_);
v___y_5653_ = v___x_5664_;
goto v___jp_5652_;
}
else
{
lean_object* v___x_5665_; 
lean_dec(v_doc_5660_);
v___x_5665_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_5659_);
v___y_5653_ = v___x_5665_;
goto v___jp_5652_;
}
}
else
{
lean_object* v___x_5666_; 
lean_dec(v_doc_5659_);
v___x_5666_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_5660_);
v___y_5653_ = v___x_5666_;
goto v___jp_5652_;
}
}
else
{
lean_dec_ref(v_trailingDoc_5649_);
v___y_5653_ = v_a_5648_;
goto v___jp_5652_;
}
}
else
{
lean_dec_ref(v_a_5648_);
v___y_5653_ = v_trailingDoc_5649_;
goto v___jp_5652_;
}
v___jp_5652_:
{
lean_object* v___x_5654_; lean_object* v___x_5655_; lean_object* v___x_5656_; 
v___x_5654_ = lean_array_push(v_b_5647_, v___y_5653_);
v___x_5655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5655_, 0, v___x_5654_);
v___x_5656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5656_, 0, v___x_5655_);
lean_ctor_set(v___x_5656_, 1, v___y_5651_);
return v___x_5656_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0___boxed(lean_object* v_b_5667_, lean_object* v_a_5668_, lean_object* v_trailingDoc_5669_, lean_object* v___y_5670_, lean_object* v___y_5671_){
_start:
{
lean_object* v_res_5672_; 
v_res_5672_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5667_, v_a_5668_, v_trailingDoc_5669_, v___y_5670_, v___y_5671_);
lean_dec_ref(v___y_5670_);
return v_res_5672_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(lean_object* v_upperBound_5673_, lean_object* v_stxs_5674_, lean_object* v___x_5675_, lean_object* v_a_5676_, lean_object* v_b_5677_, lean_object* v___y_5678_, lean_object* v___y_5679_){
_start:
{
uint8_t v___x_5680_; 
v___x_5680_ = lean_nat_dec_lt(v_a_5676_, v_upperBound_5673_);
if (v___x_5680_ == 0)
{
lean_object* v___x_5681_; 
lean_dec(v_a_5676_);
v___x_5681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5681_, 0, v_b_5677_);
lean_ctor_set(v___x_5681_, 1, v___y_5679_);
return v___x_5681_;
}
else
{
lean_object* v___x_5682_; lean_object* v___x_5683_; 
v___x_5682_ = lean_array_fget_borrowed(v_stxs_5674_, v_a_5676_);
lean_inc(v___x_5682_);
v___x_5683_ = l_Lean_Fmt_fmt(v___x_5682_, v___y_5678_, v___y_5679_);
if (lean_obj_tag(v___x_5683_) == 0)
{
lean_object* v_a_5684_; lean_object* v_a_5685_; lean_object* v___x_5686_; lean_object* v___y_5688_; lean_object* v___x_5713_; uint8_t v___x_5714_; 
v_a_5684_ = lean_ctor_get(v___x_5683_, 0);
lean_inc(v_a_5684_);
v_a_5685_ = lean_ctor_get(v___x_5683_, 1);
lean_inc(v_a_5685_);
lean_dec_ref_known(v___x_5683_, 2);
v___x_5686_ = lean_unsigned_to_nat(1u);
v___x_5713_ = lean_nat_sub(v___x_5675_, v___x_5686_);
v___x_5714_ = lean_nat_dec_lt(v_a_5676_, v___x_5713_);
lean_dec(v___x_5713_);
if (v___x_5714_ == 0)
{
lean_object* v___x_5715_; lean_object* v___x_5716_; 
v___x_5715_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5716_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5677_, v_a_5684_, v___x_5715_, v___y_5678_, v_a_5685_);
v___y_5688_ = v___x_5716_;
goto v___jp_5687_;
}
else
{
lean_object* v___x_5717_; lean_object* v___x_5718_; 
v___x_5717_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_5682_);
v___x_5718_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines(v___x_5682_, v___x_5686_, v___x_5717_, v___y_5678_, v_a_5685_);
if (lean_obj_tag(v___x_5718_) == 0)
{
lean_object* v_a_5719_; lean_object* v_a_5720_; lean_object* v___x_5721_; 
v_a_5719_ = lean_ctor_get(v___x_5718_, 0);
lean_inc(v_a_5719_);
v_a_5720_ = lean_ctor_get(v___x_5718_, 1);
lean_inc(v_a_5720_);
lean_dec_ref_known(v___x_5718_, 2);
v___x_5721_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5677_, v_a_5684_, v_a_5719_, v___y_5678_, v_a_5720_);
v___y_5688_ = v___x_5721_;
goto v___jp_5687_;
}
else
{
lean_object* v_a_5722_; lean_object* v_a_5723_; lean_object* v___x_5725_; uint8_t v_isShared_5726_; uint8_t v_isSharedCheck_5730_; 
lean_dec(v_a_5684_);
lean_dec_ref(v_b_5677_);
lean_dec(v_a_5676_);
v_a_5722_ = lean_ctor_get(v___x_5718_, 0);
v_a_5723_ = lean_ctor_get(v___x_5718_, 1);
v_isSharedCheck_5730_ = !lean_is_exclusive(v___x_5718_);
if (v_isSharedCheck_5730_ == 0)
{
v___x_5725_ = v___x_5718_;
v_isShared_5726_ = v_isSharedCheck_5730_;
goto v_resetjp_5724_;
}
else
{
lean_inc(v_a_5723_);
lean_inc(v_a_5722_);
lean_dec(v___x_5718_);
v___x_5725_ = lean_box(0);
v_isShared_5726_ = v_isSharedCheck_5730_;
goto v_resetjp_5724_;
}
v_resetjp_5724_:
{
lean_object* v___x_5728_; 
if (v_isShared_5726_ == 0)
{
v___x_5728_ = v___x_5725_;
goto v_reusejp_5727_;
}
else
{
lean_object* v_reuseFailAlloc_5729_; 
v_reuseFailAlloc_5729_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5729_, 0, v_a_5722_);
lean_ctor_set(v_reuseFailAlloc_5729_, 1, v_a_5723_);
v___x_5728_ = v_reuseFailAlloc_5729_;
goto v_reusejp_5727_;
}
v_reusejp_5727_:
{
return v___x_5728_;
}
}
}
}
v___jp_5687_:
{
if (lean_obj_tag(v___y_5688_) == 0)
{
lean_object* v_a_5689_; 
v_a_5689_ = lean_ctor_get(v___y_5688_, 0);
lean_inc(v_a_5689_);
if (lean_obj_tag(v_a_5689_) == 0)
{
lean_object* v_a_5690_; lean_object* v___x_5692_; uint8_t v_isShared_5693_; uint8_t v_isSharedCheck_5698_; 
lean_dec(v_a_5676_);
v_a_5690_ = lean_ctor_get(v___y_5688_, 1);
v_isSharedCheck_5698_ = !lean_is_exclusive(v___y_5688_);
if (v_isSharedCheck_5698_ == 0)
{
lean_object* v_unused_5699_; 
v_unused_5699_ = lean_ctor_get(v___y_5688_, 0);
lean_dec(v_unused_5699_);
v___x_5692_ = v___y_5688_;
v_isShared_5693_ = v_isSharedCheck_5698_;
goto v_resetjp_5691_;
}
else
{
lean_inc(v_a_5690_);
lean_dec(v___y_5688_);
v___x_5692_ = lean_box(0);
v_isShared_5693_ = v_isSharedCheck_5698_;
goto v_resetjp_5691_;
}
v_resetjp_5691_:
{
lean_object* v_a_5694_; lean_object* v___x_5696_; 
v_a_5694_ = lean_ctor_get(v_a_5689_, 0);
lean_inc(v_a_5694_);
lean_dec_ref_known(v_a_5689_, 1);
if (v_isShared_5693_ == 0)
{
lean_ctor_set(v___x_5692_, 0, v_a_5694_);
v___x_5696_ = v___x_5692_;
goto v_reusejp_5695_;
}
else
{
lean_object* v_reuseFailAlloc_5697_; 
v_reuseFailAlloc_5697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5697_, 0, v_a_5694_);
lean_ctor_set(v_reuseFailAlloc_5697_, 1, v_a_5690_);
v___x_5696_ = v_reuseFailAlloc_5697_;
goto v_reusejp_5695_;
}
v_reusejp_5695_:
{
return v___x_5696_;
}
}
}
else
{
lean_object* v_a_5700_; lean_object* v_a_5701_; lean_object* v___x_5702_; 
v_a_5700_ = lean_ctor_get(v___y_5688_, 1);
lean_inc(v_a_5700_);
lean_dec_ref_known(v___y_5688_, 2);
v_a_5701_ = lean_ctor_get(v_a_5689_, 0);
lean_inc(v_a_5701_);
lean_dec_ref_known(v_a_5689_, 1);
v___x_5702_ = lean_nat_add(v_a_5676_, v___x_5686_);
lean_dec(v_a_5676_);
v_a_5676_ = v___x_5702_;
v_b_5677_ = v_a_5701_;
v___y_5679_ = v_a_5700_;
goto _start;
}
}
else
{
lean_object* v_a_5704_; lean_object* v_a_5705_; lean_object* v___x_5707_; uint8_t v_isShared_5708_; uint8_t v_isSharedCheck_5712_; 
lean_dec(v_a_5676_);
v_a_5704_ = lean_ctor_get(v___y_5688_, 0);
v_a_5705_ = lean_ctor_get(v___y_5688_, 1);
v_isSharedCheck_5712_ = !lean_is_exclusive(v___y_5688_);
if (v_isSharedCheck_5712_ == 0)
{
v___x_5707_ = v___y_5688_;
v_isShared_5708_ = v_isSharedCheck_5712_;
goto v_resetjp_5706_;
}
else
{
lean_inc(v_a_5705_);
lean_inc(v_a_5704_);
lean_dec(v___y_5688_);
v___x_5707_ = lean_box(0);
v_isShared_5708_ = v_isSharedCheck_5712_;
goto v_resetjp_5706_;
}
v_resetjp_5706_:
{
lean_object* v___x_5710_; 
if (v_isShared_5708_ == 0)
{
v___x_5710_ = v___x_5707_;
goto v_reusejp_5709_;
}
else
{
lean_object* v_reuseFailAlloc_5711_; 
v_reuseFailAlloc_5711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5711_, 0, v_a_5704_);
lean_ctor_set(v_reuseFailAlloc_5711_, 1, v_a_5705_);
v___x_5710_ = v_reuseFailAlloc_5711_;
goto v_reusejp_5709_;
}
v_reusejp_5709_:
{
return v___x_5710_;
}
}
}
}
}
else
{
lean_object* v_a_5731_; lean_object* v_a_5732_; lean_object* v___x_5734_; uint8_t v_isShared_5735_; uint8_t v_isSharedCheck_5739_; 
lean_dec_ref(v_b_5677_);
lean_dec(v_a_5676_);
v_a_5731_ = lean_ctor_get(v___x_5683_, 0);
v_a_5732_ = lean_ctor_get(v___x_5683_, 1);
v_isSharedCheck_5739_ = !lean_is_exclusive(v___x_5683_);
if (v_isSharedCheck_5739_ == 0)
{
v___x_5734_ = v___x_5683_;
v_isShared_5735_ = v_isSharedCheck_5739_;
goto v_resetjp_5733_;
}
else
{
lean_inc(v_a_5732_);
lean_inc(v_a_5731_);
lean_dec(v___x_5683_);
v___x_5734_ = lean_box(0);
v_isShared_5735_ = v_isSharedCheck_5739_;
goto v_resetjp_5733_;
}
v_resetjp_5733_:
{
lean_object* v___x_5737_; 
if (v_isShared_5735_ == 0)
{
v___x_5737_ = v___x_5734_;
goto v_reusejp_5736_;
}
else
{
lean_object* v_reuseFailAlloc_5738_; 
v_reuseFailAlloc_5738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5738_, 0, v_a_5731_);
lean_ctor_set(v_reuseFailAlloc_5738_, 1, v_a_5732_);
v___x_5737_ = v_reuseFailAlloc_5738_;
goto v_reusejp_5736_;
}
v_reusejp_5736_:
{
return v___x_5737_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___boxed(lean_object* v_upperBound_5740_, lean_object* v_stxs_5741_, lean_object* v___x_5742_, lean_object* v_a_5743_, lean_object* v_b_5744_, lean_object* v___y_5745_, lean_object* v___y_5746_){
_start:
{
lean_object* v_res_5747_; 
v_res_5747_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v_upperBound_5740_, v_stxs_5741_, v___x_5742_, v_a_5743_, v_b_5744_, v___y_5745_, v___y_5746_);
lean_dec_ref(v___y_5745_);
lean_dec(v___x_5742_);
lean_dec_ref(v_stxs_5741_);
lean_dec(v_upperBound_5740_);
return v_res_5747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines(lean_object* v_stxs_5750_, lean_object* v_a_5751_, lean_object* v_a_5752_){
_start:
{
lean_object* v___x_5753_; lean_object* v___x_5754_; uint8_t v___x_5755_; 
v___x_5753_ = lean_array_get_size(v_stxs_5750_);
v___x_5754_ = lean_unsigned_to_nat(1u);
v___x_5755_ = lean_nat_dec_eq(v___x_5753_, v___x_5754_);
if (v___x_5755_ == 0)
{
lean_object* v___x_5756_; lean_object* v_acc_5757_; lean_object* v___x_5758_; 
v___x_5756_ = lean_unsigned_to_nat(0u);
v_acc_5757_ = ((lean_object*)(l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0));
v___x_5758_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v___x_5753_, v_stxs_5750_, v___x_5753_, v___x_5756_, v_acc_5757_, v_a_5751_, v_a_5752_);
if (lean_obj_tag(v___x_5758_) == 0)
{
lean_object* v_a_5759_; lean_object* v_a_5760_; lean_object* v___x_5762_; uint8_t v_isShared_5763_; uint8_t v_isSharedCheck_5768_; 
v_a_5759_ = lean_ctor_get(v___x_5758_, 0);
v_a_5760_ = lean_ctor_get(v___x_5758_, 1);
v_isSharedCheck_5768_ = !lean_is_exclusive(v___x_5758_);
if (v_isSharedCheck_5768_ == 0)
{
v___x_5762_ = v___x_5758_;
v_isShared_5763_ = v_isSharedCheck_5768_;
goto v_resetjp_5761_;
}
else
{
lean_inc(v_a_5760_);
lean_inc(v_a_5759_);
lean_dec(v___x_5758_);
v___x_5762_ = lean_box(0);
v_isShared_5763_ = v_isSharedCheck_5768_;
goto v_resetjp_5761_;
}
v_resetjp_5761_:
{
lean_object* v___x_5764_; lean_object* v___x_5766_; 
v___x_5764_ = l_Lean_Fmt_TaggedDoc_join(v_a_5759_);
if (v_isShared_5763_ == 0)
{
lean_ctor_set(v___x_5762_, 0, v___x_5764_);
v___x_5766_ = v___x_5762_;
goto v_reusejp_5765_;
}
else
{
lean_object* v_reuseFailAlloc_5767_; 
v_reuseFailAlloc_5767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5767_, 0, v___x_5764_);
lean_ctor_set(v_reuseFailAlloc_5767_, 1, v_a_5760_);
v___x_5766_ = v_reuseFailAlloc_5767_;
goto v_reusejp_5765_;
}
v_reusejp_5765_:
{
return v___x_5766_;
}
}
}
else
{
lean_object* v_a_5769_; lean_object* v_a_5770_; lean_object* v___x_5772_; uint8_t v_isShared_5773_; uint8_t v_isSharedCheck_5777_; 
v_a_5769_ = lean_ctor_get(v___x_5758_, 0);
v_a_5770_ = lean_ctor_get(v___x_5758_, 1);
v_isSharedCheck_5777_ = !lean_is_exclusive(v___x_5758_);
if (v_isSharedCheck_5777_ == 0)
{
v___x_5772_ = v___x_5758_;
v_isShared_5773_ = v_isSharedCheck_5777_;
goto v_resetjp_5771_;
}
else
{
lean_inc(v_a_5770_);
lean_inc(v_a_5769_);
lean_dec(v___x_5758_);
v___x_5772_ = lean_box(0);
v_isShared_5773_ = v_isSharedCheck_5777_;
goto v_resetjp_5771_;
}
v_resetjp_5771_:
{
lean_object* v___x_5775_; 
if (v_isShared_5773_ == 0)
{
v___x_5775_ = v___x_5772_;
goto v_reusejp_5774_;
}
else
{
lean_object* v_reuseFailAlloc_5776_; 
v_reuseFailAlloc_5776_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5776_, 0, v_a_5769_);
lean_ctor_set(v_reuseFailAlloc_5776_, 1, v_a_5770_);
v___x_5775_ = v_reuseFailAlloc_5776_;
goto v_reusejp_5774_;
}
v_reusejp_5774_:
{
return v___x_5775_;
}
}
}
}
else
{
lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; lean_object* v___x_5781_; 
v___x_5778_ = lean_box(0);
v___x_5779_ = lean_unsigned_to_nat(0u);
v___x_5780_ = lean_array_get_borrowed(v___x_5778_, v_stxs_5750_, v___x_5779_);
lean_inc(v___x_5780_);
v___x_5781_ = l_Lean_Fmt_fmt(v___x_5780_, v_a_5751_, v_a_5752_);
return v___x_5781_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___boxed(lean_object* v_stxs_5782_, lean_object* v_a_5783_, lean_object* v_a_5784_){
_start:
{
lean_object* v_res_5785_; 
v_res_5785_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines(v_stxs_5782_, v_a_5783_, v_a_5784_);
lean_dec_ref(v_a_5783_);
lean_dec_ref(v_stxs_5782_);
return v_res_5785_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0(lean_object* v_upperBound_5786_, lean_object* v_stxs_5787_, lean_object* v___x_5788_, lean_object* v_inst_5789_, lean_object* v_R_5790_, lean_object* v_a_5791_, lean_object* v_b_5792_, lean_object* v_c_5793_, lean_object* v___y_5794_, lean_object* v___y_5795_){
_start:
{
lean_object* v___x_5796_; 
v___x_5796_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v_upperBound_5786_, v_stxs_5787_, v___x_5788_, v_a_5791_, v_b_5792_, v___y_5794_, v___y_5795_);
return v___x_5796_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___boxed(lean_object* v_upperBound_5797_, lean_object* v_stxs_5798_, lean_object* v___x_5799_, lean_object* v_inst_5800_, lean_object* v_R_5801_, lean_object* v_a_5802_, lean_object* v_b_5803_, lean_object* v_c_5804_, lean_object* v___y_5805_, lean_object* v___y_5806_){
_start:
{
lean_object* v_res_5807_; 
v_res_5807_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0(v_upperBound_5797_, v_stxs_5798_, v___x_5799_, v_inst_5800_, v_R_5801_, v_a_5802_, v_b_5803_, v_c_5804_, v___y_5805_, v___y_5806_);
lean_dec_ref(v___y_5805_);
lean_dec(v___x_5799_);
lean_dec_ref(v_stxs_5798_);
lean_dec(v_upperBound_5797_);
return v_res_5807_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(lean_object* v_comments_5808_, lean_object* v_out_5809_, lean_object* v_a_5810_){
_start:
{
lean_object* v___x_5811_; uint8_t v___x_5812_; 
v___x_5811_ = lean_array_get_size(v_comments_5808_);
v___x_5812_ = lean_nat_dec_lt(v_a_5810_, v___x_5811_);
if (v___x_5812_ == 0)
{
return v_a_5810_;
}
else
{
lean_object* v___x_5813_; lean_object* v_originalWhitespaceRange_5814_; lean_object* v_stop_5815_; lean_object* v___x_5816_; lean_object* v___x_5817_; uint8_t v___x_5818_; 
v___x_5813_ = lean_array_fget_borrowed(v_comments_5808_, v_a_5810_);
v_originalWhitespaceRange_5814_ = lean_ctor_get(v___x_5813_, 1);
v_stop_5815_ = lean_ctor_get(v_originalWhitespaceRange_5814_, 1);
v___x_5816_ = lean_unsigned_to_nat(1u);
v___x_5817_ = lean_nat_add(v_out_5809_, v___x_5816_);
v___x_5818_ = lean_nat_dec_le(v___x_5817_, v_stop_5815_);
lean_dec(v___x_5817_);
if (v___x_5818_ == 0)
{
lean_object* v___x_5819_; 
v___x_5819_ = lean_nat_add(v_a_5810_, v___x_5816_);
lean_dec(v_a_5810_);
v_a_5810_ = v___x_5819_;
goto _start;
}
else
{
return v_a_5810_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg___boxed(lean_object* v_comments_5821_, lean_object* v_out_5822_, lean_object* v_a_5823_){
_start:
{
lean_object* v_res_5824_; 
v_res_5824_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_5821_, v_out_5822_, v_a_5823_);
lean_dec(v_out_5822_);
lean_dec_ref(v_comments_5821_);
return v_res_5824_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_5825_, lean_object* v_x_5826_){
_start:
{
if (lean_obj_tag(v_x_5826_) == 0)
{
return v_x_5825_;
}
else
{
lean_object* v_key_5827_; lean_object* v_value_5828_; lean_object* v_tail_5829_; lean_object* v___x_5831_; uint8_t v_isShared_5832_; uint8_t v_isSharedCheck_5852_; 
v_key_5827_ = lean_ctor_get(v_x_5826_, 0);
v_value_5828_ = lean_ctor_get(v_x_5826_, 1);
v_tail_5829_ = lean_ctor_get(v_x_5826_, 2);
v_isSharedCheck_5852_ = !lean_is_exclusive(v_x_5826_);
if (v_isSharedCheck_5852_ == 0)
{
v___x_5831_ = v_x_5826_;
v_isShared_5832_ = v_isSharedCheck_5852_;
goto v_resetjp_5830_;
}
else
{
lean_inc(v_tail_5829_);
lean_inc(v_value_5828_);
lean_inc(v_key_5827_);
lean_dec(v_x_5826_);
v___x_5831_ = lean_box(0);
v_isShared_5832_ = v_isSharedCheck_5852_;
goto v_resetjp_5830_;
}
v_resetjp_5830_:
{
lean_object* v___x_5833_; uint64_t v___x_5834_; uint64_t v___x_5835_; uint64_t v___x_5836_; uint64_t v_fold_5837_; uint64_t v___x_5838_; uint64_t v___x_5839_; uint64_t v___x_5840_; size_t v___x_5841_; size_t v___x_5842_; size_t v___x_5843_; size_t v___x_5844_; size_t v___x_5845_; lean_object* v___x_5846_; lean_object* v___x_5848_; 
v___x_5833_ = lean_array_get_size(v_x_5825_);
v___x_5834_ = lean_uint64_of_nat(v_key_5827_);
v___x_5835_ = 32ULL;
v___x_5836_ = lean_uint64_shift_right(v___x_5834_, v___x_5835_);
v_fold_5837_ = lean_uint64_xor(v___x_5834_, v___x_5836_);
v___x_5838_ = 16ULL;
v___x_5839_ = lean_uint64_shift_right(v_fold_5837_, v___x_5838_);
v___x_5840_ = lean_uint64_xor(v_fold_5837_, v___x_5839_);
v___x_5841_ = lean_uint64_to_usize(v___x_5840_);
v___x_5842_ = lean_usize_of_nat(v___x_5833_);
v___x_5843_ = ((size_t)1ULL);
v___x_5844_ = lean_usize_sub(v___x_5842_, v___x_5843_);
v___x_5845_ = lean_usize_land(v___x_5841_, v___x_5844_);
v___x_5846_ = lean_array_uget_borrowed(v_x_5825_, v___x_5845_);
lean_inc(v___x_5846_);
if (v_isShared_5832_ == 0)
{
lean_ctor_set(v___x_5831_, 2, v___x_5846_);
v___x_5848_ = v___x_5831_;
goto v_reusejp_5847_;
}
else
{
lean_object* v_reuseFailAlloc_5851_; 
v_reuseFailAlloc_5851_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5851_, 0, v_key_5827_);
lean_ctor_set(v_reuseFailAlloc_5851_, 1, v_value_5828_);
lean_ctor_set(v_reuseFailAlloc_5851_, 2, v___x_5846_);
v___x_5848_ = v_reuseFailAlloc_5851_;
goto v_reusejp_5847_;
}
v_reusejp_5847_:
{
lean_object* v___x_5849_; 
v___x_5849_ = lean_array_uset(v_x_5825_, v___x_5845_, v___x_5848_);
v_x_5825_ = v___x_5849_;
v_x_5826_ = v_tail_5829_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(lean_object* v_i_5853_, lean_object* v_source_5854_, lean_object* v_target_5855_){
_start:
{
lean_object* v___x_5856_; uint8_t v___x_5857_; 
v___x_5856_ = lean_array_get_size(v_source_5854_);
v___x_5857_ = lean_nat_dec_lt(v_i_5853_, v___x_5856_);
if (v___x_5857_ == 0)
{
lean_dec_ref(v_source_5854_);
lean_dec(v_i_5853_);
return v_target_5855_;
}
else
{
lean_object* v_es_5858_; lean_object* v___x_5859_; lean_object* v_source_5860_; lean_object* v_target_5861_; lean_object* v___x_5862_; lean_object* v___x_5863_; 
v_es_5858_ = lean_array_fget(v_source_5854_, v_i_5853_);
v___x_5859_ = lean_box(0);
v_source_5860_ = lean_array_fset(v_source_5854_, v_i_5853_, v___x_5859_);
v_target_5861_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(v_target_5855_, v_es_5858_);
v___x_5862_ = lean_unsigned_to_nat(1u);
v___x_5863_ = lean_nat_add(v_i_5853_, v___x_5862_);
lean_dec(v_i_5853_);
v_i_5853_ = v___x_5863_;
v_source_5854_ = v_source_5860_;
v_target_5855_ = v_target_5861_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(lean_object* v_data_5865_){
_start:
{
lean_object* v___x_5866_; lean_object* v___x_5867_; lean_object* v_nbuckets_5868_; lean_object* v___x_5869_; lean_object* v___x_5870_; lean_object* v___x_5871_; lean_object* v___x_5872_; lean_object* v___x_5873_; 
v___x_5866_ = lean_array_get_size(v_data_5865_);
v___x_5867_ = lean_unsigned_to_nat(2u);
v_nbuckets_5868_ = lean_nat_mul(v___x_5866_, v___x_5867_);
v___x_5869_ = lean_unsigned_to_nat(0u);
v___x_5870_ = lean_box(0);
v___x_5871_ = lean_mk_array(v_nbuckets_5868_, v___x_5870_);
v___x_5872_ = lean_array_propagate_mark(v_data_5865_, v___x_5871_);
v___x_5873_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(v___x_5869_, v_data_5865_, v___x_5872_);
return v___x_5873_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(lean_object* v_a_5874_, lean_object* v_x_5875_){
_start:
{
if (lean_obj_tag(v_x_5875_) == 0)
{
uint8_t v___x_5876_; 
v___x_5876_ = 0;
return v___x_5876_;
}
else
{
lean_object* v_key_5877_; lean_object* v_tail_5878_; uint8_t v___x_5879_; 
v_key_5877_ = lean_ctor_get(v_x_5875_, 0);
v_tail_5878_ = lean_ctor_get(v_x_5875_, 2);
v___x_5879_ = lean_nat_dec_eq(v_key_5877_, v_a_5874_);
if (v___x_5879_ == 0)
{
v_x_5875_ = v_tail_5878_;
goto _start;
}
else
{
return v___x_5879_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg___boxed(lean_object* v_a_5881_, lean_object* v_x_5882_){
_start:
{
uint8_t v_res_5883_; lean_object* v_r_5884_; 
v_res_5883_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5881_, v_x_5882_);
lean_dec(v_x_5882_);
lean_dec(v_a_5881_);
v_r_5884_ = lean_box(v_res_5883_);
return v_r_5884_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(lean_object* v_x_5887_){
_start:
{
if (lean_obj_tag(v_x_5887_) == 0)
{
lean_object* v___x_5888_; 
v___x_5888_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0___closed__0));
return v___x_5888_;
}
else
{
lean_object* v_val_5889_; lean_object* v___x_5891_; uint8_t v_isShared_5892_; uint8_t v_isSharedCheck_5898_; 
v_val_5889_ = lean_ctor_get(v_x_5887_, 0);
v_isSharedCheck_5898_ = !lean_is_exclusive(v_x_5887_);
if (v_isSharedCheck_5898_ == 0)
{
v___x_5891_ = v_x_5887_;
v_isShared_5892_ = v_isSharedCheck_5898_;
goto v_resetjp_5890_;
}
else
{
lean_inc(v_val_5889_);
lean_dec(v_x_5887_);
v___x_5891_ = lean_box(0);
v_isShared_5892_ = v_isSharedCheck_5898_;
goto v_resetjp_5890_;
}
v_resetjp_5890_:
{
lean_object* v___x_5893_; lean_object* v___x_5894_; lean_object* v___x_5896_; 
v___x_5893_ = lean_unsigned_to_nat(1u);
v___x_5894_ = lean_nat_add(v_val_5889_, v___x_5893_);
lean_dec(v_val_5889_);
if (v_isShared_5892_ == 0)
{
lean_ctor_set(v___x_5891_, 0, v___x_5894_);
v___x_5896_ = v___x_5891_;
goto v_reusejp_5895_;
}
else
{
lean_object* v_reuseFailAlloc_5897_; 
v_reuseFailAlloc_5897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5897_, 0, v___x_5894_);
v___x_5896_ = v_reuseFailAlloc_5897_;
goto v_reusejp_5895_;
}
v_reusejp_5895_:
{
return v___x_5896_;
}
}
}
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0(void){
_start:
{
lean_object* v___x_5899_; lean_object* v___x_5900_; 
v___x_5899_ = lean_box(0);
v___x_5900_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(v___x_5899_);
return v___x_5900_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(lean_object* v_a_5901_, lean_object* v_x_5902_){
_start:
{
if (lean_obj_tag(v_x_5902_) == 0)
{
lean_object* v___x_5903_; lean_object* v_val_5904_; lean_object* v___x_5905_; 
v___x_5903_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0, &l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0_once, _init_l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0);
v_val_5904_ = lean_ctor_get(v___x_5903_, 0);
lean_inc(v_val_5904_);
v___x_5905_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5905_, 0, v_a_5901_);
lean_ctor_set(v___x_5905_, 1, v_val_5904_);
lean_ctor_set(v___x_5905_, 2, v_x_5902_);
return v___x_5905_;
}
else
{
lean_object* v_key_5906_; lean_object* v_value_5907_; lean_object* v_tail_5908_; lean_object* v___x_5910_; uint8_t v_isShared_5911_; uint8_t v_isSharedCheck_5923_; 
v_key_5906_ = lean_ctor_get(v_x_5902_, 0);
v_value_5907_ = lean_ctor_get(v_x_5902_, 1);
v_tail_5908_ = lean_ctor_get(v_x_5902_, 2);
v_isSharedCheck_5923_ = !lean_is_exclusive(v_x_5902_);
if (v_isSharedCheck_5923_ == 0)
{
v___x_5910_ = v_x_5902_;
v_isShared_5911_ = v_isSharedCheck_5923_;
goto v_resetjp_5909_;
}
else
{
lean_inc(v_tail_5908_);
lean_inc(v_value_5907_);
lean_inc(v_key_5906_);
lean_dec(v_x_5902_);
v___x_5910_ = lean_box(0);
v_isShared_5911_ = v_isSharedCheck_5923_;
goto v_resetjp_5909_;
}
v_resetjp_5909_:
{
uint8_t v___x_5912_; 
v___x_5912_ = lean_nat_dec_eq(v_key_5906_, v_a_5901_);
if (v___x_5912_ == 0)
{
lean_object* v_tail_5913_; lean_object* v___x_5915_; 
v_tail_5913_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(v_a_5901_, v_tail_5908_);
if (v_isShared_5911_ == 0)
{
lean_ctor_set(v___x_5910_, 2, v_tail_5913_);
v___x_5915_ = v___x_5910_;
goto v_reusejp_5914_;
}
else
{
lean_object* v_reuseFailAlloc_5916_; 
v_reuseFailAlloc_5916_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5916_, 0, v_key_5906_);
lean_ctor_set(v_reuseFailAlloc_5916_, 1, v_value_5907_);
lean_ctor_set(v_reuseFailAlloc_5916_, 2, v_tail_5913_);
v___x_5915_ = v_reuseFailAlloc_5916_;
goto v_reusejp_5914_;
}
v_reusejp_5914_:
{
return v___x_5915_;
}
}
else
{
lean_object* v___x_5917_; lean_object* v___x_5918_; lean_object* v_val_5919_; lean_object* v___x_5921_; 
lean_dec(v_key_5906_);
v___x_5917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5917_, 0, v_value_5907_);
v___x_5918_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(v___x_5917_);
v_val_5919_ = lean_ctor_get(v___x_5918_, 0);
lean_inc(v_val_5919_);
lean_dec(v___x_5918_);
if (v_isShared_5911_ == 0)
{
lean_ctor_set(v___x_5910_, 1, v_val_5919_);
lean_ctor_set(v___x_5910_, 0, v_a_5901_);
v___x_5921_ = v___x_5910_;
goto v_reusejp_5920_;
}
else
{
lean_object* v_reuseFailAlloc_5922_; 
v_reuseFailAlloc_5922_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5922_, 0, v_a_5901_);
lean_ctor_set(v_reuseFailAlloc_5922_, 1, v_val_5919_);
lean_ctor_set(v_reuseFailAlloc_5922_, 2, v_tail_5908_);
v___x_5921_ = v_reuseFailAlloc_5922_;
goto v_reusejp_5920_;
}
v_reusejp_5920_:
{
return v___x_5921_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1(lean_object* v_m_5924_, lean_object* v_a_5925_){
_start:
{
lean_object* v_size_5926_; lean_object* v_buckets_5927_; lean_object* v___x_5929_; uint8_t v_isShared_5930_; uint8_t v_isSharedCheck_5975_; 
v_size_5926_ = lean_ctor_get(v_m_5924_, 0);
v_buckets_5927_ = lean_ctor_get(v_m_5924_, 1);
v_isSharedCheck_5975_ = !lean_is_exclusive(v_m_5924_);
if (v_isSharedCheck_5975_ == 0)
{
v___x_5929_ = v_m_5924_;
v_isShared_5930_ = v_isSharedCheck_5975_;
goto v_resetjp_5928_;
}
else
{
lean_inc(v_buckets_5927_);
lean_inc(v_size_5926_);
lean_dec(v_m_5924_);
v___x_5929_ = lean_box(0);
v_isShared_5930_ = v_isSharedCheck_5975_;
goto v_resetjp_5928_;
}
v_resetjp_5928_:
{
lean_object* v___x_5931_; uint64_t v___x_5932_; uint64_t v___x_5933_; uint64_t v___x_5934_; uint64_t v_fold_5935_; uint64_t v___x_5936_; uint64_t v___x_5937_; uint64_t v___x_5938_; size_t v___x_5939_; size_t v___x_5940_; size_t v___x_5941_; size_t v___x_5942_; size_t v___x_5943_; lean_object* v_bkt_5944_; uint8_t v___x_5945_; 
v___x_5931_ = lean_array_get_size(v_buckets_5927_);
v___x_5932_ = lean_uint64_of_nat(v_a_5925_);
v___x_5933_ = 32ULL;
v___x_5934_ = lean_uint64_shift_right(v___x_5932_, v___x_5933_);
v_fold_5935_ = lean_uint64_xor(v___x_5932_, v___x_5934_);
v___x_5936_ = 16ULL;
v___x_5937_ = lean_uint64_shift_right(v_fold_5935_, v___x_5936_);
v___x_5938_ = lean_uint64_xor(v_fold_5935_, v___x_5937_);
v___x_5939_ = lean_uint64_to_usize(v___x_5938_);
v___x_5940_ = lean_usize_of_nat(v___x_5931_);
v___x_5941_ = ((size_t)1ULL);
v___x_5942_ = lean_usize_sub(v___x_5940_, v___x_5941_);
v___x_5943_ = lean_usize_land(v___x_5939_, v___x_5942_);
v_bkt_5944_ = lean_array_uget_borrowed(v_buckets_5927_, v___x_5943_);
v___x_5945_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5925_, v_bkt_5944_);
if (v___x_5945_ == 0)
{
lean_object* v___x_5946_; lean_object* v_size_x27_5947_; lean_object* v___x_5948_; lean_object* v_buckets_x27_5949_; lean_object* v___x_5950_; lean_object* v___x_5951_; lean_object* v___x_5952_; lean_object* v___x_5953_; lean_object* v___x_5954_; uint8_t v___x_5955_; 
v___x_5946_ = lean_unsigned_to_nat(1u);
v_size_x27_5947_ = lean_nat_add(v_size_5926_, v___x_5946_);
lean_dec(v_size_5926_);
lean_inc(v_bkt_5944_);
v___x_5948_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5948_, 0, v_a_5925_);
lean_ctor_set(v___x_5948_, 1, v___x_5946_);
lean_ctor_set(v___x_5948_, 2, v_bkt_5944_);
v_buckets_x27_5949_ = lean_array_uset(v_buckets_5927_, v___x_5943_, v___x_5948_);
v___x_5950_ = lean_unsigned_to_nat(4u);
v___x_5951_ = lean_nat_mul(v_size_x27_5947_, v___x_5950_);
v___x_5952_ = lean_unsigned_to_nat(3u);
v___x_5953_ = lean_nat_div(v___x_5951_, v___x_5952_);
lean_dec(v___x_5951_);
v___x_5954_ = lean_array_get_size(v_buckets_x27_5949_);
v___x_5955_ = lean_nat_dec_le(v___x_5953_, v___x_5954_);
lean_dec(v___x_5953_);
if (v___x_5955_ == 0)
{
lean_object* v_val_5956_; lean_object* v___x_5958_; 
v_val_5956_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(v_buckets_x27_5949_);
if (v_isShared_5930_ == 0)
{
lean_ctor_set(v___x_5929_, 1, v_val_5956_);
lean_ctor_set(v___x_5929_, 0, v_size_x27_5947_);
v___x_5958_ = v___x_5929_;
goto v_reusejp_5957_;
}
else
{
lean_object* v_reuseFailAlloc_5959_; 
v_reuseFailAlloc_5959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5959_, 0, v_size_x27_5947_);
lean_ctor_set(v_reuseFailAlloc_5959_, 1, v_val_5956_);
v___x_5958_ = v_reuseFailAlloc_5959_;
goto v_reusejp_5957_;
}
v_reusejp_5957_:
{
return v___x_5958_;
}
}
else
{
lean_object* v___x_5961_; 
if (v_isShared_5930_ == 0)
{
lean_ctor_set(v___x_5929_, 1, v_buckets_x27_5949_);
lean_ctor_set(v___x_5929_, 0, v_size_x27_5947_);
v___x_5961_ = v___x_5929_;
goto v_reusejp_5960_;
}
else
{
lean_object* v_reuseFailAlloc_5962_; 
v_reuseFailAlloc_5962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5962_, 0, v_size_x27_5947_);
lean_ctor_set(v_reuseFailAlloc_5962_, 1, v_buckets_x27_5949_);
v___x_5961_ = v_reuseFailAlloc_5962_;
goto v_reusejp_5960_;
}
v_reusejp_5960_:
{
return v___x_5961_;
}
}
}
else
{
lean_object* v___x_5963_; lean_object* v_buckets_x27_5964_; lean_object* v_bkt_x27_5965_; lean_object* v___y_5967_; uint8_t v___x_5972_; 
lean_inc(v_bkt_5944_);
v___x_5963_ = lean_box(0);
v_buckets_x27_5964_ = lean_array_uset(v_buckets_5927_, v___x_5943_, v___x_5963_);
lean_inc(v_a_5925_);
v_bkt_x27_5965_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(v_a_5925_, v_bkt_5944_);
v___x_5972_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5925_, v_bkt_x27_5965_);
lean_dec(v_a_5925_);
if (v___x_5972_ == 0)
{
lean_object* v___x_5973_; lean_object* v___x_5974_; 
v___x_5973_ = lean_unsigned_to_nat(1u);
v___x_5974_ = lean_nat_sub(v_size_5926_, v___x_5973_);
lean_dec(v_size_5926_);
v___y_5967_ = v___x_5974_;
goto v___jp_5966_;
}
else
{
v___y_5967_ = v_size_5926_;
goto v___jp_5966_;
}
v___jp_5966_:
{
lean_object* v___x_5968_; lean_object* v___x_5970_; 
v___x_5968_ = lean_array_uset(v_buckets_x27_5964_, v___x_5943_, v_bkt_x27_5965_);
if (v_isShared_5930_ == 0)
{
lean_ctor_set(v___x_5929_, 1, v___x_5968_);
lean_ctor_set(v___x_5929_, 0, v___y_5967_);
v___x_5970_ = v___x_5929_;
goto v_reusejp_5969_;
}
else
{
lean_object* v_reuseFailAlloc_5971_; 
v_reuseFailAlloc_5971_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5971_, 0, v___y_5967_);
lean_ctor_set(v_reuseFailAlloc_5971_, 1, v___x_5968_);
v___x_5970_ = v_reuseFailAlloc_5971_;
goto v_reusejp_5969_;
}
v_reusejp_5969_:
{
return v___x_5970_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(lean_object* v_fst_5976_, lean_object* v___x_5977_, lean_object* v_____r_5978_){
_start:
{
lean_object* v___x_5979_; lean_object* v___x_5980_; lean_object* v___x_5981_; 
lean_inc(v___x_5977_);
v___x_5979_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1(v_fst_5976_, v___x_5977_);
v___x_5980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5980_, 0, v___x_5979_);
lean_ctor_set(v___x_5980_, 1, v___x_5977_);
v___x_5981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5981_, 0, v___x_5980_);
return v___x_5981_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(lean_object* v_comments_5982_, lean_object* v_whitespace_5983_, lean_object* v_a_5984_, lean_object* v_b_5985_){
_start:
{
lean_object* v_str_5986_; lean_object* v_startInclusive_5987_; lean_object* v_endExclusive_5988_; lean_object* v___x_5989_; uint8_t v_decide_5990_; 
v_str_5986_ = lean_ctor_get(v_whitespace_5983_, 0);
v_startInclusive_5987_ = lean_ctor_get(v_whitespace_5983_, 1);
v_endExclusive_5988_ = lean_ctor_get(v_whitespace_5983_, 2);
v___x_5989_ = lean_nat_sub(v_endExclusive_5988_, v_startInclusive_5987_);
v_decide_5990_ = lean_nat_dec_eq(v_a_5984_, v___x_5989_);
lean_dec(v___x_5989_);
if (v_decide_5990_ == 0)
{
uint32_t v___x_5991_; lean_object* v___x_5992_; uint32_t v___x_5993_; uint8_t v___x_5994_; 
v___x_5991_ = 10;
v___x_5992_ = lean_nat_add(v_startInclusive_5987_, v_a_5984_);
v___x_5993_ = lean_string_utf8_get_fast(v_str_5986_, v___x_5992_);
v___x_5994_ = lean_uint32_dec_eq(v___x_5993_, v___x_5991_);
if (v___x_5994_ == 0)
{
lean_object* v___x_5995_; lean_object* v___x_5996_; 
lean_dec(v_a_5984_);
v___x_5995_ = lean_string_utf8_next_fast(v_str_5986_, v___x_5992_);
lean_dec(v___x_5992_);
v___x_5996_ = lean_nat_sub(v___x_5995_, v_startInclusive_5987_);
v_a_5984_ = v___x_5996_;
goto _start;
}
else
{
lean_object* v_fst_5998_; lean_object* v_snd_5999_; lean_object* v___x_6001_; uint8_t v_isShared_6002_; uint8_t v_isSharedCheck_6025_; 
v_fst_5998_ = lean_ctor_get(v_b_5985_, 0);
v_snd_5999_ = lean_ctor_get(v_b_5985_, 1);
v_isSharedCheck_6025_ = !lean_is_exclusive(v_b_5985_);
if (v_isSharedCheck_6025_ == 0)
{
v___x_6001_ = v_b_5985_;
v_isShared_6002_ = v_isSharedCheck_6025_;
goto v_resetjp_6000_;
}
else
{
lean_inc(v_snd_5999_);
lean_inc(v_fst_5998_);
lean_dec(v_b_5985_);
v___x_6001_ = lean_box(0);
v_isShared_6002_ = v_isSharedCheck_6025_;
goto v_resetjp_6000_;
}
v_resetjp_6000_:
{
lean_object* v___x_6003_; lean_object* v___x_6004_; lean_object* v___x_6005_; lean_object* v_val_6007_; lean_object* v___x_6011_; lean_object* v___x_6012_; uint8_t v___x_6013_; 
v___x_6003_ = lean_string_utf8_next_fast(v_str_5986_, v___x_5992_);
v___x_6004_ = lean_nat_sub(v___x_6003_, v___x_5992_);
v___x_6005_ = lean_nat_add(v_a_5984_, v___x_6004_);
lean_dec(v___x_6004_);
lean_dec(v_a_5984_);
v___x_6011_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_5982_, v___x_5992_, v_snd_5999_);
v___x_6012_ = lean_array_get_size(v_comments_5982_);
v___x_6013_ = lean_nat_dec_lt(v___x_6011_, v___x_6012_);
if (v___x_6013_ == 0)
{
lean_object* v___x_6014_; lean_object* v___x_6015_; 
lean_del_object(v___x_6001_);
lean_dec(v___x_5992_);
v___x_6014_ = lean_box(0);
v___x_6015_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(v_fst_5998_, v___x_6011_, v___x_6014_);
v_val_6007_ = v___x_6015_;
goto v___jp_6006_;
}
else
{
lean_object* v___x_6016_; lean_object* v_originalWhitespaceRange_6017_; uint8_t v___x_6018_; 
v___x_6016_ = lean_array_fget_borrowed(v_comments_5982_, v___x_6011_);
v_originalWhitespaceRange_6017_ = lean_ctor_get(v___x_6016_, 1);
v___x_6018_ = l_Lean_Syntax_Range_contains(v_originalWhitespaceRange_6017_, v___x_5992_, v_decide_5990_);
lean_dec(v___x_5992_);
if (v___x_6018_ == 0)
{
lean_object* v___x_6019_; lean_object* v___x_6020_; 
lean_del_object(v___x_6001_);
v___x_6019_ = lean_box(0);
v___x_6020_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(v_fst_5998_, v___x_6011_, v___x_6019_);
v_val_6007_ = v___x_6020_;
goto v___jp_6006_;
}
else
{
lean_object* v___x_6022_; 
if (v_isShared_6002_ == 0)
{
lean_ctor_set(v___x_6001_, 1, v___x_6011_);
v___x_6022_ = v___x_6001_;
goto v_reusejp_6021_;
}
else
{
lean_object* v_reuseFailAlloc_6024_; 
v_reuseFailAlloc_6024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6024_, 0, v_fst_5998_);
lean_ctor_set(v_reuseFailAlloc_6024_, 1, v___x_6011_);
v___x_6022_ = v_reuseFailAlloc_6024_;
goto v_reusejp_6021_;
}
v_reusejp_6021_:
{
v_a_5984_ = v___x_6005_;
v_b_5985_ = v___x_6022_;
goto _start;
}
}
}
v___jp_6006_:
{
if (lean_obj_tag(v_val_6007_) == 0)
{
lean_object* v_a_6008_; 
lean_dec(v___x_6005_);
v_a_6008_ = lean_ctor_get(v_val_6007_, 0);
lean_inc(v_a_6008_);
lean_dec_ref_known(v_val_6007_, 1);
return v_a_6008_;
}
else
{
lean_object* v_a_6009_; 
v_a_6009_ = lean_ctor_get(v_val_6007_, 0);
lean_inc(v_a_6009_);
lean_dec_ref_known(v_val_6007_, 1);
v_a_5984_ = v___x_6005_;
v_b_5985_ = v_a_6009_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_a_5984_);
return v_b_5985_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___boxed(lean_object* v_comments_6026_, lean_object* v_whitespace_6027_, lean_object* v_a_6028_, lean_object* v_b_6029_){
_start:
{
lean_object* v_res_6030_; 
v_res_6030_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6026_, v_whitespace_6027_, v_a_6028_, v_b_6029_);
lean_dec_ref(v_whitespace_6027_);
lean_dec_ref(v_comments_6026_);
return v_res_6030_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0(void){
_start:
{
lean_object* v___x_6031_; lean_object* v___x_6032_; lean_object* v___x_6033_; 
v___x_6031_ = lean_box(0);
v___x_6032_ = lean_unsigned_to_nat(16u);
v___x_6033_ = lean_mk_array(v___x_6032_, v___x_6031_);
return v___x_6033_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1(void){
_start:
{
lean_object* v___x_6034_; lean_object* v_newlinePositions_6035_; lean_object* v_newlinesBeforeComment_6036_; 
v___x_6034_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0);
v_newlinePositions_6035_ = lean_unsigned_to_nat(0u);
v_newlinesBeforeComment_6036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_newlinesBeforeComment_6036_, 0, v_newlinePositions_6035_);
lean_ctor_set(v_newlinesBeforeComment_6036_, 1, v___x_6034_);
return v_newlinesBeforeComment_6036_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2(void){
_start:
{
lean_object* v_newlinePositions_6037_; lean_object* v_newlinesBeforeComment_6038_; lean_object* v___x_6039_; 
v_newlinePositions_6037_ = lean_unsigned_to_nat(0u);
v_newlinesBeforeComment_6038_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1);
v___x_6039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6039_, 0, v_newlinesBeforeComment_6038_);
lean_ctor_set(v___x_6039_, 1, v_newlinePositions_6037_);
return v___x_6039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(lean_object* v_comments_6040_, lean_object* v_whitespace_6041_){
_start:
{
lean_object* v_newlinePositions_6042_; lean_object* v___x_6043_; lean_object* v___x_6044_; lean_object* v_fst_6045_; 
v_newlinePositions_6042_ = lean_unsigned_to_nat(0u);
v___x_6043_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2);
v___x_6044_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6040_, v_whitespace_6041_, v_newlinePositions_6042_, v___x_6043_);
v_fst_6045_ = lean_ctor_get(v___x_6044_, 0);
lean_inc(v_fst_6045_);
lean_dec_ref(v___x_6044_);
return v_fst_6045_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___boxed(lean_object* v_comments_6046_, lean_object* v_whitespace_6047_){
_start:
{
lean_object* v_res_6048_; 
v_res_6048_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(v_comments_6046_, v_whitespace_6047_);
lean_dec_ref(v_whitespace_6047_);
lean_dec_ref(v_comments_6046_);
return v_res_6048_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0(lean_object* v_comments_6049_, lean_object* v_out_6050_, lean_object* v_inst_6051_, lean_object* v_a_6052_){
_start:
{
lean_object* v___x_6053_; 
v___x_6053_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_6049_, v_out_6050_, v_a_6052_);
return v___x_6053_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___boxed(lean_object* v_comments_6054_, lean_object* v_out_6055_, lean_object* v_inst_6056_, lean_object* v_a_6057_){
_start:
{
lean_object* v_res_6058_; 
v_res_6058_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0(v_comments_6054_, v_out_6055_, v_inst_6056_, v_a_6057_);
lean_dec(v_out_6055_);
lean_dec_ref(v_comments_6054_);
return v_res_6058_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2(lean_object* v_comments_6059_, lean_object* v_whitespace_6060_, lean_object* v_inst_6061_, lean_object* v_R_6062_, lean_object* v_a_6063_, lean_object* v_b_6064_, lean_object* v_c_6065_){
_start:
{
lean_object* v___x_6066_; 
v___x_6066_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6059_, v_whitespace_6060_, v_a_6063_, v_b_6064_);
return v___x_6066_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___boxed(lean_object* v_comments_6067_, lean_object* v_whitespace_6068_, lean_object* v_inst_6069_, lean_object* v_R_6070_, lean_object* v_a_6071_, lean_object* v_b_6072_, lean_object* v_c_6073_){
_start:
{
lean_object* v_res_6074_; 
v_res_6074_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2(v_comments_6067_, v_whitespace_6068_, v_inst_6069_, v_R_6070_, v_a_6071_, v_b_6072_, v_c_6073_);
lean_dec_ref(v_whitespace_6068_);
lean_dec_ref(v_comments_6067_);
return v_res_6074_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1(lean_object* v_00_u03b2_6075_, lean_object* v_a_6076_, lean_object* v_x_6077_){
_start:
{
uint8_t v___x_6078_; 
v___x_6078_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_6076_, v_x_6077_);
return v___x_6078_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___boxed(lean_object* v_00_u03b2_6079_, lean_object* v_a_6080_, lean_object* v_x_6081_){
_start:
{
uint8_t v_res_6082_; lean_object* v_r_6083_; 
v_res_6082_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1(v_00_u03b2_6079_, v_a_6080_, v_x_6081_);
lean_dec(v_x_6081_);
lean_dec(v_a_6080_);
v_r_6083_ = lean_box(v_res_6082_);
return v_r_6083_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2(lean_object* v_00_u03b2_6084_, lean_object* v_data_6085_){
_start:
{
lean_object* v___x_6086_; 
v___x_6086_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(v_data_6085_);
return v___x_6086_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_6087_, lean_object* v_i_6088_, lean_object* v_source_6089_, lean_object* v_target_6090_){
_start:
{
lean_object* v___x_6091_; 
v___x_6091_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(v_i_6088_, v_source_6089_, v_target_6090_);
return v___x_6091_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_6092_, lean_object* v_x_6093_, lean_object* v_x_6094_){
_start:
{
lean_object* v___x_6095_; 
v___x_6095_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(v_x_6093_, v_x_6094_);
return v___x_6095_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg(){
_start:
{
lean_object* v___x_6099_; 
v___x_6099_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___closed__0));
return v___x_6099_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___boxed(lean_object* v___dummy_6100_){
_start:
{
lean_object* v_res_6101_; 
v_res_6101_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg();
return v_res_6101_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0(void){
_start:
{
lean_object* v___x_6102_; 
v___x_6102_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg();
return v___x_6102_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0(lean_object* v_s_6103_){
_start:
{
lean_object* v___x_6104_; 
v___x_6104_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0);
return v___x_6104_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___boxed(lean_object* v_s_6105_){
_start:
{
lean_object* v_res_6106_; 
v_res_6106_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0(v_s_6105_);
lean_dec_ref(v_s_6105_);
return v_res_6106_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(size_t v_sz_6107_, size_t v_i_6108_, lean_object* v_bs_6109_){
_start:
{
uint8_t v___x_6110_; 
v___x_6110_ = lean_usize_dec_lt(v_i_6108_, v_sz_6107_);
if (v___x_6110_ == 0)
{
return v_bs_6109_;
}
else
{
lean_object* v_v_6111_; lean_object* v_rendered_6112_; lean_object* v___x_6113_; lean_object* v_bs_x27_6114_; size_t v___x_6115_; size_t v___x_6116_; lean_object* v___x_6117_; 
v_v_6111_ = lean_array_uget_borrowed(v_bs_6109_, v_i_6108_);
v_rendered_6112_ = lean_ctor_get(v_v_6111_, 0);
lean_inc_ref(v_rendered_6112_);
v___x_6113_ = lean_unsigned_to_nat(0u);
v_bs_x27_6114_ = lean_array_uset(v_bs_6109_, v_i_6108_, v___x_6113_);
v___x_6115_ = ((size_t)1ULL);
v___x_6116_ = lean_usize_add(v_i_6108_, v___x_6115_);
v___x_6117_ = lean_array_uset(v_bs_x27_6114_, v_i_6108_, v_rendered_6112_);
v_i_6108_ = v___x_6116_;
v_bs_6109_ = v___x_6117_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2___boxed(lean_object* v_sz_6119_, lean_object* v_i_6120_, lean_object* v_bs_6121_){
_start:
{
size_t v_sz_boxed_6122_; size_t v_i_boxed_6123_; lean_object* v_res_6124_; 
v_sz_boxed_6122_ = lean_unbox_usize(v_sz_6119_);
lean_dec(v_sz_6119_);
v_i_boxed_6123_ = lean_unbox_usize(v_i_6120_);
lean_dec(v_i_6120_);
v_res_6124_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(v_sz_boxed_6122_, v_i_boxed_6123_, v_bs_6121_);
return v_res_6124_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_6125_; lean_object* v___x_6126_; lean_object* v___x_6127_; 
v___x_6125_ = lean_box(0);
v___x_6126_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6127_, 0, v___x_6126_);
lean_ctor_set(v___x_6127_, 1, v___x_6125_);
return v___x_6127_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(lean_object* v_upperBound_6128_, lean_object* v_next_6129_, lean_object* v_upperBound_6130_, lean_object* v_a_6131_, lean_object* v_b_6132_){
_start:
{
uint8_t v___x_6133_; 
v___x_6133_ = lean_nat_dec_lt(v_a_6131_, v_upperBound_6128_);
if (v___x_6133_ == 0)
{
lean_dec(v_a_6131_);
return v_b_6132_;
}
else
{
lean_object* v_fst_6134_; lean_object* v___x_6136_; uint8_t v_isShared_6137_; uint8_t v_isSharedCheck_6148_; 
v_fst_6134_ = lean_ctor_get(v_b_6132_, 0);
v_isSharedCheck_6148_ = !lean_is_exclusive(v_b_6132_);
if (v_isSharedCheck_6148_ == 0)
{
lean_object* v_unused_6149_; 
v_unused_6149_ = lean_ctor_get(v_b_6132_, 1);
lean_dec(v_unused_6149_);
v___x_6136_ = v_b_6132_;
v_isShared_6137_ = v_isSharedCheck_6148_;
goto v_resetjp_6135_;
}
else
{
lean_inc(v_fst_6134_);
lean_dec(v_b_6132_);
v___x_6136_ = lean_box(0);
v_isShared_6137_ = v_isSharedCheck_6148_;
goto v_resetjp_6135_;
}
v_resetjp_6135_:
{
uint8_t v___x_6138_; lean_object* v___x_6139_; lean_object* v___x_6140_; lean_object* v___x_6141_; lean_object* v___x_6143_; 
v___x_6138_ = lean_nat_dec_lt(v_next_6129_, v_upperBound_6130_);
v___x_6139_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6140_ = lean_array_push(v_fst_6134_, v___x_6139_);
v___x_6141_ = lean_box(v___x_6138_);
if (v_isShared_6137_ == 0)
{
lean_ctor_set(v___x_6136_, 1, v___x_6141_);
lean_ctor_set(v___x_6136_, 0, v___x_6140_);
v___x_6143_ = v___x_6136_;
goto v_reusejp_6142_;
}
else
{
lean_object* v_reuseFailAlloc_6147_; 
v_reuseFailAlloc_6147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6147_, 0, v___x_6140_);
lean_ctor_set(v_reuseFailAlloc_6147_, 1, v___x_6141_);
v___x_6143_ = v_reuseFailAlloc_6147_;
goto v_reusejp_6142_;
}
v_reusejp_6142_:
{
lean_object* v___x_6144_; lean_object* v___x_6145_; 
v___x_6144_ = lean_unsigned_to_nat(1u);
v___x_6145_ = lean_nat_add(v_a_6131_, v___x_6144_);
lean_dec(v_a_6131_);
v_a_6131_ = v___x_6145_;
v_b_6132_ = v___x_6143_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___boxed(lean_object* v_upperBound_6150_, lean_object* v_next_6151_, lean_object* v_upperBound_6152_, lean_object* v_a_6153_, lean_object* v_b_6154_){
_start:
{
lean_object* v_res_6155_; 
v_res_6155_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v_upperBound_6150_, v_next_6151_, v_upperBound_6152_, v_a_6153_, v_b_6154_);
lean_dec(v_upperBound_6152_);
lean_dec(v_next_6151_);
lean_dec(v_upperBound_6150_);
return v_res_6155_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(lean_object* v_originalWhitespaceRange_6156_, lean_object* v_fst_6157_, lean_object* v_____r_6158_, uint8_t v_insertedAnyNewlines_6159_, lean_object* v_d_6160_){
_start:
{
lean_object* v___x_6161_; lean_object* v___x_6162_; lean_object* v___x_6163_; lean_object* v___x_6164_; lean_object* v___x_6165_; lean_object* v___x_6166_; 
v___x_6161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6161_, 0, v_originalWhitespaceRange_6156_);
v___x_6162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6162_, 0, v_d_6160_);
lean_ctor_set(v___x_6162_, 1, v___x_6161_);
v___x_6163_ = lean_array_push(v_fst_6157_, v___x_6162_);
v___x_6164_ = lean_box(v_insertedAnyNewlines_6159_);
v___x_6165_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6165_, 0, v___x_6163_);
lean_ctor_set(v___x_6165_, 1, v___x_6164_);
v___x_6166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6166_, 0, v___x_6165_);
return v___x_6166_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0___boxed(lean_object* v_originalWhitespaceRange_6167_, lean_object* v_fst_6168_, lean_object* v_____r_6169_, lean_object* v_insertedAnyNewlines_6170_, lean_object* v_d_6171_){
_start:
{
uint8_t v_insertedAnyNewlines_boxed_6172_; lean_object* v_res_6173_; 
v_insertedAnyNewlines_boxed_6172_ = lean_unbox(v_insertedAnyNewlines_6170_);
v_res_6173_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(v_originalWhitespaceRange_6167_, v_fst_6168_, v_____r_6169_, v_insertedAnyNewlines_boxed_6172_, v_d_6171_);
return v_res_6173_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(lean_object* v_a_6174_, lean_object* v___x_6175_, lean_object* v___x_6176_, lean_object* v_a_6177_, lean_object* v_b_6178_){
_start:
{
lean_object* v_it_6180_; lean_object* v_startInclusive_6181_; lean_object* v_endExclusive_6182_; 
if (lean_obj_tag(v_a_6177_) == 0)
{
lean_object* v_currPos_6188_; lean_object* v_searcher_6189_; lean_object* v___x_6191_; uint8_t v_isShared_6192_; uint8_t v_isSharedCheck_6212_; 
v_currPos_6188_ = lean_ctor_get(v_a_6177_, 0);
v_searcher_6189_ = lean_ctor_get(v_a_6177_, 1);
v_isSharedCheck_6212_ = !lean_is_exclusive(v_a_6177_);
if (v_isSharedCheck_6212_ == 0)
{
v___x_6191_ = v_a_6177_;
v_isShared_6192_ = v_isSharedCheck_6212_;
goto v_resetjp_6190_;
}
else
{
lean_inc(v_searcher_6189_);
lean_inc(v_currPos_6188_);
lean_dec(v_a_6177_);
v___x_6191_ = lean_box(0);
v_isShared_6192_ = v_isSharedCheck_6212_;
goto v_resetjp_6190_;
}
v_resetjp_6190_:
{
uint8_t v_decide_6193_; 
v_decide_6193_ = lean_nat_dec_eq(v_searcher_6189_, v___x_6176_);
if (v_decide_6193_ == 0)
{
uint32_t v___x_6194_; uint32_t v___x_6195_; uint8_t v___x_6196_; 
v___x_6194_ = 10;
v___x_6195_ = lean_string_utf8_get_fast(v_a_6174_, v_searcher_6189_);
v___x_6196_ = lean_uint32_dec_eq(v___x_6195_, v___x_6194_);
if (v___x_6196_ == 0)
{
lean_object* v___x_6197_; lean_object* v___x_6199_; 
v___x_6197_ = lean_string_utf8_next_fast(v_a_6174_, v_searcher_6189_);
lean_dec(v_searcher_6189_);
if (v_isShared_6192_ == 0)
{
lean_ctor_set(v___x_6191_, 1, v___x_6197_);
v___x_6199_ = v___x_6191_;
goto v_reusejp_6198_;
}
else
{
lean_object* v_reuseFailAlloc_6201_; 
v_reuseFailAlloc_6201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6201_, 0, v_currPos_6188_);
lean_ctor_set(v_reuseFailAlloc_6201_, 1, v___x_6197_);
v___x_6199_ = v_reuseFailAlloc_6201_;
goto v_reusejp_6198_;
}
v_reusejp_6198_:
{
v_a_6177_ = v___x_6199_;
goto _start;
}
}
else
{
lean_object* v___x_6202_; lean_object* v___x_6203_; lean_object* v___x_6204_; lean_object* v_slice_6205_; lean_object* v_nextIt_6207_; 
v___x_6202_ = lean_string_utf8_next_fast(v_a_6174_, v_searcher_6189_);
v___x_6203_ = lean_nat_sub(v___x_6202_, v_searcher_6189_);
v___x_6204_ = lean_nat_add(v_searcher_6189_, v___x_6203_);
lean_dec(v___x_6203_);
v_slice_6205_ = l_String_Slice_subslice_x21(v___x_6175_, v_currPos_6188_, v_searcher_6189_);
lean_inc(v___x_6204_);
if (v_isShared_6192_ == 0)
{
lean_ctor_set(v___x_6191_, 1, v___x_6204_);
lean_ctor_set(v___x_6191_, 0, v___x_6204_);
v_nextIt_6207_ = v___x_6191_;
goto v_reusejp_6206_;
}
else
{
lean_object* v_reuseFailAlloc_6210_; 
v_reuseFailAlloc_6210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6210_, 0, v___x_6204_);
lean_ctor_set(v_reuseFailAlloc_6210_, 1, v___x_6204_);
v_nextIt_6207_ = v_reuseFailAlloc_6210_;
goto v_reusejp_6206_;
}
v_reusejp_6206_:
{
lean_object* v_startInclusive_6208_; lean_object* v_endExclusive_6209_; 
v_startInclusive_6208_ = lean_ctor_get(v_slice_6205_, 0);
lean_inc(v_startInclusive_6208_);
v_endExclusive_6209_ = lean_ctor_get(v_slice_6205_, 1);
lean_inc(v_endExclusive_6209_);
lean_dec_ref(v_slice_6205_);
v_it_6180_ = v_nextIt_6207_;
v_startInclusive_6181_ = v_startInclusive_6208_;
v_endExclusive_6182_ = v_endExclusive_6209_;
goto v___jp_6179_;
}
}
}
else
{
lean_object* v___x_6211_; 
lean_del_object(v___x_6191_);
lean_dec(v_searcher_6189_);
v___x_6211_ = lean_box(1);
lean_inc(v___x_6176_);
v_it_6180_ = v___x_6211_;
v_startInclusive_6181_ = v_currPos_6188_;
v_endExclusive_6182_ = v___x_6176_;
goto v___jp_6179_;
}
}
}
else
{
lean_dec(v___x_6176_);
lean_dec_ref(v_a_6174_);
return v_b_6178_;
}
v___jp_6179_:
{
lean_object* v___x_6183_; lean_object* v___x_6184_; lean_object* v___x_6185_; lean_object* v___x_6186_; 
lean_inc_ref(v_a_6174_);
v___x_6183_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6183_, 0, v_a_6174_);
lean_ctor_set(v___x_6183_, 1, v_startInclusive_6181_);
lean_ctor_set(v___x_6183_, 2, v_endExclusive_6182_);
v___x_6184_ = l_String_Slice_toString(v___x_6183_);
lean_dec_ref_known(v___x_6183_, 3);
v___x_6185_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_6184_);
v___x_6186_ = lean_array_push(v_b_6178_, v___x_6185_);
v_a_6177_ = v_it_6180_;
v_b_6178_ = v___x_6186_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg___boxed(lean_object* v_a_6213_, lean_object* v___x_6214_, lean_object* v___x_6215_, lean_object* v_a_6216_, lean_object* v_b_6217_){
_start:
{
lean_object* v_res_6218_; 
v_res_6218_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_a_6213_, v___x_6214_, v___x_6215_, v_a_6216_, v_b_6217_);
lean_dec_ref(v___x_6214_);
return v_res_6218_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(size_t v_sz_6219_, size_t v_i_6220_, lean_object* v_bs_6221_){
_start:
{
uint8_t v___x_6222_; 
v___x_6222_ = lean_usize_dec_lt(v_i_6220_, v_sz_6219_);
if (v___x_6222_ == 0)
{
return v_bs_6221_;
}
else
{
lean_object* v_v_6223_; lean_object* v___x_6224_; lean_object* v_bs_x27_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; lean_object* v___x_6233_; size_t v___x_6234_; size_t v___x_6235_; lean_object* v___x_6236_; 
v_v_6223_ = lean_array_uget(v_bs_6221_, v_i_6220_);
v___x_6224_ = lean_unsigned_to_nat(0u);
v_bs_x27_6225_ = lean_array_uset(v_bs_6221_, v_i_6220_, v___x_6224_);
v___x_6226_ = lean_string_utf8_byte_size(v_v_6223_);
lean_inc(v_v_6223_);
v___x_6227_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6227_, 0, v_v_6223_);
lean_ctor_set(v___x_6227_, 1, v___x_6224_);
lean_ctor_set(v___x_6227_, 2, v___x_6226_);
v___x_6228_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0);
v___x_6229_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v___x_6230_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_v_6223_, v___x_6227_, v___x_6226_, v___x_6228_, v___x_6229_);
lean_dec_ref_known(v___x_6227_, 3);
v___x_6231_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_6232_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_6231_, v___x_6230_);
v___x_6233_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_6232_);
v___x_6234_ = ((size_t)1ULL);
v___x_6235_ = lean_usize_add(v_i_6220_, v___x_6234_);
v___x_6236_ = lean_array_uset(v_bs_x27_6225_, v_i_6220_, v___x_6233_);
v_i_6220_ = v___x_6235_;
v_bs_6221_ = v___x_6236_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg___boxed(lean_object* v_sz_6238_, lean_object* v_i_6239_, lean_object* v_bs_6240_){
_start:
{
size_t v_sz_boxed_6241_; size_t v_i_boxed_6242_; lean_object* v_res_6243_; 
v_sz_boxed_6241_ = lean_unbox_usize(v_sz_6238_);
lean_dec(v_sz_6238_);
v_i_boxed_6242_ = lean_unbox_usize(v_i_6239_);
lean_dec(v_i_6239_);
v_res_6243_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_boxed_6241_, v_i_boxed_6242_, v_bs_6240_);
return v_res_6243_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(lean_object* v_a_6244_, lean_object* v_x_6245_){
_start:
{
if (lean_obj_tag(v_x_6245_) == 0)
{
lean_object* v___x_6246_; 
v___x_6246_ = lean_box(0);
return v___x_6246_;
}
else
{
lean_object* v_key_6247_; lean_object* v_value_6248_; lean_object* v_tail_6249_; uint8_t v___x_6250_; 
v_key_6247_ = lean_ctor_get(v_x_6245_, 0);
v_value_6248_ = lean_ctor_get(v_x_6245_, 1);
v_tail_6249_ = lean_ctor_get(v_x_6245_, 2);
v___x_6250_ = lean_nat_dec_eq(v_key_6247_, v_a_6244_);
if (v___x_6250_ == 0)
{
v_x_6245_ = v_tail_6249_;
goto _start;
}
else
{
lean_object* v___x_6252_; 
lean_inc(v_value_6248_);
v___x_6252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6252_, 0, v_value_6248_);
return v___x_6252_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg___boxed(lean_object* v_a_6253_, lean_object* v_x_6254_){
_start:
{
lean_object* v_res_6255_; 
v_res_6255_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6253_, v_x_6254_);
lean_dec(v_x_6254_);
lean_dec(v_a_6253_);
return v_res_6255_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(lean_object* v_m_6256_, lean_object* v_a_6257_){
_start:
{
lean_object* v_buckets_6258_; lean_object* v___x_6259_; uint64_t v___x_6260_; uint64_t v___x_6261_; uint64_t v___x_6262_; uint64_t v_fold_6263_; uint64_t v___x_6264_; uint64_t v___x_6265_; uint64_t v___x_6266_; size_t v___x_6267_; size_t v___x_6268_; size_t v___x_6269_; size_t v___x_6270_; size_t v___x_6271_; lean_object* v___x_6272_; lean_object* v___x_6273_; 
v_buckets_6258_ = lean_ctor_get(v_m_6256_, 1);
v___x_6259_ = lean_array_get_size(v_buckets_6258_);
v___x_6260_ = lean_uint64_of_nat(v_a_6257_);
v___x_6261_ = 32ULL;
v___x_6262_ = lean_uint64_shift_right(v___x_6260_, v___x_6261_);
v_fold_6263_ = lean_uint64_xor(v___x_6260_, v___x_6262_);
v___x_6264_ = 16ULL;
v___x_6265_ = lean_uint64_shift_right(v_fold_6263_, v___x_6264_);
v___x_6266_ = lean_uint64_xor(v_fold_6263_, v___x_6265_);
v___x_6267_ = lean_uint64_to_usize(v___x_6266_);
v___x_6268_ = lean_usize_of_nat(v___x_6259_);
v___x_6269_ = ((size_t)1ULL);
v___x_6270_ = lean_usize_sub(v___x_6268_, v___x_6269_);
v___x_6271_ = lean_usize_land(v___x_6267_, v___x_6270_);
v___x_6272_ = lean_array_uget_borrowed(v_buckets_6258_, v___x_6271_);
v___x_6273_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6257_, v___x_6272_);
return v___x_6273_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg___boxed(lean_object* v_m_6274_, lean_object* v_a_6275_){
_start:
{
lean_object* v_res_6276_; 
v_res_6276_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_m_6274_, v_a_6275_);
lean_dec(v_a_6275_);
lean_dec_ref(v_m_6274_);
return v_res_6276_;
}
}
static uint8_t _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_6277_; uint8_t v___x_6278_; 
v___x_6277_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6278_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_6277_);
return v___x_6278_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(lean_object* v_upperBound_6279_, lean_object* v_comments_6280_, lean_object* v_numNewlinesBeforeComments_6281_, lean_object* v_a_6282_, lean_object* v_b_6283_){
_start:
{
lean_object* v___y_6285_; uint8_t v___x_6291_; lean_object* v___y_6293_; lean_object* v___y_6294_; 
v___x_6291_ = lean_nat_dec_lt(v_a_6282_, v_upperBound_6279_);
if (v___x_6291_ == 0)
{
lean_dec(v_a_6282_);
return v_b_6283_;
}
else
{
lean_object* v_fst_6298_; lean_object* v_snd_6299_; lean_object* v___x_6301_; uint8_t v_isShared_6302_; uint8_t v_isSharedCheck_6365_; 
v_fst_6298_ = lean_ctor_get(v_b_6283_, 0);
v_snd_6299_ = lean_ctor_get(v_b_6283_, 1);
v_isSharedCheck_6365_ = !lean_is_exclusive(v_b_6283_);
if (v_isSharedCheck_6365_ == 0)
{
v___x_6301_ = v_b_6283_;
v_isShared_6302_ = v_isSharedCheck_6365_;
goto v_resetjp_6300_;
}
else
{
lean_inc(v_snd_6299_);
lean_inc(v_fst_6298_);
lean_dec(v_b_6283_);
v___x_6301_ = lean_box(0);
v_isShared_6302_ = v_isSharedCheck_6365_;
goto v_resetjp_6300_;
}
v_resetjp_6300_:
{
lean_object* v___x_6303_; lean_object* v___y_6305_; lean_object* v___y_6339_; lean_object* v___y_6340_; lean_object* v___y_6343_; uint8_t v___y_6346_; lean_object* v___y_6347_; uint8_t v___y_6351_; lean_object* v___y_6352_; uint8_t v___y_6356_; uint8_t v_insertedAnyNewlines_6359_; uint8_t v___x_6360_; 
v___x_6303_ = lean_unsigned_to_nat(0u);
v_insertedAnyNewlines_6359_ = 0;
v___x_6360_ = lean_nat_dec_eq(v_a_6282_, v___x_6303_);
if (v___x_6360_ == 0)
{
lean_object* v___x_6361_; lean_object* v___x_6362_; lean_object* v___x_6363_; uint8_t v_kind_6364_; 
v___x_6361_ = lean_unsigned_to_nat(1u);
v___x_6362_ = lean_nat_sub(v_a_6282_, v___x_6361_);
v___x_6363_ = lean_array_fget_borrowed(v_comments_6280_, v___x_6362_);
lean_dec(v___x_6362_);
v_kind_6364_ = lean_ctor_get_uint8(v___x_6363_, sizeof(void*)*3);
if (v_kind_6364_ == 1)
{
v___y_6356_ = v___x_6291_;
goto v___jp_6355_;
}
else
{
v___y_6356_ = v_insertedAnyNewlines_6359_;
goto v___jp_6355_;
}
}
else
{
v___y_6356_ = v_insertedAnyNewlines_6359_;
goto v___jp_6355_;
}
v___jp_6304_:
{
lean_object* v___x_6307_; 
if (v_isShared_6302_ == 0)
{
v___x_6307_ = v___x_6301_;
goto v_reusejp_6306_;
}
else
{
lean_object* v_reuseFailAlloc_6337_; 
v_reuseFailAlloc_6337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6337_, 0, v_fst_6298_);
lean_ctor_set(v_reuseFailAlloc_6337_, 1, v_snd_6299_);
v___x_6307_ = v_reuseFailAlloc_6337_;
goto v_reusejp_6306_;
}
v_reusejp_6306_:
{
lean_object* v___x_6308_; lean_object* v_fst_6309_; lean_object* v_snd_6310_; lean_object* v___x_6311_; lean_object* v___x_6312_; size_t v_sz_6313_; size_t v___x_6314_; lean_object* v___x_6315_; size_t v_sz_6316_; uint8_t v_kind_6317_; lean_object* v_originalWhitespaceRange_6318_; lean_object* v___x_6319_; lean_object* v___f_6320_; lean_object* v___x_6321_; lean_object* v___x_6322_; 
v___x_6308_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v___y_6305_, v_a_6282_, v_upperBound_6279_, v___x_6303_, v___x_6307_);
lean_dec(v___y_6305_);
v_fst_6309_ = lean_ctor_get(v___x_6308_, 0);
lean_inc_n(v_fst_6309_, 2);
v_snd_6310_ = lean_ctor_get(v___x_6308_, 1);
lean_inc(v_snd_6310_);
lean_dec_ref(v___x_6308_);
v___x_6311_ = lean_array_fget_borrowed(v_comments_6280_, v_a_6282_);
lean_inc(v___x_6311_);
v___x_6312_ = l_Lean_Fmt_Comment_render(v___x_6311_);
v_sz_6313_ = lean_array_size(v___x_6312_);
v___x_6314_ = ((size_t)0ULL);
v___x_6315_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(v_sz_6313_, v___x_6314_, v___x_6312_);
v_sz_6316_ = lean_array_size(v___x_6315_);
v_kind_6317_ = lean_ctor_get_uint8(v___x_6311_, sizeof(void*)*3);
v_originalWhitespaceRange_6318_ = lean_ctor_get(v___x_6311_, 1);
v___x_6319_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_6316_, v___x_6314_, v___x_6315_);
lean_inc_ref(v_originalWhitespaceRange_6318_);
v___f_6320_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_6320_, 0, v_originalWhitespaceRange_6318_);
lean_closure_set(v___f_6320_, 1, v_fst_6309_);
v___x_6321_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_6319_);
v___x_6322_ = l_Lean_Fmt_TaggedDoc_free(v___x_6321_);
if (v_kind_6317_ == 0)
{
lean_object* v___x_6323_; uint8_t v___x_6324_; 
lean_dec(v_snd_6310_);
lean_dec(v_fst_6309_);
v___x_6323_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6324_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_6322_);
if (v___x_6324_ == 0)
{
uint8_t v___x_6325_; 
v___x_6325_ = lean_uint8_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0);
if (v___x_6325_ == 0)
{
lean_object* v_doc_6326_; lean_object* v_doc_6327_; uint8_t v___x_6328_; 
v_doc_6326_ = lean_ctor_get(v___x_6322_, 0);
lean_inc(v_doc_6326_);
lean_dec_ref(v___x_6322_);
v_doc_6327_ = lean_ctor_get(v___x_6323_, 0);
v___x_6328_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_6326_);
if (v___x_6328_ == 0)
{
uint8_t v___x_6329_; 
v___x_6329_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_6327_);
if (v___x_6329_ == 0)
{
lean_object* v___x_6330_; lean_object* v___x_6331_; 
lean_inc(v_doc_6327_);
v___x_6330_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_6326_, v_doc_6327_);
v___x_6331_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_6330_);
v___y_6293_ = v___f_6320_;
v___y_6294_ = v___x_6331_;
goto v___jp_6292_;
}
else
{
lean_object* v___x_6332_; 
v___x_6332_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_6326_);
v___y_6293_ = v___f_6320_;
v___y_6294_ = v___x_6332_;
goto v___jp_6292_;
}
}
else
{
lean_object* v___x_6333_; 
lean_dec(v_doc_6326_);
lean_inc(v_doc_6327_);
v___x_6333_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_6327_);
v___y_6293_ = v___f_6320_;
v___y_6294_ = v___x_6333_;
goto v___jp_6292_;
}
}
else
{
v___y_6293_ = v___f_6320_;
v___y_6294_ = v___x_6322_;
goto v___jp_6292_;
}
}
else
{
lean_dec_ref(v___x_6322_);
v___y_6293_ = v___f_6320_;
v___y_6294_ = v___x_6323_;
goto v___jp_6292_;
}
}
else
{
lean_object* v___x_6334_; uint8_t v___x_6335_; lean_object* v___x_6336_; 
lean_dec_ref(v___f_6320_);
v___x_6334_ = lean_box(0);
v___x_6335_ = lean_unbox(v_snd_6310_);
lean_dec(v_snd_6310_);
lean_inc_ref(v_originalWhitespaceRange_6318_);
v___x_6336_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(v_originalWhitespaceRange_6318_, v_fst_6309_, v___x_6334_, v___x_6335_, v___x_6322_);
v___y_6285_ = v___x_6336_;
goto v___jp_6284_;
}
}
}
v___jp_6338_:
{
uint8_t v___x_6341_; 
v___x_6341_ = lean_nat_dec_le(v___y_6339_, v___y_6340_);
if (v___x_6341_ == 0)
{
lean_dec(v___y_6339_);
v___y_6305_ = v___y_6340_;
goto v___jp_6304_;
}
else
{
lean_dec(v___y_6340_);
v___y_6305_ = v___y_6339_;
goto v___jp_6304_;
}
}
v___jp_6342_:
{
lean_object* v___x_6344_; 
v___x_6344_ = lean_unsigned_to_nat(2u);
v___y_6339_ = v___y_6343_;
v___y_6340_ = v___x_6344_;
goto v___jp_6338_;
}
v___jp_6345_:
{
uint8_t v___x_6348_; 
v___x_6348_ = lean_nat_dec_eq(v_a_6282_, v___x_6303_);
if (v___x_6348_ == 0)
{
if (v___y_6346_ == 0)
{
lean_object* v___x_6349_; 
v___x_6349_ = lean_unsigned_to_nat(1u);
v___y_6339_ = v___y_6347_;
v___y_6340_ = v___x_6349_;
goto v___jp_6338_;
}
else
{
v___y_6343_ = v___y_6347_;
goto v___jp_6342_;
}
}
else
{
v___y_6343_ = v___y_6347_;
goto v___jp_6342_;
}
}
v___jp_6350_:
{
if (v___y_6351_ == 0)
{
v___y_6346_ = v___y_6351_;
v___y_6347_ = v___y_6352_;
goto v___jp_6345_;
}
else
{
lean_object* v___x_6353_; uint8_t v___x_6354_; 
v___x_6353_ = lean_unsigned_to_nat(1u);
v___x_6354_ = lean_nat_dec_le(v___y_6352_, v___x_6353_);
if (v___x_6354_ == 0)
{
v___y_6346_ = v___y_6351_;
v___y_6347_ = v___y_6352_;
goto v___jp_6345_;
}
else
{
lean_dec(v___y_6352_);
v___y_6346_ = v___y_6351_;
v___y_6347_ = v___x_6353_;
goto v___jp_6345_;
}
}
}
v___jp_6355_:
{
lean_object* v___x_6357_; 
v___x_6357_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_numNewlinesBeforeComments_6281_, v_a_6282_);
if (lean_obj_tag(v___x_6357_) == 0)
{
v___y_6351_ = v___y_6356_;
v___y_6352_ = v___x_6303_;
goto v___jp_6350_;
}
else
{
lean_object* v_val_6358_; 
v_val_6358_ = lean_ctor_get(v___x_6357_, 0);
lean_inc(v_val_6358_);
lean_dec_ref_known(v___x_6357_, 1);
v___y_6351_ = v___y_6356_;
v___y_6352_ = v_val_6358_;
goto v___jp_6350_;
}
}
}
}
v___jp_6284_:
{
if (lean_obj_tag(v___y_6285_) == 0)
{
lean_object* v_a_6286_; 
lean_dec(v_a_6282_);
v_a_6286_ = lean_ctor_get(v___y_6285_, 0);
lean_inc(v_a_6286_);
lean_dec_ref_known(v___y_6285_, 1);
return v_a_6286_;
}
else
{
lean_object* v_a_6287_; lean_object* v___x_6288_; lean_object* v___x_6289_; 
v_a_6287_ = lean_ctor_get(v___y_6285_, 0);
lean_inc(v_a_6287_);
lean_dec_ref_known(v___y_6285_, 1);
v___x_6288_ = lean_unsigned_to_nat(1u);
v___x_6289_ = lean_nat_add(v_a_6282_, v___x_6288_);
lean_dec(v_a_6282_);
v_a_6282_ = v___x_6289_;
v_b_6283_ = v_a_6287_;
goto _start;
}
}
v___jp_6292_:
{
lean_object* v___x_6295_; lean_object* v___x_6296_; lean_object* v___x_6297_; 
v___x_6295_ = lean_box(0);
v___x_6296_ = lean_box(v___x_6291_);
v___x_6297_ = lean_apply_3(v___y_6293_, v___x_6295_, v___x_6296_, v___y_6294_);
v___y_6285_ = v___x_6297_;
goto v___jp_6284_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___boxed(lean_object* v_upperBound_6366_, lean_object* v_comments_6367_, lean_object* v_numNewlinesBeforeComments_6368_, lean_object* v_a_6369_, lean_object* v_b_6370_){
_start:
{
lean_object* v_res_6371_; 
v_res_6371_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v_upperBound_6366_, v_comments_6367_, v_numNewlinesBeforeComments_6368_, v_a_6369_, v_b_6370_);
lean_dec_ref(v_numNewlinesBeforeComments_6368_);
lean_dec_ref(v_comments_6367_);
lean_dec(v_upperBound_6366_);
return v_res_6371_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(lean_object* v_upperBound_6372_, lean_object* v_a_6373_, lean_object* v_b_6374_){
_start:
{
uint8_t v___x_6375_; 
v___x_6375_ = lean_nat_dec_lt(v_a_6373_, v_upperBound_6372_);
if (v___x_6375_ == 0)
{
lean_dec(v_a_6373_);
return v_b_6374_;
}
else
{
lean_object* v_fst_6376_; lean_object* v___x_6378_; uint8_t v_isShared_6379_; uint8_t v_isSharedCheck_6389_; 
v_fst_6376_ = lean_ctor_get(v_b_6374_, 0);
v_isSharedCheck_6389_ = !lean_is_exclusive(v_b_6374_);
if (v_isSharedCheck_6389_ == 0)
{
lean_object* v_unused_6390_; 
v_unused_6390_ = lean_ctor_get(v_b_6374_, 1);
lean_dec(v_unused_6390_);
v___x_6378_ = v_b_6374_;
v_isShared_6379_ = v_isSharedCheck_6389_;
goto v_resetjp_6377_;
}
else
{
lean_inc(v_fst_6376_);
lean_dec(v_b_6374_);
v___x_6378_ = lean_box(0);
v_isShared_6379_ = v_isSharedCheck_6389_;
goto v_resetjp_6377_;
}
v_resetjp_6377_:
{
lean_object* v___x_6380_; lean_object* v___x_6381_; lean_object* v___x_6382_; lean_object* v___x_6384_; 
v___x_6380_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6381_ = lean_array_push(v_fst_6376_, v___x_6380_);
v___x_6382_ = lean_box(v___x_6375_);
if (v_isShared_6379_ == 0)
{
lean_ctor_set(v___x_6378_, 1, v___x_6382_);
lean_ctor_set(v___x_6378_, 0, v___x_6381_);
v___x_6384_ = v___x_6378_;
goto v_reusejp_6383_;
}
else
{
lean_object* v_reuseFailAlloc_6388_; 
v_reuseFailAlloc_6388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6388_, 0, v___x_6381_);
lean_ctor_set(v_reuseFailAlloc_6388_, 1, v___x_6382_);
v___x_6384_ = v_reuseFailAlloc_6388_;
goto v_reusejp_6383_;
}
v_reusejp_6383_:
{
lean_object* v___x_6385_; lean_object* v___x_6386_; 
v___x_6385_ = lean_unsigned_to_nat(1u);
v___x_6386_ = lean_nat_add(v_a_6373_, v___x_6385_);
lean_dec(v_a_6373_);
v_a_6373_ = v___x_6386_;
v_b_6374_ = v___x_6384_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg___boxed(lean_object* v_upperBound_6391_, lean_object* v_a_6392_, lean_object* v_b_6393_){
_start:
{
lean_object* v_res_6394_; 
v_res_6394_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v_upperBound_6391_, v_a_6392_, v_b_6393_);
lean_dec(v_upperBound_6391_);
return v_res_6394_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(lean_object* v_as_6395_, size_t v_i_6396_, size_t v_stop_6397_, lean_object* v_b_6398_){
_start:
{
lean_object* v___y_6400_; uint8_t v___x_6404_; 
v___x_6404_ = lean_usize_dec_eq(v_i_6396_, v_stop_6397_);
if (v___x_6404_ == 0)
{
lean_object* v___x_6405_; uint8_t v_placement_6406_; 
v___x_6405_ = lean_array_uget_borrowed(v_as_6395_, v_i_6396_);
v_placement_6406_ = lean_ctor_get_uint8(v___x_6405_, sizeof(void*)*3 + 1);
if (v_placement_6406_ == 0)
{
v___y_6400_ = v_b_6398_;
goto v___jp_6399_;
}
else
{
lean_object* v___x_6407_; 
lean_inc(v___x_6405_);
v___x_6407_ = lean_array_push(v_b_6398_, v___x_6405_);
v___y_6400_ = v___x_6407_;
goto v___jp_6399_;
}
}
else
{
return v_b_6398_;
}
v___jp_6399_:
{
size_t v___x_6401_; size_t v___x_6402_; 
v___x_6401_ = ((size_t)1ULL);
v___x_6402_ = lean_usize_add(v_i_6396_, v___x_6401_);
v_i_6396_ = v___x_6402_;
v_b_6398_ = v___y_6400_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8___boxed(lean_object* v_as_6408_, lean_object* v_i_6409_, lean_object* v_stop_6410_, lean_object* v_b_6411_){
_start:
{
size_t v_i_boxed_6412_; size_t v_stop_boxed_6413_; lean_object* v_res_6414_; 
v_i_boxed_6412_ = lean_unbox_usize(v_i_6409_);
lean_dec(v_i_6409_);
v_stop_boxed_6413_ = lean_unbox_usize(v_stop_6410_);
lean_dec(v_stop_6410_);
v_res_6414_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v_as_6408_, v_i_boxed_6412_, v_stop_boxed_6413_, v_b_6411_);
lean_dec_ref(v_as_6408_);
return v_res_6414_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(lean_object* v_comments_6421_, lean_object* v_whitespace_6422_, uint8_t v_isLeading_6423_){
_start:
{
lean_object* v___x_6424_; lean_object* v___x_6425_; lean_object* v___y_6427_; lean_object* v___y_6428_; lean_object* v___y_6429_; lean_object* v___y_6442_; lean_object* v___y_6443_; lean_object* v___y_6444_; lean_object* v___y_6445_; lean_object* v___x_6447_; uint8_t v___y_6449_; lean_object* v___y_6450_; lean_object* v___y_6451_; lean_object* v___y_6452_; uint8_t v___y_6458_; lean_object* v___y_6459_; lean_object* v___y_6460_; lean_object* v___y_6461_; lean_object* v___y_6465_; lean_object* v___y_6466_; lean_object* v___y_6467_; uint8_t v___y_6468_; lean_object* v___y_6472_; lean_object* v___x_6485_; uint8_t v___x_6486_; 
v___x_6424_ = l_Lean_Fmt_instInhabitedComment_default;
v___x_6425_ = lean_unsigned_to_nat(0u);
v___x_6447_ = lean_array_get_size(v_comments_6421_);
v___x_6485_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1));
v___x_6486_ = lean_nat_dec_lt(v___x_6425_, v___x_6447_);
if (v___x_6486_ == 0)
{
v___y_6472_ = v___x_6485_;
goto v___jp_6471_;
}
else
{
size_t v___x_6487_; size_t v___x_6488_; lean_object* v___x_6489_; 
v___x_6487_ = ((size_t)0ULL);
v___x_6488_ = lean_usize_of_nat(v___x_6447_);
v___x_6489_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v_comments_6421_, v___x_6487_, v___x_6488_, v___x_6485_);
v___y_6472_ = v___x_6489_;
goto v___jp_6471_;
}
v___jp_6426_:
{
lean_object* v___x_6430_; lean_object* v___x_6431_; lean_object* v_fst_6432_; lean_object* v_snd_6433_; lean_object* v___x_6435_; uint8_t v_isShared_6436_; uint8_t v_isSharedCheck_6440_; 
v___x_6430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6430_, 0, v___y_6427_);
lean_ctor_set(v___x_6430_, 1, v___y_6428_);
v___x_6431_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v___y_6429_, v___x_6425_, v___x_6430_);
lean_dec(v___y_6429_);
v_fst_6432_ = lean_ctor_get(v___x_6431_, 0);
v_snd_6433_ = lean_ctor_get(v___x_6431_, 1);
v_isSharedCheck_6440_ = !lean_is_exclusive(v___x_6431_);
if (v_isSharedCheck_6440_ == 0)
{
v___x_6435_ = v___x_6431_;
v_isShared_6436_ = v_isSharedCheck_6440_;
goto v_resetjp_6434_;
}
else
{
lean_inc(v_snd_6433_);
lean_inc(v_fst_6432_);
lean_dec(v___x_6431_);
v___x_6435_ = lean_box(0);
v_isShared_6436_ = v_isSharedCheck_6440_;
goto v_resetjp_6434_;
}
v_resetjp_6434_:
{
lean_object* v___x_6438_; 
if (v_isShared_6436_ == 0)
{
v___x_6438_ = v___x_6435_;
goto v_reusejp_6437_;
}
else
{
lean_object* v_reuseFailAlloc_6439_; 
v_reuseFailAlloc_6439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6439_, 0, v_fst_6432_);
lean_ctor_set(v_reuseFailAlloc_6439_, 1, v_snd_6433_);
v___x_6438_ = v_reuseFailAlloc_6439_;
goto v_reusejp_6437_;
}
v_reusejp_6437_:
{
return v___x_6438_;
}
}
}
v___jp_6441_:
{
uint8_t v___x_6446_; 
v___x_6446_ = lean_nat_dec_le(v___y_6442_, v___y_6445_);
if (v___x_6446_ == 0)
{
lean_dec(v___y_6442_);
v___y_6427_ = v___y_6443_;
v___y_6428_ = v___y_6444_;
v___y_6429_ = v___y_6445_;
goto v___jp_6426_;
}
else
{
lean_dec(v___y_6445_);
v___y_6427_ = v___y_6443_;
v___y_6428_ = v___y_6444_;
v___y_6429_ = v___y_6442_;
goto v___jp_6426_;
}
}
v___jp_6448_:
{
uint8_t v___x_6453_; 
v___x_6453_ = lean_nat_dec_eq(v___x_6447_, v___x_6425_);
if (v___x_6453_ == 0)
{
if (v___y_6449_ == 0)
{
lean_object* v___x_6454_; 
v___x_6454_ = lean_unsigned_to_nat(1u);
v___y_6442_ = v___y_6452_;
v___y_6443_ = v___y_6450_;
v___y_6444_ = v___y_6451_;
v___y_6445_ = v___x_6454_;
goto v___jp_6441_;
}
else
{
lean_object* v___x_6455_; 
v___x_6455_ = lean_unsigned_to_nat(2u);
v___y_6442_ = v___y_6452_;
v___y_6443_ = v___y_6450_;
v___y_6444_ = v___y_6451_;
v___y_6445_ = v___x_6455_;
goto v___jp_6441_;
}
}
else
{
if (v_isLeading_6423_ == 0)
{
lean_object* v___x_6456_; 
v___x_6456_ = lean_unsigned_to_nat(2u);
v___y_6442_ = v___y_6452_;
v___y_6443_ = v___y_6450_;
v___y_6444_ = v___y_6451_;
v___y_6445_ = v___x_6456_;
goto v___jp_6441_;
}
else
{
v___y_6442_ = v___y_6452_;
v___y_6443_ = v___y_6450_;
v___y_6444_ = v___y_6451_;
v___y_6445_ = v___x_6425_;
goto v___jp_6441_;
}
}
}
v___jp_6457_:
{
if (v___y_6458_ == 0)
{
v___y_6449_ = v___y_6458_;
v___y_6450_ = v___y_6459_;
v___y_6451_ = v___y_6460_;
v___y_6452_ = v___y_6461_;
goto v___jp_6448_;
}
else
{
lean_object* v___x_6462_; uint8_t v___x_6463_; 
v___x_6462_ = lean_unsigned_to_nat(1u);
v___x_6463_ = lean_nat_dec_le(v___y_6461_, v___x_6462_);
if (v___x_6463_ == 0)
{
v___y_6449_ = v___y_6458_;
v___y_6450_ = v___y_6459_;
v___y_6451_ = v___y_6460_;
v___y_6452_ = v___y_6461_;
goto v___jp_6448_;
}
else
{
lean_dec(v___y_6461_);
v___y_6449_ = v___y_6458_;
v___y_6450_ = v___y_6459_;
v___y_6451_ = v___y_6460_;
v___y_6452_ = v___x_6462_;
goto v___jp_6448_;
}
}
}
v___jp_6464_:
{
lean_object* v___x_6469_; 
v___x_6469_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v___y_6465_, v___x_6447_);
lean_dec_ref(v___y_6465_);
if (lean_obj_tag(v___x_6469_) == 0)
{
v___y_6458_ = v___y_6468_;
v___y_6459_ = v___y_6466_;
v___y_6460_ = v___y_6467_;
v___y_6461_ = v___x_6425_;
goto v___jp_6457_;
}
else
{
lean_object* v_val_6470_; 
v_val_6470_ = lean_ctor_get(v___x_6469_, 0);
lean_inc(v_val_6470_);
lean_dec_ref_known(v___x_6469_, 1);
v___y_6458_ = v___y_6468_;
v___y_6459_ = v___y_6466_;
v___y_6460_ = v___y_6467_;
v___y_6461_ = v_val_6470_;
goto v___jp_6457_;
}
}
v___jp_6471_:
{
lean_object* v_numNewlinesBeforeComments_6473_; uint8_t v_insertedAnyNewlines_6474_; lean_object* v___x_6475_; lean_object* v___x_6476_; lean_object* v_fst_6477_; lean_object* v_snd_6478_; uint8_t v___x_6479_; 
v_numNewlinesBeforeComments_6473_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(v___y_6472_, v_whitespace_6422_);
lean_dec_ref(v___y_6472_);
v_insertedAnyNewlines_6474_ = 0;
v___x_6475_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__0));
v___x_6476_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v___x_6447_, v_comments_6421_, v_numNewlinesBeforeComments_6473_, v___x_6425_, v___x_6475_);
v_fst_6477_ = lean_ctor_get(v___x_6476_, 0);
lean_inc(v_fst_6477_);
v_snd_6478_ = lean_ctor_get(v___x_6476_, 1);
lean_inc(v_snd_6478_);
lean_dec_ref(v___x_6476_);
v___x_6479_ = lean_nat_dec_eq(v___x_6447_, v___x_6425_);
if (v___x_6479_ == 0)
{
lean_object* v___x_6480_; lean_object* v___x_6481_; lean_object* v___x_6482_; uint8_t v_kind_6483_; 
v___x_6480_ = lean_unsigned_to_nat(1u);
v___x_6481_ = lean_nat_sub(v___x_6447_, v___x_6480_);
v___x_6482_ = lean_array_get_borrowed(v___x_6424_, v_comments_6421_, v___x_6481_);
lean_dec(v___x_6481_);
v_kind_6483_ = lean_ctor_get_uint8(v___x_6482_, sizeof(void*)*3);
if (v_kind_6483_ == 1)
{
uint8_t v___x_6484_; 
v___x_6484_ = 1;
v___y_6465_ = v_numNewlinesBeforeComments_6473_;
v___y_6466_ = v_fst_6477_;
v___y_6467_ = v_snd_6478_;
v___y_6468_ = v___x_6484_;
goto v___jp_6464_;
}
else
{
v___y_6465_ = v_numNewlinesBeforeComments_6473_;
v___y_6466_ = v_fst_6477_;
v___y_6467_ = v_snd_6478_;
v___y_6468_ = v_insertedAnyNewlines_6474_;
goto v___jp_6464_;
}
}
else
{
v___y_6465_ = v_numNewlinesBeforeComments_6473_;
v___y_6466_ = v_fst_6477_;
v___y_6467_ = v_snd_6478_;
v___y_6468_ = v_insertedAnyNewlines_6474_;
goto v___jp_6464_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___boxed(lean_object* v_comments_6490_, lean_object* v_whitespace_6491_, lean_object* v_isLeading_6492_){
_start:
{
uint8_t v_isLeading_boxed_6493_; lean_object* v_res_6494_; 
v_isLeading_boxed_6493_ = lean_unbox(v_isLeading_6492_);
v_res_6494_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v_comments_6490_, v_whitespace_6491_, v_isLeading_boxed_6493_);
lean_dec_ref(v_whitespace_6491_);
lean_dec_ref(v_comments_6490_);
return v_res_6494_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1(lean_object* v_a_6495_, lean_object* v___x_6496_, lean_object* v___x_6497_, lean_object* v_inst_6498_, lean_object* v_R_6499_, lean_object* v_a_6500_, lean_object* v_b_6501_){
_start:
{
lean_object* v___x_6502_; 
v___x_6502_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_a_6495_, v___x_6496_, v___x_6497_, v_a_6500_, v_b_6501_);
return v___x_6502_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___boxed(lean_object* v_a_6503_, lean_object* v___x_6504_, lean_object* v___x_6505_, lean_object* v_inst_6506_, lean_object* v_R_6507_, lean_object* v_a_6508_, lean_object* v_b_6509_){
_start:
{
lean_object* v_res_6510_; 
v_res_6510_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1(v_a_6503_, v___x_6504_, v___x_6505_, v_inst_6506_, v_R_6507_, v_a_6508_, v_b_6509_);
lean_dec_ref(v___x_6504_);
return v_res_6510_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3(lean_object* v_as_6511_, size_t v_sz_6512_, size_t v_i_6513_, lean_object* v_bs_6514_){
_start:
{
lean_object* v___x_6515_; 
v___x_6515_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_6512_, v_i_6513_, v_bs_6514_);
return v___x_6515_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___boxed(lean_object* v_as_6516_, lean_object* v_sz_6517_, lean_object* v_i_6518_, lean_object* v_bs_6519_){
_start:
{
size_t v_sz_boxed_6520_; size_t v_i_boxed_6521_; lean_object* v_res_6522_; 
v_sz_boxed_6520_ = lean_unbox_usize(v_sz_6517_);
lean_dec(v_sz_6517_);
v_i_boxed_6521_ = lean_unbox_usize(v_i_6518_);
lean_dec(v_i_6518_);
v_res_6522_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3(v_as_6516_, v_sz_boxed_6520_, v_i_boxed_6521_, v_bs_6519_);
lean_dec_ref(v_as_6516_);
return v_res_6522_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4(lean_object* v_upperBound_6523_, lean_object* v_next_6524_, lean_object* v_upperBound_6525_, lean_object* v_inst_6526_, lean_object* v_R_6527_, lean_object* v_a_6528_, lean_object* v_b_6529_, lean_object* v_c_6530_){
_start:
{
lean_object* v___x_6531_; 
v___x_6531_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v_upperBound_6523_, v_next_6524_, v_upperBound_6525_, v_a_6528_, v_b_6529_);
return v___x_6531_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___boxed(lean_object* v_upperBound_6532_, lean_object* v_next_6533_, lean_object* v_upperBound_6534_, lean_object* v_inst_6535_, lean_object* v_R_6536_, lean_object* v_a_6537_, lean_object* v_b_6538_, lean_object* v_c_6539_){
_start:
{
lean_object* v_res_6540_; 
v_res_6540_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4(v_upperBound_6532_, v_next_6533_, v_upperBound_6534_, v_inst_6535_, v_R_6536_, v_a_6537_, v_b_6538_, v_c_6539_);
lean_dec(v_upperBound_6534_);
lean_dec(v_next_6533_);
lean_dec(v_upperBound_6532_);
return v_res_6540_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5(lean_object* v_00_u03b2_6541_, lean_object* v_m_6542_, lean_object* v_a_6543_){
_start:
{
lean_object* v___x_6544_; 
v___x_6544_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_m_6542_, v_a_6543_);
return v___x_6544_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___boxed(lean_object* v_00_u03b2_6545_, lean_object* v_m_6546_, lean_object* v_a_6547_){
_start:
{
lean_object* v_res_6548_; 
v_res_6548_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5(v_00_u03b2_6545_, v_m_6546_, v_a_6547_);
lean_dec(v_a_6547_);
lean_dec_ref(v_m_6546_);
return v_res_6548_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6(lean_object* v_upperBound_6549_, lean_object* v_inst_6550_, lean_object* v_R_6551_, lean_object* v_a_6552_, lean_object* v_b_6553_, lean_object* v_c_6554_){
_start:
{
lean_object* v___x_6555_; 
v___x_6555_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v_upperBound_6549_, v_a_6552_, v_b_6553_);
return v___x_6555_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___boxed(lean_object* v_upperBound_6556_, lean_object* v_inst_6557_, lean_object* v_R_6558_, lean_object* v_a_6559_, lean_object* v_b_6560_, lean_object* v_c_6561_){
_start:
{
lean_object* v_res_6562_; 
v_res_6562_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6(v_upperBound_6556_, v_inst_6557_, v_R_6558_, v_a_6559_, v_b_6560_, v_c_6561_);
lean_dec(v_upperBound_6556_);
return v_res_6562_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7(lean_object* v_upperBound_6563_, lean_object* v_comments_6564_, lean_object* v_numNewlinesBeforeComments_6565_, lean_object* v_inst_6566_, lean_object* v_R_6567_, lean_object* v_a_6568_, lean_object* v_b_6569_, lean_object* v_c_6570_){
_start:
{
lean_object* v___x_6571_; 
v___x_6571_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v_upperBound_6563_, v_comments_6564_, v_numNewlinesBeforeComments_6565_, v_a_6568_, v_b_6569_);
return v___x_6571_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___boxed(lean_object* v_upperBound_6572_, lean_object* v_comments_6573_, lean_object* v_numNewlinesBeforeComments_6574_, lean_object* v_inst_6575_, lean_object* v_R_6576_, lean_object* v_a_6577_, lean_object* v_b_6578_, lean_object* v_c_6579_){
_start:
{
lean_object* v_res_6580_; 
v_res_6580_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7(v_upperBound_6572_, v_comments_6573_, v_numNewlinesBeforeComments_6574_, v_inst_6575_, v_R_6576_, v_a_6577_, v_b_6578_, v_c_6579_);
lean_dec_ref(v_numNewlinesBeforeComments_6574_);
lean_dec_ref(v_comments_6573_);
lean_dec(v_upperBound_6572_);
return v_res_6580_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5(lean_object* v_00_u03b2_6581_, lean_object* v_a_6582_, lean_object* v_x_6583_){
_start:
{
lean_object* v___x_6584_; 
v___x_6584_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6582_, v_x_6583_);
return v___x_6584_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___boxed(lean_object* v_00_u03b2_6585_, lean_object* v_a_6586_, lean_object* v_x_6587_){
_start:
{
lean_object* v_res_6588_; 
v_res_6588_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5(v_00_u03b2_6585_, v_a_6586_, v_x_6587_);
lean_dec(v_x_6587_);
lean_dec(v_a_6586_);
return v_res_6588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0(lean_object* v_leadingTk_6591_, lean_object* v_leading_6592_, lean_object* v___y_6593_, lean_object* v___y_6594_){
_start:
{
uint8_t v___x_6601_; lean_object* v___x_6602_; 
v___x_6601_ = 0;
v___x_6602_ = l_Lean_Syntax_getRange_x3f(v_leadingTk_6591_, v___x_6601_);
if (lean_obj_tag(v___x_6602_) == 1)
{
lean_object* v_val_6603_; lean_object* v_str_6604_; lean_object* v_startPos_6605_; lean_object* v_stopPos_6606_; lean_object* v___x_6608_; uint8_t v_isShared_6609_; uint8_t v_isSharedCheck_6629_; 
v_val_6603_ = lean_ctor_get(v___x_6602_, 0);
lean_inc(v_val_6603_);
lean_dec_ref_known(v___x_6602_, 1);
v_str_6604_ = lean_ctor_get(v_leading_6592_, 0);
v_startPos_6605_ = lean_ctor_get(v_leading_6592_, 1);
v_stopPos_6606_ = lean_ctor_get(v_leading_6592_, 2);
v_isSharedCheck_6629_ = !lean_is_exclusive(v_leading_6592_);
if (v_isSharedCheck_6629_ == 0)
{
v___x_6608_ = v_leading_6592_;
v_isShared_6609_ = v_isSharedCheck_6629_;
goto v_resetjp_6607_;
}
else
{
lean_inc(v_stopPos_6606_);
lean_inc(v_startPos_6605_);
lean_inc(v_str_6604_);
lean_dec(v_leading_6592_);
v___x_6608_ = lean_box(0);
v_isShared_6609_ = v_isSharedCheck_6629_;
goto v_resetjp_6607_;
}
v_resetjp_6607_:
{
uint8_t v___x_6610_; 
v___x_6610_ = lean_string_is_valid_pos(v_str_6604_, v_startPos_6605_);
if (v___x_6610_ == 0)
{
lean_del_object(v___x_6608_);
lean_dec(v_stopPos_6606_);
lean_dec(v_startPos_6605_);
lean_dec_ref(v_str_6604_);
lean_dec(v_val_6603_);
goto v___jp_6595_;
}
else
{
uint8_t v___x_6611_; 
v___x_6611_ = lean_string_is_valid_pos(v_str_6604_, v_stopPos_6606_);
if (v___x_6611_ == 0)
{
lean_del_object(v___x_6608_);
lean_dec(v_stopPos_6606_);
lean_dec(v_startPos_6605_);
lean_dec_ref(v_str_6604_);
lean_dec(v_val_6603_);
goto v___jp_6595_;
}
else
{
uint8_t v___x_6612_; 
v___x_6612_ = lean_nat_dec_le(v_startPos_6605_, v_stopPos_6606_);
if (v___x_6612_ == 0)
{
lean_del_object(v___x_6608_);
lean_dec(v_stopPos_6606_);
lean_dec(v_startPos_6605_);
lean_dec_ref(v_str_6604_);
lean_dec(v_val_6603_);
goto v___jp_6595_;
}
else
{
lean_object* v_lineInfos_6613_; lean_object* v___x_6615_; 
lean_dec(v_leadingTk_6591_);
v_lineInfos_6613_ = lean_ctor_get(v___y_6593_, 4);
if (v_isShared_6609_ == 0)
{
v___x_6615_ = v___x_6608_;
goto v_reusejp_6614_;
}
else
{
lean_object* v_reuseFailAlloc_6628_; 
v_reuseFailAlloc_6628_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6628_, 0, v_str_6604_);
lean_ctor_set(v_reuseFailAlloc_6628_, 1, v_startPos_6605_);
lean_ctor_set(v_reuseFailAlloc_6628_, 2, v_stopPos_6606_);
v___x_6615_ = v_reuseFailAlloc_6628_;
goto v_reusejp_6614_;
}
v_reusejp_6614_:
{
uint8_t v___x_6616_; lean_object* v___x_6617_; lean_object* v___x_6618_; lean_object* v_fst_6619_; lean_object* v___x_6621_; uint8_t v_isShared_6622_; uint8_t v_isSharedCheck_6626_; 
v___x_6616_ = 0;
lean_inc_ref(v___x_6615_);
v___x_6617_ = l_Lean_Fmt_parseComments(v_lineInfos_6613_, v_val_6603_, v___x_6616_, v___x_6615_);
v___x_6618_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v___x_6617_, v___x_6615_, v___x_6612_);
lean_dec_ref(v___x_6615_);
lean_dec_ref(v___x_6617_);
v_fst_6619_ = lean_ctor_get(v___x_6618_, 0);
v_isSharedCheck_6626_ = !lean_is_exclusive(v___x_6618_);
if (v_isSharedCheck_6626_ == 0)
{
lean_object* v_unused_6627_; 
v_unused_6627_ = lean_ctor_get(v___x_6618_, 1);
lean_dec(v_unused_6627_);
v___x_6621_ = v___x_6618_;
v_isShared_6622_ = v_isSharedCheck_6626_;
goto v_resetjp_6620_;
}
else
{
lean_inc(v_fst_6619_);
lean_dec(v___x_6618_);
v___x_6621_ = lean_box(0);
v_isShared_6622_ = v_isSharedCheck_6626_;
goto v_resetjp_6620_;
}
v_resetjp_6620_:
{
lean_object* v___x_6624_; 
if (v_isShared_6622_ == 0)
{
lean_ctor_set(v___x_6621_, 1, v___y_6594_);
v___x_6624_ = v___x_6621_;
goto v_reusejp_6623_;
}
else
{
lean_object* v_reuseFailAlloc_6625_; 
v_reuseFailAlloc_6625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6625_, 0, v_fst_6619_);
lean_ctor_set(v_reuseFailAlloc_6625_, 1, v___y_6594_);
v___x_6624_ = v_reuseFailAlloc_6625_;
goto v_reusejp_6623_;
}
v_reusejp_6623_:
{
return v___x_6624_;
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
lean_object* v___x_6630_; lean_object* v___x_6631_; lean_object* v___x_6632_; lean_object* v___x_6633_; lean_object* v___x_6634_; 
lean_dec(v___x_6602_);
lean_dec_ref(v_leading_6592_);
v___x_6630_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0));
v___x_6631_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1));
v___x_6632_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6632_, 0, v_leadingTk_6591_);
lean_ctor_set(v___x_6632_, 1, v___x_6630_);
lean_ctor_set(v___x_6632_, 2, v___x_6631_);
v___x_6633_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6633_, 0, v___x_6632_);
v___x_6634_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6634_, 0, v___x_6633_);
lean_ctor_set(v___x_6634_, 1, v___y_6594_);
return v___x_6634_;
}
v___jp_6595_:
{
lean_object* v___x_6596_; lean_object* v___x_6597_; lean_object* v___x_6598_; lean_object* v___x_6599_; lean_object* v___x_6600_; 
v___x_6596_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_6597_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_6598_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6598_, 0, v_leadingTk_6591_);
lean_ctor_set(v___x_6598_, 1, v___x_6596_);
lean_ctor_set(v___x_6598_, 2, v___x_6597_);
v___x_6599_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6599_, 0, v___x_6598_);
v___x_6600_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6600_, 0, v___x_6599_);
lean_ctor_set(v___x_6600_, 1, v___y_6594_);
return v___x_6600_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___boxed(lean_object* v_leadingTk_6635_, lean_object* v_leading_6636_, lean_object* v___y_6637_, lean_object* v___y_6638_){
_start:
{
lean_object* v_res_6639_; 
v_res_6639_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0(v_leadingTk_6635_, v_leading_6636_, v___y_6637_, v___y_6638_);
lean_dec_ref(v___y_6637_);
return v_res_6639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments(lean_object* v_stx_6641_, lean_object* v_a_6642_, lean_object* v_a_6643_){
_start:
{
lean_object* v___f_6644_; lean_object* v___x_6645_; 
v___f_6644_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___closed__0));
v___x_6645_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_6641_, v___f_6644_, v_a_6642_, v_a_6643_);
return v___x_6645_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___boxed(lean_object* v_stx_6646_, lean_object* v_a_6647_, lean_object* v_a_6648_){
_start:
{
lean_object* v_res_6649_; 
v_res_6649_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments(v_stx_6646_, v_a_6647_, v_a_6648_);
lean_dec_ref(v_a_6647_);
return v_res_6649_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0(uint8_t v_atleastOneNewline_6650_, lean_object* v_trailingTk_6651_, lean_object* v_trailing_6652_, lean_object* v___y_6653_, lean_object* v___y_6654_){
_start:
{
uint8_t v___x_6661_; lean_object* v___x_6662_; 
v___x_6661_ = 0;
v___x_6662_ = l_Lean_Syntax_getRange_x3f(v_trailingTk_6651_, v___x_6661_);
if (lean_obj_tag(v___x_6662_) == 1)
{
lean_object* v_val_6663_; lean_object* v_str_6664_; lean_object* v_startPos_6665_; lean_object* v_stopPos_6666_; lean_object* v___x_6668_; uint8_t v_isShared_6669_; uint8_t v_isSharedCheck_6720_; 
v_val_6663_ = lean_ctor_get(v___x_6662_, 0);
lean_inc(v_val_6663_);
lean_dec_ref_known(v___x_6662_, 1);
v_str_6664_ = lean_ctor_get(v_trailing_6652_, 0);
v_startPos_6665_ = lean_ctor_get(v_trailing_6652_, 1);
v_stopPos_6666_ = lean_ctor_get(v_trailing_6652_, 2);
v_isSharedCheck_6720_ = !lean_is_exclusive(v_trailing_6652_);
if (v_isSharedCheck_6720_ == 0)
{
v___x_6668_ = v_trailing_6652_;
v_isShared_6669_ = v_isSharedCheck_6720_;
goto v_resetjp_6667_;
}
else
{
lean_inc(v_stopPos_6666_);
lean_inc(v_startPos_6665_);
lean_inc(v_str_6664_);
lean_dec(v_trailing_6652_);
v___x_6668_ = lean_box(0);
v_isShared_6669_ = v_isSharedCheck_6720_;
goto v_resetjp_6667_;
}
v_resetjp_6667_:
{
uint8_t v___x_6670_; 
v___x_6670_ = lean_string_is_valid_pos(v_str_6664_, v_startPos_6665_);
if (v___x_6670_ == 0)
{
lean_del_object(v___x_6668_);
lean_dec(v_stopPos_6666_);
lean_dec(v_startPos_6665_);
lean_dec_ref(v_str_6664_);
lean_dec(v_val_6663_);
goto v___jp_6655_;
}
else
{
uint8_t v___x_6671_; 
v___x_6671_ = lean_string_is_valid_pos(v_str_6664_, v_stopPos_6666_);
if (v___x_6671_ == 0)
{
lean_del_object(v___x_6668_);
lean_dec(v_stopPos_6666_);
lean_dec(v_startPos_6665_);
lean_dec_ref(v_str_6664_);
lean_dec(v_val_6663_);
goto v___jp_6655_;
}
else
{
uint8_t v___x_6672_; 
v___x_6672_ = lean_nat_dec_le(v_startPos_6665_, v_stopPos_6666_);
if (v___x_6672_ == 0)
{
lean_del_object(v___x_6668_);
lean_dec(v_stopPos_6666_);
lean_dec(v_startPos_6665_);
lean_dec_ref(v_str_6664_);
lean_dec(v_val_6663_);
goto v___jp_6655_;
}
else
{
lean_object* v_lineInfos_6673_; lean_object* v___x_6675_; 
lean_dec(v_trailingTk_6651_);
v_lineInfos_6673_ = lean_ctor_get(v___y_6653_, 4);
if (v_isShared_6669_ == 0)
{
v___x_6675_ = v___x_6668_;
goto v_reusejp_6674_;
}
else
{
lean_object* v_reuseFailAlloc_6719_; 
v_reuseFailAlloc_6719_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6719_, 0, v_str_6664_);
lean_ctor_set(v_reuseFailAlloc_6719_, 1, v_startPos_6665_);
lean_ctor_set(v_reuseFailAlloc_6719_, 2, v_stopPos_6666_);
v___x_6675_ = v_reuseFailAlloc_6719_;
goto v_reusejp_6674_;
}
v_reusejp_6674_:
{
lean_object* v___y_6677_; uint8_t v___x_6710_; lean_object* v___x_6711_; lean_object* v___x_6712_; lean_object* v___x_6713_; lean_object* v___x_6714_; uint8_t v___x_6715_; 
v___x_6710_ = 1;
lean_inc_ref(v___x_6675_);
v___x_6711_ = l_Lean_Fmt_parseComments(v_lineInfos_6673_, v_val_6663_, v___x_6710_, v___x_6675_);
v___x_6712_ = lean_unsigned_to_nat(0u);
v___x_6713_ = lean_array_get_size(v___x_6711_);
v___x_6714_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1));
v___x_6715_ = lean_nat_dec_lt(v___x_6712_, v___x_6713_);
if (v___x_6715_ == 0)
{
lean_dec_ref(v___x_6711_);
v___y_6677_ = v___x_6714_;
goto v___jp_6676_;
}
else
{
size_t v___x_6716_; size_t v___x_6717_; lean_object* v___x_6718_; 
v___x_6716_ = ((size_t)0ULL);
v___x_6717_ = lean_usize_of_nat(v___x_6713_);
v___x_6718_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v___x_6711_, v___x_6716_, v___x_6717_, v___x_6714_);
lean_dec_ref(v___x_6711_);
v___y_6677_ = v___x_6718_;
goto v___jp_6676_;
}
v___jp_6676_:
{
lean_object* v___x_6678_; lean_object* v_snd_6679_; uint8_t v___x_6680_; 
v___x_6678_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v___y_6677_, v___x_6675_, v___x_6661_);
lean_dec_ref(v___x_6675_);
lean_dec_ref(v___y_6677_);
v_snd_6679_ = lean_ctor_get(v___x_6678_, 1);
v___x_6680_ = lean_unbox(v_snd_6679_);
if (v___x_6680_ == 0)
{
if (v_atleastOneNewline_6650_ == 0)
{
lean_object* v_fst_6681_; lean_object* v___x_6683_; uint8_t v_isShared_6684_; uint8_t v_isSharedCheck_6688_; 
v_fst_6681_ = lean_ctor_get(v___x_6678_, 0);
v_isSharedCheck_6688_ = !lean_is_exclusive(v___x_6678_);
if (v_isSharedCheck_6688_ == 0)
{
lean_object* v_unused_6689_; 
v_unused_6689_ = lean_ctor_get(v___x_6678_, 1);
lean_dec(v_unused_6689_);
v___x_6683_ = v___x_6678_;
v_isShared_6684_ = v_isSharedCheck_6688_;
goto v_resetjp_6682_;
}
else
{
lean_inc(v_fst_6681_);
lean_dec(v___x_6678_);
v___x_6683_ = lean_box(0);
v_isShared_6684_ = v_isSharedCheck_6688_;
goto v_resetjp_6682_;
}
v_resetjp_6682_:
{
lean_object* v___x_6686_; 
if (v_isShared_6684_ == 0)
{
lean_ctor_set(v___x_6683_, 1, v___y_6654_);
v___x_6686_ = v___x_6683_;
goto v_reusejp_6685_;
}
else
{
lean_object* v_reuseFailAlloc_6687_; 
v_reuseFailAlloc_6687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6687_, 0, v_fst_6681_);
lean_ctor_set(v_reuseFailAlloc_6687_, 1, v___y_6654_);
v___x_6686_ = v_reuseFailAlloc_6687_;
goto v_reusejp_6685_;
}
v_reusejp_6685_:
{
return v___x_6686_;
}
}
}
else
{
lean_object* v_fst_6690_; lean_object* v___x_6692_; uint8_t v_isShared_6693_; uint8_t v_isSharedCheck_6699_; 
v_fst_6690_ = lean_ctor_get(v___x_6678_, 0);
v_isSharedCheck_6699_ = !lean_is_exclusive(v___x_6678_);
if (v_isSharedCheck_6699_ == 0)
{
lean_object* v_unused_6700_; 
v_unused_6700_ = lean_ctor_get(v___x_6678_, 1);
lean_dec(v_unused_6700_);
v___x_6692_ = v___x_6678_;
v_isShared_6693_ = v_isSharedCheck_6699_;
goto v_resetjp_6691_;
}
else
{
lean_inc(v_fst_6690_);
lean_dec(v___x_6678_);
v___x_6692_ = lean_box(0);
v_isShared_6693_ = v_isSharedCheck_6699_;
goto v_resetjp_6691_;
}
v_resetjp_6691_:
{
lean_object* v___x_6694_; lean_object* v___x_6695_; lean_object* v___x_6697_; 
v___x_6694_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6695_ = lean_array_push(v_fst_6690_, v___x_6694_);
if (v_isShared_6693_ == 0)
{
lean_ctor_set(v___x_6692_, 1, v___y_6654_);
lean_ctor_set(v___x_6692_, 0, v___x_6695_);
v___x_6697_ = v___x_6692_;
goto v_reusejp_6696_;
}
else
{
lean_object* v_reuseFailAlloc_6698_; 
v_reuseFailAlloc_6698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6698_, 0, v___x_6695_);
lean_ctor_set(v_reuseFailAlloc_6698_, 1, v___y_6654_);
v___x_6697_ = v_reuseFailAlloc_6698_;
goto v_reusejp_6696_;
}
v_reusejp_6696_:
{
return v___x_6697_;
}
}
}
}
else
{
lean_object* v_fst_6701_; lean_object* v___x_6703_; uint8_t v_isShared_6704_; uint8_t v_isSharedCheck_6708_; 
v_fst_6701_ = lean_ctor_get(v___x_6678_, 0);
v_isSharedCheck_6708_ = !lean_is_exclusive(v___x_6678_);
if (v_isSharedCheck_6708_ == 0)
{
lean_object* v_unused_6709_; 
v_unused_6709_ = lean_ctor_get(v___x_6678_, 1);
lean_dec(v_unused_6709_);
v___x_6703_ = v___x_6678_;
v_isShared_6704_ = v_isSharedCheck_6708_;
goto v_resetjp_6702_;
}
else
{
lean_inc(v_fst_6701_);
lean_dec(v___x_6678_);
v___x_6703_ = lean_box(0);
v_isShared_6704_ = v_isSharedCheck_6708_;
goto v_resetjp_6702_;
}
v_resetjp_6702_:
{
lean_object* v___x_6706_; 
if (v_isShared_6704_ == 0)
{
lean_ctor_set(v___x_6703_, 1, v___y_6654_);
v___x_6706_ = v___x_6703_;
goto v_reusejp_6705_;
}
else
{
lean_object* v_reuseFailAlloc_6707_; 
v_reuseFailAlloc_6707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6707_, 0, v_fst_6701_);
lean_ctor_set(v_reuseFailAlloc_6707_, 1, v___y_6654_);
v___x_6706_ = v_reuseFailAlloc_6707_;
goto v_reusejp_6705_;
}
v_reusejp_6705_:
{
return v___x_6706_;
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
lean_object* v___x_6721_; lean_object* v___x_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; lean_object* v___x_6725_; 
lean_dec(v___x_6662_);
lean_dec_ref(v_trailing_6652_);
v___x_6721_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0));
v___x_6722_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1));
v___x_6723_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6723_, 0, v_trailingTk_6651_);
lean_ctor_set(v___x_6723_, 1, v___x_6721_);
lean_ctor_set(v___x_6723_, 2, v___x_6722_);
v___x_6724_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6724_, 0, v___x_6723_);
v___x_6725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6725_, 0, v___x_6724_);
lean_ctor_set(v___x_6725_, 1, v___y_6654_);
return v___x_6725_;
}
v___jp_6655_:
{
lean_object* v___x_6656_; lean_object* v___x_6657_; lean_object* v___x_6658_; lean_object* v___x_6659_; lean_object* v___x_6660_; 
v___x_6656_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_6657_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_6658_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6658_, 0, v_trailingTk_6651_);
lean_ctor_set(v___x_6658_, 1, v___x_6656_);
lean_ctor_set(v___x_6658_, 2, v___x_6657_);
v___x_6659_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6659_, 0, v___x_6658_);
v___x_6660_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6660_, 0, v___x_6659_);
lean_ctor_set(v___x_6660_, 1, v___y_6654_);
return v___x_6660_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0___boxed(lean_object* v_atleastOneNewline_6726_, lean_object* v_trailingTk_6727_, lean_object* v_trailing_6728_, lean_object* v___y_6729_, lean_object* v___y_6730_){
_start:
{
uint8_t v_atleastOneNewline_boxed_6731_; lean_object* v_res_6732_; 
v_atleastOneNewline_boxed_6731_ = lean_unbox(v_atleastOneNewline_6726_);
v_res_6732_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0(v_atleastOneNewline_boxed_6731_, v_trailingTk_6727_, v_trailing_6728_, v___y_6729_, v___y_6730_);
lean_dec_ref(v___y_6729_);
return v_res_6732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(lean_object* v_stx_6733_, uint8_t v_atleastOneNewline_6734_, lean_object* v_a_6735_, lean_object* v_a_6736_){
_start:
{
lean_object* v___x_6737_; lean_object* v___f_6738_; lean_object* v___x_6739_; 
v___x_6737_ = lean_box(v_atleastOneNewline_6734_);
v___f_6738_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0___boxed), 5, 1);
lean_closure_set(v___f_6738_, 0, v___x_6737_);
v___x_6739_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_6733_, v___f_6738_, v_a_6735_, v_a_6736_);
return v___x_6739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___boxed(lean_object* v_stx_6740_, lean_object* v_atleastOneNewline_6741_, lean_object* v_a_6742_, lean_object* v_a_6743_){
_start:
{
uint8_t v_atleastOneNewline_boxed_6744_; lean_object* v_res_6745_; 
v_atleastOneNewline_boxed_6744_ = lean_unbox(v_atleastOneNewline_6741_);
v_res_6745_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v_stx_6740_, v_atleastOneNewline_boxed_6744_, v_a_6742_, v_a_6743_);
lean_dec_ref(v_a_6742_);
return v_res_6745_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(lean_object* v_upperBound_6746_, lean_object* v_stxs_6747_, lean_object* v_f_6748_, lean_object* v___x_6749_, lean_object* v_a_6750_, lean_object* v_b_6751_, lean_object* v___y_6752_, lean_object* v___y_6753_){
_start:
{
uint8_t v___x_6754_; 
v___x_6754_ = lean_nat_dec_lt(v_a_6750_, v_upperBound_6746_);
if (v___x_6754_ == 0)
{
lean_object* v___x_6755_; 
lean_dec(v_a_6750_);
lean_dec_ref(v_f_6748_);
v___x_6755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6755_, 0, v_b_6751_);
lean_ctor_set(v___x_6755_, 1, v___y_6753_);
return v___x_6755_;
}
else
{
lean_object* v___x_6756_; lean_object* v___x_6757_; 
v___x_6756_ = lean_array_fget_borrowed(v_stxs_6747_, v_a_6750_);
lean_inc_ref(v_f_6748_);
lean_inc_ref(v___y_6752_);
lean_inc(v___x_6756_);
v___x_6757_ = lean_apply_3(v_f_6748_, v___x_6756_, v___y_6752_, v___y_6753_);
if (lean_obj_tag(v___x_6757_) == 0)
{
lean_object* v_a_6758_; lean_object* v_a_6759_; lean_object* v___x_6760_; lean_object* v___y_6762_; lean_object* v___x_6787_; uint8_t v___x_6788_; 
v_a_6758_ = lean_ctor_get(v___x_6757_, 0);
lean_inc(v_a_6758_);
v_a_6759_ = lean_ctor_get(v___x_6757_, 1);
lean_inc(v_a_6759_);
lean_dec_ref_known(v___x_6757_, 2);
v___x_6760_ = lean_unsigned_to_nat(1u);
v___x_6787_ = lean_nat_sub(v___x_6749_, v___x_6760_);
v___x_6788_ = lean_nat_dec_lt(v_a_6750_, v___x_6787_);
lean_dec(v___x_6787_);
if (v___x_6788_ == 0)
{
lean_object* v___x_6789_; lean_object* v___x_6790_; 
v___x_6789_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_6790_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_6751_, v_a_6758_, v___x_6789_, v___y_6752_, v_a_6759_);
v___y_6762_ = v___x_6790_;
goto v___jp_6761_;
}
else
{
lean_object* v___x_6791_; 
lean_inc(v___x_6756_);
v___x_6791_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v___x_6756_, v___x_6788_, v___y_6752_, v_a_6759_);
if (lean_obj_tag(v___x_6791_) == 0)
{
lean_object* v_a_6792_; lean_object* v_a_6793_; lean_object* v___x_6794_; 
v_a_6792_ = lean_ctor_get(v___x_6791_, 0);
lean_inc(v_a_6792_);
v_a_6793_ = lean_ctor_get(v___x_6791_, 1);
lean_inc(v_a_6793_);
lean_dec_ref_known(v___x_6791_, 2);
v___x_6794_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_6751_, v_a_6758_, v_a_6792_, v___y_6752_, v_a_6793_);
v___y_6762_ = v___x_6794_;
goto v___jp_6761_;
}
else
{
lean_object* v_a_6795_; lean_object* v_a_6796_; lean_object* v___x_6798_; uint8_t v_isShared_6799_; uint8_t v_isSharedCheck_6803_; 
lean_dec(v_a_6758_);
lean_dec_ref(v_b_6751_);
lean_dec(v_a_6750_);
lean_dec_ref(v_f_6748_);
v_a_6795_ = lean_ctor_get(v___x_6791_, 0);
v_a_6796_ = lean_ctor_get(v___x_6791_, 1);
v_isSharedCheck_6803_ = !lean_is_exclusive(v___x_6791_);
if (v_isSharedCheck_6803_ == 0)
{
v___x_6798_ = v___x_6791_;
v_isShared_6799_ = v_isSharedCheck_6803_;
goto v_resetjp_6797_;
}
else
{
lean_inc(v_a_6796_);
lean_inc(v_a_6795_);
lean_dec(v___x_6791_);
v___x_6798_ = lean_box(0);
v_isShared_6799_ = v_isSharedCheck_6803_;
goto v_resetjp_6797_;
}
v_resetjp_6797_:
{
lean_object* v___x_6801_; 
if (v_isShared_6799_ == 0)
{
v___x_6801_ = v___x_6798_;
goto v_reusejp_6800_;
}
else
{
lean_object* v_reuseFailAlloc_6802_; 
v_reuseFailAlloc_6802_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6802_, 0, v_a_6795_);
lean_ctor_set(v_reuseFailAlloc_6802_, 1, v_a_6796_);
v___x_6801_ = v_reuseFailAlloc_6802_;
goto v_reusejp_6800_;
}
v_reusejp_6800_:
{
return v___x_6801_;
}
}
}
}
v___jp_6761_:
{
if (lean_obj_tag(v___y_6762_) == 0)
{
lean_object* v_a_6763_; 
v_a_6763_ = lean_ctor_get(v___y_6762_, 0);
lean_inc(v_a_6763_);
if (lean_obj_tag(v_a_6763_) == 0)
{
lean_object* v_a_6764_; lean_object* v___x_6766_; uint8_t v_isShared_6767_; uint8_t v_isSharedCheck_6772_; 
lean_dec(v_a_6750_);
lean_dec_ref(v_f_6748_);
v_a_6764_ = lean_ctor_get(v___y_6762_, 1);
v_isSharedCheck_6772_ = !lean_is_exclusive(v___y_6762_);
if (v_isSharedCheck_6772_ == 0)
{
lean_object* v_unused_6773_; 
v_unused_6773_ = lean_ctor_get(v___y_6762_, 0);
lean_dec(v_unused_6773_);
v___x_6766_ = v___y_6762_;
v_isShared_6767_ = v_isSharedCheck_6772_;
goto v_resetjp_6765_;
}
else
{
lean_inc(v_a_6764_);
lean_dec(v___y_6762_);
v___x_6766_ = lean_box(0);
v_isShared_6767_ = v_isSharedCheck_6772_;
goto v_resetjp_6765_;
}
v_resetjp_6765_:
{
lean_object* v_a_6768_; lean_object* v___x_6770_; 
v_a_6768_ = lean_ctor_get(v_a_6763_, 0);
lean_inc(v_a_6768_);
lean_dec_ref_known(v_a_6763_, 1);
if (v_isShared_6767_ == 0)
{
lean_ctor_set(v___x_6766_, 0, v_a_6768_);
v___x_6770_ = v___x_6766_;
goto v_reusejp_6769_;
}
else
{
lean_object* v_reuseFailAlloc_6771_; 
v_reuseFailAlloc_6771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6771_, 0, v_a_6768_);
lean_ctor_set(v_reuseFailAlloc_6771_, 1, v_a_6764_);
v___x_6770_ = v_reuseFailAlloc_6771_;
goto v_reusejp_6769_;
}
v_reusejp_6769_:
{
return v___x_6770_;
}
}
}
else
{
lean_object* v_a_6774_; lean_object* v_a_6775_; lean_object* v___x_6776_; 
v_a_6774_ = lean_ctor_get(v___y_6762_, 1);
lean_inc(v_a_6774_);
lean_dec_ref_known(v___y_6762_, 2);
v_a_6775_ = lean_ctor_get(v_a_6763_, 0);
lean_inc(v_a_6775_);
lean_dec_ref_known(v_a_6763_, 1);
v___x_6776_ = lean_nat_add(v_a_6750_, v___x_6760_);
lean_dec(v_a_6750_);
v_a_6750_ = v___x_6776_;
v_b_6751_ = v_a_6775_;
v___y_6753_ = v_a_6774_;
goto _start;
}
}
else
{
lean_object* v_a_6778_; lean_object* v_a_6779_; lean_object* v___x_6781_; uint8_t v_isShared_6782_; uint8_t v_isSharedCheck_6786_; 
lean_dec(v_a_6750_);
lean_dec_ref(v_f_6748_);
v_a_6778_ = lean_ctor_get(v___y_6762_, 0);
v_a_6779_ = lean_ctor_get(v___y_6762_, 1);
v_isSharedCheck_6786_ = !lean_is_exclusive(v___y_6762_);
if (v_isSharedCheck_6786_ == 0)
{
v___x_6781_ = v___y_6762_;
v_isShared_6782_ = v_isSharedCheck_6786_;
goto v_resetjp_6780_;
}
else
{
lean_inc(v_a_6779_);
lean_inc(v_a_6778_);
lean_dec(v___y_6762_);
v___x_6781_ = lean_box(0);
v_isShared_6782_ = v_isSharedCheck_6786_;
goto v_resetjp_6780_;
}
v_resetjp_6780_:
{
lean_object* v___x_6784_; 
if (v_isShared_6782_ == 0)
{
v___x_6784_ = v___x_6781_;
goto v_reusejp_6783_;
}
else
{
lean_object* v_reuseFailAlloc_6785_; 
v_reuseFailAlloc_6785_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6785_, 0, v_a_6778_);
lean_ctor_set(v_reuseFailAlloc_6785_, 1, v_a_6779_);
v___x_6784_ = v_reuseFailAlloc_6785_;
goto v_reusejp_6783_;
}
v_reusejp_6783_:
{
return v___x_6784_;
}
}
}
}
}
else
{
lean_object* v_a_6804_; lean_object* v_a_6805_; lean_object* v___x_6807_; uint8_t v_isShared_6808_; uint8_t v_isSharedCheck_6812_; 
lean_dec_ref(v_b_6751_);
lean_dec(v_a_6750_);
lean_dec_ref(v_f_6748_);
v_a_6804_ = lean_ctor_get(v___x_6757_, 0);
v_a_6805_ = lean_ctor_get(v___x_6757_, 1);
v_isSharedCheck_6812_ = !lean_is_exclusive(v___x_6757_);
if (v_isSharedCheck_6812_ == 0)
{
v___x_6807_ = v___x_6757_;
v_isShared_6808_ = v_isSharedCheck_6812_;
goto v_resetjp_6806_;
}
else
{
lean_inc(v_a_6805_);
lean_inc(v_a_6804_);
lean_dec(v___x_6757_);
v___x_6807_ = lean_box(0);
v_isShared_6808_ = v_isSharedCheck_6812_;
goto v_resetjp_6806_;
}
v_resetjp_6806_:
{
lean_object* v___x_6810_; 
if (v_isShared_6808_ == 0)
{
v___x_6810_ = v___x_6807_;
goto v_reusejp_6809_;
}
else
{
lean_object* v_reuseFailAlloc_6811_; 
v_reuseFailAlloc_6811_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6811_, 0, v_a_6804_);
lean_ctor_set(v_reuseFailAlloc_6811_, 1, v_a_6805_);
v___x_6810_ = v_reuseFailAlloc_6811_;
goto v_reusejp_6809_;
}
v_reusejp_6809_:
{
return v___x_6810_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg___boxed(lean_object* v_upperBound_6813_, lean_object* v_stxs_6814_, lean_object* v_f_6815_, lean_object* v___x_6816_, lean_object* v_a_6817_, lean_object* v_b_6818_, lean_object* v___y_6819_, lean_object* v___y_6820_){
_start:
{
lean_object* v_res_6821_; 
v_res_6821_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v_upperBound_6813_, v_stxs_6814_, v_f_6815_, v___x_6816_, v_a_6817_, v_b_6818_, v___y_6819_, v___y_6820_);
lean_dec_ref(v___y_6819_);
lean_dec(v___x_6816_);
lean_dec_ref(v_stxs_6814_);
lean_dec(v_upperBound_6813_);
return v_res_6821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(lean_object* v_f_6822_, lean_object* v_stxs_6823_, lean_object* v_a_6824_, lean_object* v_a_6825_){
_start:
{
lean_object* v___x_6826_; lean_object* v___x_6827_; uint8_t v___x_6828_; 
v___x_6826_ = lean_array_get_size(v_stxs_6823_);
v___x_6827_ = lean_unsigned_to_nat(1u);
v___x_6828_ = lean_nat_dec_eq(v___x_6826_, v___x_6827_);
if (v___x_6828_ == 0)
{
lean_object* v___x_6829_; lean_object* v_acc_6830_; lean_object* v___x_6831_; 
v___x_6829_ = lean_unsigned_to_nat(0u);
v_acc_6830_ = ((lean_object*)(l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0));
v___x_6831_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v___x_6826_, v_stxs_6823_, v_f_6822_, v___x_6826_, v___x_6829_, v_acc_6830_, v_a_6824_, v_a_6825_);
if (lean_obj_tag(v___x_6831_) == 0)
{
lean_object* v_a_6832_; lean_object* v_a_6833_; lean_object* v___x_6835_; uint8_t v_isShared_6836_; uint8_t v_isSharedCheck_6841_; 
v_a_6832_ = lean_ctor_get(v___x_6831_, 0);
v_a_6833_ = lean_ctor_get(v___x_6831_, 1);
v_isSharedCheck_6841_ = !lean_is_exclusive(v___x_6831_);
if (v_isSharedCheck_6841_ == 0)
{
v___x_6835_ = v___x_6831_;
v_isShared_6836_ = v_isSharedCheck_6841_;
goto v_resetjp_6834_;
}
else
{
lean_inc(v_a_6833_);
lean_inc(v_a_6832_);
lean_dec(v___x_6831_);
v___x_6835_ = lean_box(0);
v_isShared_6836_ = v_isSharedCheck_6841_;
goto v_resetjp_6834_;
}
v_resetjp_6834_:
{
lean_object* v___x_6837_; lean_object* v___x_6839_; 
v___x_6837_ = l_Lean_Fmt_TaggedDoc_join(v_a_6832_);
if (v_isShared_6836_ == 0)
{
lean_ctor_set(v___x_6835_, 0, v___x_6837_);
v___x_6839_ = v___x_6835_;
goto v_reusejp_6838_;
}
else
{
lean_object* v_reuseFailAlloc_6840_; 
v_reuseFailAlloc_6840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6840_, 0, v___x_6837_);
lean_ctor_set(v_reuseFailAlloc_6840_, 1, v_a_6833_);
v___x_6839_ = v_reuseFailAlloc_6840_;
goto v_reusejp_6838_;
}
v_reusejp_6838_:
{
return v___x_6839_;
}
}
}
else
{
lean_object* v_a_6842_; lean_object* v_a_6843_; lean_object* v___x_6845_; uint8_t v_isShared_6846_; uint8_t v_isSharedCheck_6850_; 
v_a_6842_ = lean_ctor_get(v___x_6831_, 0);
v_a_6843_ = lean_ctor_get(v___x_6831_, 1);
v_isSharedCheck_6850_ = !lean_is_exclusive(v___x_6831_);
if (v_isSharedCheck_6850_ == 0)
{
v___x_6845_ = v___x_6831_;
v_isShared_6846_ = v_isSharedCheck_6850_;
goto v_resetjp_6844_;
}
else
{
lean_inc(v_a_6843_);
lean_inc(v_a_6842_);
lean_dec(v___x_6831_);
v___x_6845_ = lean_box(0);
v_isShared_6846_ = v_isSharedCheck_6850_;
goto v_resetjp_6844_;
}
v_resetjp_6844_:
{
lean_object* v___x_6848_; 
if (v_isShared_6846_ == 0)
{
v___x_6848_ = v___x_6845_;
goto v_reusejp_6847_;
}
else
{
lean_object* v_reuseFailAlloc_6849_; 
v_reuseFailAlloc_6849_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6849_, 0, v_a_6842_);
lean_ctor_set(v_reuseFailAlloc_6849_, 1, v_a_6843_);
v___x_6848_ = v_reuseFailAlloc_6849_;
goto v_reusejp_6847_;
}
v_reusejp_6847_:
{
return v___x_6848_;
}
}
}
}
else
{
lean_object* v___x_6851_; lean_object* v___x_6852_; lean_object* v___x_6853_; lean_object* v___x_6854_; 
v___x_6851_ = lean_box(0);
v___x_6852_ = lean_unsigned_to_nat(0u);
v___x_6853_ = lean_array_get_borrowed(v___x_6851_, v_stxs_6823_, v___x_6852_);
lean_inc_ref(v_a_6824_);
lean_inc(v___x_6853_);
v___x_6854_ = lean_apply_3(v_f_6822_, v___x_6853_, v_a_6824_, v_a_6825_);
return v___x_6854_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith___boxed(lean_object* v_f_6855_, lean_object* v_stxs_6856_, lean_object* v_a_6857_, lean_object* v_a_6858_){
_start:
{
lean_object* v_res_6859_; 
v_res_6859_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(v_f_6855_, v_stxs_6856_, v_a_6857_, v_a_6858_);
lean_dec_ref(v_a_6857_);
lean_dec_ref(v_stxs_6856_);
return v_res_6859_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0(lean_object* v_upperBound_6860_, lean_object* v_stxs_6861_, lean_object* v_f_6862_, lean_object* v___x_6863_, lean_object* v_inst_6864_, lean_object* v_R_6865_, lean_object* v_a_6866_, lean_object* v_b_6867_, lean_object* v_c_6868_, lean_object* v___y_6869_, lean_object* v___y_6870_){
_start:
{
lean_object* v___x_6871_; 
v___x_6871_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v_upperBound_6860_, v_stxs_6861_, v_f_6862_, v___x_6863_, v_a_6866_, v_b_6867_, v___y_6869_, v___y_6870_);
return v___x_6871_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___boxed(lean_object* v_upperBound_6872_, lean_object* v_stxs_6873_, lean_object* v_f_6874_, lean_object* v___x_6875_, lean_object* v_inst_6876_, lean_object* v_R_6877_, lean_object* v_a_6878_, lean_object* v_b_6879_, lean_object* v_c_6880_, lean_object* v___y_6881_, lean_object* v___y_6882_){
_start:
{
lean_object* v_res_6883_; 
v_res_6883_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0(v_upperBound_6872_, v_stxs_6873_, v_f_6874_, v___x_6875_, v_inst_6876_, v_R_6877_, v_a_6878_, v_b_6879_, v_c_6880_, v___y_6881_, v___y_6882_);
lean_dec_ref(v___y_6881_);
lean_dec(v___x_6875_);
lean_dec_ref(v_stxs_6873_);
lean_dec(v_upperBound_6872_);
return v_res_6883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(lean_object* v_stxs_6884_, lean_object* v_a_6885_, lean_object* v_a_6886_){
_start:
{
lean_object* v___x_6887_; lean_object* v___x_6888_; 
v___x_6887_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmt___boxed), 3, 0);
v___x_6888_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(v___x_6887_, v_stxs_6884_, v_a_6885_, v_a_6886_);
return v___x_6888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments___boxed(lean_object* v_stxs_6889_, lean_object* v_a_6890_, lean_object* v_a_6891_){
_start:
{
lean_object* v_res_6892_; 
v_res_6892_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(v_stxs_6889_, v_a_6890_, v_a_6891_);
lean_dec_ref(v_a_6890_);
lean_dec_ref(v_stxs_6889_);
return v_res_6892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg(lean_object* v_x_6893_){
_start:
{
lean_object* v___x_6894_; 
v___x_6894_ = lean_obj_tag_nat(v_x_6893_);
return v___x_6894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg___boxed(lean_object* v_x_6895_){
_start:
{
lean_object* v_res_6896_; 
v_res_6896_ = l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg(v_x_6895_);
lean_dec_ref(v_x_6895_);
return v_res_6896_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl(lean_object* v_sep_6897_, lean_object* v_x_6898_){
_start:
{
lean_object* v___x_6899_; 
v___x_6899_ = lean_obj_tag_nat(v_x_6898_);
return v___x_6899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___boxed(lean_object* v_sep_6900_, lean_object* v_x_6901_){
_start:
{
lean_object* v_res_6902_; 
v_res_6902_ = l_Lean_Fmt_TrailingGroup_ctorIdx___impl(v_sep_6900_, v_x_6901_);
lean_dec_ref(v_x_6901_);
lean_dec_ref(v_sep_6900_);
return v_res_6902_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim___redArg(lean_object* v_t_6903_, lean_object* v_k_6904_){
_start:
{
lean_object* v_g_6905_; lean_object* v___x_6906_; 
v_g_6905_ = lean_ctor_get(v_t_6903_, 0);
lean_inc_ref(v_g_6905_);
lean_dec_ref(v_t_6903_);
v___x_6906_ = lean_apply_1(v_k_6904_, v_g_6905_);
return v___x_6906_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim(lean_object* v_sep_6907_, lean_object* v_motive_6908_, lean_object* v_ctorIdx_6909_, lean_object* v_t_6910_, lean_object* v_h_6911_, lean_object* v_k_6912_){
_start:
{
lean_object* v___x_6913_; 
v___x_6913_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6910_, v_k_6912_);
return v___x_6913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim___boxed(lean_object* v_sep_6914_, lean_object* v_motive_6915_, lean_object* v_ctorIdx_6916_, lean_object* v_t_6917_, lean_object* v_h_6918_, lean_object* v_k_6919_){
_start:
{
lean_object* v_res_6920_; 
v_res_6920_ = l_Lean_Fmt_TrailingGroup_ctorElim(v_sep_6914_, v_motive_6915_, v_ctorIdx_6916_, v_t_6917_, v_h_6918_, v_k_6919_);
lean_dec(v_ctorIdx_6916_);
lean_dec_ref(v_sep_6914_);
return v_res_6920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim___redArg(lean_object* v_t_6921_, lean_object* v_group_6922_){
_start:
{
lean_object* v___x_6923_; 
v___x_6923_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6921_, v_group_6922_);
return v___x_6923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim(lean_object* v_sep_6924_, lean_object* v_motive_6925_, lean_object* v_t_6926_, lean_object* v_h_6927_, lean_object* v_group_6928_){
_start:
{
lean_object* v___x_6929_; 
v___x_6929_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6926_, v_group_6928_);
return v___x_6929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim___boxed(lean_object* v_sep_6930_, lean_object* v_motive_6931_, lean_object* v_t_6932_, lean_object* v_h_6933_, lean_object* v_group_6934_){
_start:
{
lean_object* v_res_6935_; 
v_res_6935_ = l_Lean_Fmt_TrailingGroup_group_elim(v_sep_6930_, v_motive_6931_, v_t_6932_, v_h_6933_, v_group_6934_);
lean_dec_ref(v_sep_6930_);
return v_res_6935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim___redArg(lean_object* v_t_6936_, lean_object* v_trailing_6937_){
_start:
{
lean_object* v___x_6938_; 
v___x_6938_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6936_, v_trailing_6937_);
return v___x_6938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim(lean_object* v_sep_6939_, lean_object* v_motive_6940_, lean_object* v_t_6941_, lean_object* v_h_6942_, lean_object* v_trailing_6943_){
_start:
{
lean_object* v___x_6944_; 
v___x_6944_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6941_, v_trailing_6943_);
return v___x_6944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim___boxed(lean_object* v_sep_6945_, lean_object* v_motive_6946_, lean_object* v_t_6947_, lean_object* v_h_6948_, lean_object* v_trailing_6949_){
_start:
{
lean_object* v_res_6950_; 
v_res_6950_ = l_Lean_Fmt_TrailingGroup_trailing_elim(v_sep_6945_, v_motive_6946_, v_t_6947_, v_h_6948_, v_trailing_6949_);
lean_dec_ref(v_sep_6945_);
return v_res_6950_;
}
}
static lean_object* _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_6951_; lean_object* v___x_6952_; 
v___x_6951_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_6952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6952_, 0, v___x_6951_);
return v___x_6952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg(){
_start:
{
lean_object* v___x_6954_; 
v___x_6954_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0);
return v___x_6954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___boxed(lean_object* v___dummy_6955_){
_start:
{
lean_object* v_res_6956_; 
v_res_6956_ = l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg();
return v_res_6956_;
}
}
static lean_object* _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0(void){
_start:
{
lean_object* v___x_6957_; 
v___x_6957_ = l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg();
return v___x_6957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default(lean_object* v_sep_6958_){
_start:
{
lean_object* v___x_6959_; 
v___x_6959_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___boxed(lean_object* v_sep_6960_){
_start:
{
lean_object* v_res_6961_; 
v_res_6961_ = l_Lean_Fmt_instInhabitedTrailingGroup_default(v_sep_6960_);
lean_dec_ref(v_sep_6960_);
return v_res_6961_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___redArg(){
_start:
{
lean_object* v___x_6963_; 
v___x_6963_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___redArg___boxed(lean_object* v___dummy_6964_){
_start:
{
lean_object* v_res_6965_; 
v_res_6965_ = l_Lean_Fmt_instInhabitedTrailingGroup___redArg();
return v_res_6965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup(lean_object* v_a_6966_){
_start:
{
lean_object* v___x_6967_; 
v___x_6967_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6967_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___boxed(lean_object* v_a_6968_){
_start:
{
lean_object* v_res_6969_; 
v_res_6969_ = l_Lean_Fmt_instInhabitedTrailingGroup(v_a_6968_);
lean_dec_ref(v_a_6968_);
return v_res_6969_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(lean_object* v_upperBound_6970_, lean_object* v_elemsAndSeps_6971_, lean_object* v_pendingGroup_6972_, lean_object* v___x_6973_, lean_object* v_a_6974_, lean_object* v_b_6975_, lean_object* v___y_6976_, lean_object* v___y_6977_){
_start:
{
lean_object* v_a_6979_; lean_object* v_a_6980_; uint8_t v___x_6984_; 
v___x_6984_ = lean_nat_dec_lt(v_a_6974_, v_upperBound_6970_);
if (v___x_6984_ == 0)
{
lean_object* v___x_6985_; 
lean_dec(v_a_6974_);
lean_dec_ref(v_pendingGroup_6972_);
v___x_6985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6985_, 0, v_b_6975_);
lean_ctor_set(v___x_6985_, 1, v___y_6977_);
return v___x_6985_;
}
else
{
lean_object* v___x_6986_; lean_object* v___x_6987_; 
v___x_6986_ = lean_array_fget_borrowed(v_elemsAndSeps_6971_, v_a_6974_);
lean_inc(v___x_6986_);
v___x_6987_ = l_Lean_Fmt_fmt(v___x_6986_, v___y_6976_, v___y_6977_);
if (lean_obj_tag(v___x_6987_) == 0)
{
lean_object* v_a_6988_; lean_object* v_a_6989_; lean_object* v_fst_6990_; lean_object* v_snd_6991_; lean_object* v___x_6993_; uint8_t v_isShared_6994_; uint8_t v_isSharedCheck_7038_; 
v_a_6988_ = lean_ctor_get(v___x_6987_, 0);
lean_inc(v_a_6988_);
v_a_6989_ = lean_ctor_get(v___x_6987_, 1);
lean_inc(v_a_6989_);
lean_dec_ref_known(v___x_6987_, 2);
v_fst_6990_ = lean_ctor_get(v_b_6975_, 0);
v_snd_6991_ = lean_ctor_get(v_b_6975_, 1);
v_isSharedCheck_7038_ = !lean_is_exclusive(v_b_6975_);
if (v_isSharedCheck_7038_ == 0)
{
v___x_6993_ = v_b_6975_;
v_isShared_6994_ = v_isSharedCheck_7038_;
goto v_resetjp_6992_;
}
else
{
lean_inc(v_snd_6991_);
lean_inc(v_fst_6990_);
lean_dec(v_b_6975_);
v___x_6993_ = lean_box(0);
v_isShared_6994_ = v_isSharedCheck_7038_;
goto v_resetjp_6992_;
}
v_resetjp_6992_:
{
lean_object* v___x_6995_; lean_object* v___x_6996_; lean_object* v___x_6997_; lean_object* v___y_6999_; uint8_t v___y_7027_; lean_object* v___x_7034_; lean_object* v___x_7035_; uint8_t v___x_7036_; 
v___x_6995_ = lean_unsigned_to_nat(0u);
v___x_6996_ = lean_box(0);
v___x_6997_ = lean_array_push(v_snd_6991_, v_a_6988_);
v___x_7034_ = lean_unsigned_to_nat(2u);
v___x_7035_ = lean_nat_mod(v_a_6974_, v___x_7034_);
v___x_7036_ = lean_nat_dec_eq(v___x_7035_, v___x_6995_);
lean_dec(v___x_7035_);
if (v___x_7036_ == 0)
{
v___y_7027_ = v___x_6984_;
goto v___jp_7026_;
}
else
{
uint8_t v___x_7037_; 
v___x_7037_ = 0;
v___y_7027_ = v___x_7037_;
goto v___jp_7026_;
}
v___jp_6998_:
{
uint8_t v___x_7000_; lean_object* v___x_7001_; 
v___x_7000_ = 0;
v___x_7001_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v___y_6999_, v___x_7000_, v___y_6976_, v_a_6989_);
if (lean_obj_tag(v___x_7001_) == 0)
{
lean_object* v_a_7002_; lean_object* v_a_7003_; uint8_t v___x_7004_; 
v_a_7002_ = lean_ctor_get(v___x_7001_, 0);
lean_inc(v_a_7002_);
v_a_7003_ = lean_ctor_get(v___x_7001_, 1);
lean_inc(v_a_7003_);
lean_dec_ref_known(v___x_7001_, 2);
v___x_7004_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_7002_);
if (v___x_7004_ == 0)
{
lean_object* v___x_7005_; lean_object* v___x_7006_; lean_object* v___x_7007_; lean_object* v___x_7008_; lean_object* v___x_7010_; 
v___x_7005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7005_, 0, v___x_6997_);
v___x_7006_ = lean_array_push(v_fst_6990_, v___x_7005_);
v___x_7007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7007_, 0, v_a_7002_);
v___x_7008_ = lean_array_push(v___x_7006_, v___x_7007_);
lean_inc_ref(v_pendingGroup_6972_);
if (v_isShared_6994_ == 0)
{
lean_ctor_set(v___x_6993_, 1, v_pendingGroup_6972_);
lean_ctor_set(v___x_6993_, 0, v___x_7008_);
v___x_7010_ = v___x_6993_;
goto v_reusejp_7009_;
}
else
{
lean_object* v_reuseFailAlloc_7011_; 
v_reuseFailAlloc_7011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7011_, 0, v___x_7008_);
lean_ctor_set(v_reuseFailAlloc_7011_, 1, v_pendingGroup_6972_);
v___x_7010_ = v_reuseFailAlloc_7011_;
goto v_reusejp_7009_;
}
v_reusejp_7009_:
{
v_a_6979_ = v___x_7010_;
v_a_6980_ = v_a_7003_;
goto v___jp_6978_;
}
}
else
{
lean_object* v___x_7013_; 
lean_dec(v_a_7002_);
if (v_isShared_6994_ == 0)
{
lean_ctor_set(v___x_6993_, 1, v___x_6997_);
v___x_7013_ = v___x_6993_;
goto v_reusejp_7012_;
}
else
{
lean_object* v_reuseFailAlloc_7014_; 
v_reuseFailAlloc_7014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7014_, 0, v_fst_6990_);
lean_ctor_set(v_reuseFailAlloc_7014_, 1, v___x_6997_);
v___x_7013_ = v_reuseFailAlloc_7014_;
goto v_reusejp_7012_;
}
v_reusejp_7012_:
{
v_a_6979_ = v___x_7013_;
v_a_6980_ = v_a_7003_;
goto v___jp_6978_;
}
}
}
else
{
lean_object* v_a_7015_; lean_object* v_a_7016_; lean_object* v___x_7018_; uint8_t v_isShared_7019_; uint8_t v_isSharedCheck_7023_; 
lean_dec_ref(v___x_6997_);
lean_del_object(v___x_6993_);
lean_dec(v_fst_6990_);
lean_dec(v_a_6974_);
lean_dec_ref(v_pendingGroup_6972_);
v_a_7015_ = lean_ctor_get(v___x_7001_, 0);
v_a_7016_ = lean_ctor_get(v___x_7001_, 1);
v_isSharedCheck_7023_ = !lean_is_exclusive(v___x_7001_);
if (v_isSharedCheck_7023_ == 0)
{
v___x_7018_ = v___x_7001_;
v_isShared_7019_ = v_isSharedCheck_7023_;
goto v_resetjp_7017_;
}
else
{
lean_inc(v_a_7016_);
lean_inc(v_a_7015_);
lean_dec(v___x_7001_);
v___x_7018_ = lean_box(0);
v_isShared_7019_ = v_isSharedCheck_7023_;
goto v_resetjp_7017_;
}
v_resetjp_7017_:
{
lean_object* v___x_7021_; 
if (v_isShared_7019_ == 0)
{
v___x_7021_ = v___x_7018_;
goto v_reusejp_7020_;
}
else
{
lean_object* v_reuseFailAlloc_7022_; 
v_reuseFailAlloc_7022_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7022_, 0, v_a_7015_);
lean_ctor_set(v_reuseFailAlloc_7022_, 1, v_a_7016_);
v___x_7021_ = v_reuseFailAlloc_7022_;
goto v_reusejp_7020_;
}
v_reusejp_7020_:
{
return v___x_7021_;
}
}
}
}
v___jp_7024_:
{
lean_object* v___x_7025_; 
v___x_7025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7025_, 0, v_fst_6990_);
lean_ctor_set(v___x_7025_, 1, v___x_6997_);
v_a_6979_ = v___x_7025_;
v_a_6980_ = v_a_6989_;
goto v___jp_6978_;
}
v___jp_7026_:
{
lean_object* v___x_7028_; lean_object* v___x_7029_; uint8_t v___x_7030_; 
v___x_7028_ = lean_unsigned_to_nat(1u);
v___x_7029_ = lean_nat_sub(v___x_6973_, v___x_7028_);
v___x_7030_ = lean_nat_dec_lt(v_a_6974_, v___x_7029_);
lean_dec(v___x_7029_);
if (v___x_7030_ == 0)
{
lean_del_object(v___x_6993_);
goto v___jp_7024_;
}
else
{
if (v___y_7027_ == 0)
{
lean_del_object(v___x_6993_);
goto v___jp_7024_;
}
else
{
uint8_t v___x_7031_; 
lean_inc(v___x_6986_);
v___x_7031_ = l_Lean_Syntax_matchesNull(v___x_6986_, v___x_6995_);
if (v___x_7031_ == 0)
{
lean_inc(v___x_6986_);
v___y_6999_ = v___x_6986_;
goto v___jp_6998_;
}
else
{
lean_object* v___x_7032_; lean_object* v___x_7033_; 
v___x_7032_ = lean_nat_sub(v_a_6974_, v___x_7028_);
v___x_7033_ = lean_array_get_borrowed(v___x_6996_, v_elemsAndSeps_6971_, v___x_7032_);
lean_dec(v___x_7032_);
lean_inc(v___x_7033_);
v___y_6999_ = v___x_7033_;
goto v___jp_6998_;
}
}
}
}
}
}
else
{
lean_object* v_a_7039_; lean_object* v_a_7040_; lean_object* v___x_7042_; uint8_t v_isShared_7043_; uint8_t v_isSharedCheck_7047_; 
lean_dec_ref(v_b_6975_);
lean_dec(v_a_6974_);
lean_dec_ref(v_pendingGroup_6972_);
v_a_7039_ = lean_ctor_get(v___x_6987_, 0);
v_a_7040_ = lean_ctor_get(v___x_6987_, 1);
v_isSharedCheck_7047_ = !lean_is_exclusive(v___x_6987_);
if (v_isSharedCheck_7047_ == 0)
{
v___x_7042_ = v___x_6987_;
v_isShared_7043_ = v_isSharedCheck_7047_;
goto v_resetjp_7041_;
}
else
{
lean_inc(v_a_7040_);
lean_inc(v_a_7039_);
lean_dec(v___x_6987_);
v___x_7042_ = lean_box(0);
v_isShared_7043_ = v_isSharedCheck_7047_;
goto v_resetjp_7041_;
}
v_resetjp_7041_:
{
lean_object* v___x_7045_; 
if (v_isShared_7043_ == 0)
{
v___x_7045_ = v___x_7042_;
goto v_reusejp_7044_;
}
else
{
lean_object* v_reuseFailAlloc_7046_; 
v_reuseFailAlloc_7046_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7046_, 0, v_a_7039_);
lean_ctor_set(v_reuseFailAlloc_7046_, 1, v_a_7040_);
v___x_7045_ = v_reuseFailAlloc_7046_;
goto v_reusejp_7044_;
}
v_reusejp_7044_:
{
return v___x_7045_;
}
}
}
}
v___jp_6978_:
{
lean_object* v___x_6981_; lean_object* v___x_6982_; 
v___x_6981_ = lean_unsigned_to_nat(1u);
v___x_6982_ = lean_nat_add(v_a_6974_, v___x_6981_);
lean_dec(v_a_6974_);
v_a_6974_ = v___x_6982_;
v_b_6975_ = v_a_6979_;
v___y_6977_ = v_a_6980_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg___boxed(lean_object* v_upperBound_7048_, lean_object* v_elemsAndSeps_7049_, lean_object* v_pendingGroup_7050_, lean_object* v___x_7051_, lean_object* v_a_7052_, lean_object* v_b_7053_, lean_object* v___y_7054_, lean_object* v___y_7055_){
_start:
{
lean_object* v_res_7056_; 
v_res_7056_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v_upperBound_7048_, v_elemsAndSeps_7049_, v_pendingGroup_7050_, v___x_7051_, v_a_7052_, v_b_7053_, v___y_7054_, v___y_7055_);
lean_dec_ref(v___y_7054_);
lean_dec(v___x_7051_);
lean_dec_ref(v_elemsAndSeps_7049_);
lean_dec(v_upperBound_7048_);
return v_res_7056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(lean_object* v_sep_7061_, lean_object* v_stxs_7062_, lean_object* v_a_7063_, lean_object* v_a_7064_){
_start:
{
lean_object* v___x_7065_; lean_object* v___x_7066_; lean_object* v_acc_7067_; lean_object* v___x_7068_; lean_object* v___x_7069_; 
v___x_7065_ = lean_unsigned_to_nat(0u);
v___x_7066_ = lean_array_get_size(v_stxs_7062_);
v_acc_7067_ = ((lean_object*)(l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__0));
v___x_7068_ = ((lean_object*)(l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__1));
v___x_7069_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v___x_7066_, v_stxs_7062_, v_acc_7067_, v___x_7066_, v___x_7065_, v___x_7068_, v_a_7063_, v_a_7064_);
if (lean_obj_tag(v___x_7069_) == 0)
{
lean_object* v_a_7070_; lean_object* v_a_7071_; lean_object* v___x_7073_; uint8_t v_isShared_7074_; uint8_t v_isSharedCheck_7087_; 
v_a_7070_ = lean_ctor_get(v___x_7069_, 0);
v_a_7071_ = lean_ctor_get(v___x_7069_, 1);
v_isSharedCheck_7087_ = !lean_is_exclusive(v___x_7069_);
if (v_isSharedCheck_7087_ == 0)
{
v___x_7073_ = v___x_7069_;
v_isShared_7074_ = v_isSharedCheck_7087_;
goto v_resetjp_7072_;
}
else
{
lean_inc(v_a_7071_);
lean_inc(v_a_7070_);
lean_dec(v___x_7069_);
v___x_7073_ = lean_box(0);
v_isShared_7074_ = v_isSharedCheck_7087_;
goto v_resetjp_7072_;
}
v_resetjp_7072_:
{
lean_object* v_fst_7075_; lean_object* v_snd_7076_; lean_object* v___x_7077_; uint8_t v___x_7078_; 
v_fst_7075_ = lean_ctor_get(v_a_7070_, 0);
lean_inc(v_fst_7075_);
v_snd_7076_ = lean_ctor_get(v_a_7070_, 1);
lean_inc(v_snd_7076_);
lean_dec(v_a_7070_);
v___x_7077_ = lean_array_get_size(v_snd_7076_);
v___x_7078_ = lean_nat_dec_eq(v___x_7077_, v___x_7065_);
if (v___x_7078_ == 0)
{
lean_object* v___x_7079_; lean_object* v___x_7080_; lean_object* v___x_7082_; 
v___x_7079_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7079_, 0, v_snd_7076_);
v___x_7080_ = lean_array_push(v_fst_7075_, v___x_7079_);
if (v_isShared_7074_ == 0)
{
lean_ctor_set(v___x_7073_, 0, v___x_7080_);
v___x_7082_ = v___x_7073_;
goto v_reusejp_7081_;
}
else
{
lean_object* v_reuseFailAlloc_7083_; 
v_reuseFailAlloc_7083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7083_, 0, v___x_7080_);
lean_ctor_set(v_reuseFailAlloc_7083_, 1, v_a_7071_);
v___x_7082_ = v_reuseFailAlloc_7083_;
goto v_reusejp_7081_;
}
v_reusejp_7081_:
{
return v___x_7082_;
}
}
else
{
lean_object* v___x_7085_; 
lean_dec(v_snd_7076_);
if (v_isShared_7074_ == 0)
{
lean_ctor_set(v___x_7073_, 0, v_fst_7075_);
v___x_7085_ = v___x_7073_;
goto v_reusejp_7084_;
}
else
{
lean_object* v_reuseFailAlloc_7086_; 
v_reuseFailAlloc_7086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7086_, 0, v_fst_7075_);
lean_ctor_set(v_reuseFailAlloc_7086_, 1, v_a_7071_);
v___x_7085_ = v_reuseFailAlloc_7086_;
goto v_reusejp_7084_;
}
v_reusejp_7084_:
{
return v___x_7085_;
}
}
}
}
else
{
lean_object* v_a_7088_; lean_object* v_a_7089_; lean_object* v___x_7091_; uint8_t v_isShared_7092_; uint8_t v_isSharedCheck_7096_; 
v_a_7088_ = lean_ctor_get(v___x_7069_, 0);
v_a_7089_ = lean_ctor_get(v___x_7069_, 1);
v_isSharedCheck_7096_ = !lean_is_exclusive(v___x_7069_);
if (v_isSharedCheck_7096_ == 0)
{
v___x_7091_ = v___x_7069_;
v_isShared_7092_ = v_isSharedCheck_7096_;
goto v_resetjp_7090_;
}
else
{
lean_inc(v_a_7089_);
lean_inc(v_a_7088_);
lean_dec(v___x_7069_);
v___x_7091_ = lean_box(0);
v_isShared_7092_ = v_isSharedCheck_7096_;
goto v_resetjp_7090_;
}
v_resetjp_7090_:
{
lean_object* v___x_7094_; 
if (v_isShared_7092_ == 0)
{
v___x_7094_ = v___x_7091_;
goto v_reusejp_7093_;
}
else
{
lean_object* v_reuseFailAlloc_7095_; 
v_reuseFailAlloc_7095_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7095_, 0, v_a_7088_);
lean_ctor_set(v_reuseFailAlloc_7095_, 1, v_a_7089_);
v___x_7094_ = v_reuseFailAlloc_7095_;
goto v_reusejp_7093_;
}
v_reusejp_7093_:
{
return v___x_7094_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___boxed(lean_object* v_sep_7097_, lean_object* v_stxs_7098_, lean_object* v_a_7099_, lean_object* v_a_7100_){
_start:
{
lean_object* v_res_7101_; 
v_res_7101_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7097_, v_stxs_7098_, v_a_7099_, v_a_7100_);
lean_dec_ref(v_a_7099_);
lean_dec_ref(v_stxs_7098_);
lean_dec_ref(v_sep_7097_);
return v_res_7101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups(lean_object* v_ks_7102_, lean_object* v_sep_7103_, lean_object* v_stxs_7104_, lean_object* v_a_7105_, lean_object* v_a_7106_){
_start:
{
lean_object* v___x_7107_; 
v___x_7107_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7103_, v_stxs_7104_, v_a_7105_, v_a_7106_);
return v___x_7107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___boxed(lean_object* v_ks_7108_, lean_object* v_sep_7109_, lean_object* v_stxs_7110_, lean_object* v_a_7111_, lean_object* v_a_7112_){
_start:
{
lean_object* v_res_7113_; 
v_res_7113_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups(v_ks_7108_, v_sep_7109_, v_stxs_7110_, v_a_7111_, v_a_7112_);
lean_dec_ref(v_a_7111_);
lean_dec_ref(v_stxs_7110_);
lean_dec_ref(v_sep_7109_);
lean_dec(v_ks_7108_);
return v_res_7113_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0(lean_object* v_upperBound_7114_, lean_object* v_elemsAndSeps_7115_, lean_object* v_sep_7116_, lean_object* v_pendingGroup_7117_, lean_object* v___x_7118_, lean_object* v_inst_7119_, lean_object* v_R_7120_, lean_object* v_a_7121_, lean_object* v_b_7122_, lean_object* v_c_7123_, lean_object* v___y_7124_, lean_object* v___y_7125_){
_start:
{
lean_object* v___x_7126_; 
v___x_7126_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v_upperBound_7114_, v_elemsAndSeps_7115_, v_pendingGroup_7117_, v___x_7118_, v_a_7121_, v_b_7122_, v___y_7124_, v___y_7125_);
return v___x_7126_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___boxed(lean_object* v_upperBound_7127_, lean_object* v_elemsAndSeps_7128_, lean_object* v_sep_7129_, lean_object* v_pendingGroup_7130_, lean_object* v___x_7131_, lean_object* v_inst_7132_, lean_object* v_R_7133_, lean_object* v_a_7134_, lean_object* v_b_7135_, lean_object* v_c_7136_, lean_object* v___y_7137_, lean_object* v___y_7138_){
_start:
{
lean_object* v_res_7139_; 
v_res_7139_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0(v_upperBound_7127_, v_elemsAndSeps_7128_, v_sep_7129_, v_pendingGroup_7130_, v___x_7131_, v_inst_7132_, v_R_7133_, v_a_7134_, v_b_7135_, v_c_7136_, v___y_7137_, v___y_7138_);
lean_dec_ref(v___y_7137_);
lean_dec(v___x_7131_);
lean_dec_ref(v_sep_7129_);
lean_dec_ref(v_elemsAndSeps_7128_);
lean_dec(v_upperBound_7127_);
return v_res_7139_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(lean_object* v_sep_7143_, size_t v_sz_7144_, size_t v_i_7145_, lean_object* v_bs_7146_){
_start:
{
uint8_t v___x_7147_; 
v___x_7147_ = lean_usize_dec_lt(v_i_7145_, v_sz_7144_);
if (v___x_7147_ == 0)
{
lean_dec_ref(v_sep_7143_);
return v_bs_7146_;
}
else
{
lean_object* v_v_7148_; lean_object* v___x_7149_; lean_object* v_bs_x27_7150_; lean_object* v___y_7152_; 
v_v_7148_ = lean_array_uget(v_bs_7146_, v_i_7145_);
v___x_7149_ = lean_unsigned_to_nat(0u);
v_bs_x27_7150_ = lean_array_uset(v_bs_7146_, v_i_7145_, v___x_7149_);
if (lean_obj_tag(v_v_7148_) == 0)
{
lean_object* v_g_7157_; lean_object* v___x_7158_; lean_object* v___x_7159_; 
v_g_7157_ = lean_ctor_get(v_v_7148_, 0);
lean_inc_ref(v_g_7157_);
lean_dec_ref_known(v_v_7148_, 1);
v___x_7158_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___closed__0));
lean_inc_ref(v_sep_7143_);
v___x_7159_ = l_Lean_Fmt_Layouts_sepArray(v_sep_7143_, v_g_7157_, v___x_7158_);
lean_dec_ref(v_g_7157_);
v___y_7152_ = v___x_7159_;
goto v___jp_7151_;
}
else
{
lean_object* v_t_7160_; 
v_t_7160_ = lean_ctor_get(v_v_7148_, 0);
lean_inc_ref(v_t_7160_);
lean_dec_ref_known(v_v_7148_, 1);
v___y_7152_ = v_t_7160_;
goto v___jp_7151_;
}
v___jp_7151_:
{
size_t v___x_7153_; size_t v___x_7154_; lean_object* v___x_7155_; 
v___x_7153_ = ((size_t)1ULL);
v___x_7154_ = lean_usize_add(v_i_7145_, v___x_7153_);
v___x_7155_ = lean_array_uset(v_bs_x27_7150_, v_i_7145_, v___y_7152_);
v_i_7145_ = v___x_7154_;
v_bs_7146_ = v___x_7155_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___boxed(lean_object* v_sep_7161_, lean_object* v_sz_7162_, lean_object* v_i_7163_, lean_object* v_bs_7164_){
_start:
{
size_t v_sz_boxed_7165_; size_t v_i_boxed_7166_; lean_object* v_res_7167_; 
v_sz_boxed_7165_ = lean_unbox_usize(v_sz_7162_);
lean_dec(v_sz_7162_);
v_i_boxed_7166_ = lean_unbox_usize(v_i_7163_);
lean_dec(v_i_7163_);
v_res_7167_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(v_sep_7161_, v_sz_boxed_7165_, v_i_boxed_7166_, v_bs_7164_);
return v_res_7167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(lean_object* v_sep_7168_, lean_object* v_stxs_7169_, lean_object* v_a_7170_, lean_object* v_a_7171_){
_start:
{
lean_object* v___x_7172_; 
v___x_7172_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7168_, v_stxs_7169_, v_a_7170_, v_a_7171_);
if (lean_obj_tag(v___x_7172_) == 0)
{
lean_object* v_a_7173_; lean_object* v_a_7174_; lean_object* v___x_7176_; uint8_t v_isShared_7177_; uint8_t v_isSharedCheck_7185_; 
v_a_7173_ = lean_ctor_get(v___x_7172_, 0);
v_a_7174_ = lean_ctor_get(v___x_7172_, 1);
v_isSharedCheck_7185_ = !lean_is_exclusive(v___x_7172_);
if (v_isSharedCheck_7185_ == 0)
{
v___x_7176_ = v___x_7172_;
v_isShared_7177_ = v_isSharedCheck_7185_;
goto v_resetjp_7175_;
}
else
{
lean_inc(v_a_7174_);
lean_inc(v_a_7173_);
lean_dec(v___x_7172_);
v___x_7176_ = lean_box(0);
v_isShared_7177_ = v_isSharedCheck_7185_;
goto v_resetjp_7175_;
}
v_resetjp_7175_:
{
size_t v_sz_7178_; size_t v___x_7179_; lean_object* v___x_7180_; lean_object* v___x_7181_; lean_object* v___x_7183_; 
v_sz_7178_ = lean_array_size(v_a_7173_);
v___x_7179_ = ((size_t)0ULL);
v___x_7180_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(v_sep_7168_, v_sz_7178_, v___x_7179_, v_a_7173_);
v___x_7181_ = l_Lean_Fmt_TaggedDoc_join(v___x_7180_);
if (v_isShared_7177_ == 0)
{
lean_ctor_set(v___x_7176_, 0, v___x_7181_);
v___x_7183_ = v___x_7176_;
goto v_reusejp_7182_;
}
else
{
lean_object* v_reuseFailAlloc_7184_; 
v_reuseFailAlloc_7184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7184_, 0, v___x_7181_);
lean_ctor_set(v_reuseFailAlloc_7184_, 1, v_a_7174_);
v___x_7183_ = v_reuseFailAlloc_7184_;
goto v_reusejp_7182_;
}
v_reusejp_7182_:
{
return v___x_7183_;
}
}
}
else
{
lean_object* v_a_7186_; lean_object* v_a_7187_; lean_object* v___x_7189_; uint8_t v_isShared_7190_; uint8_t v_isSharedCheck_7194_; 
lean_dec_ref(v_sep_7168_);
v_a_7186_ = lean_ctor_get(v___x_7172_, 0);
v_a_7187_ = lean_ctor_get(v___x_7172_, 1);
v_isSharedCheck_7194_ = !lean_is_exclusive(v___x_7172_);
if (v_isSharedCheck_7194_ == 0)
{
v___x_7189_ = v___x_7172_;
v_isShared_7190_ = v_isSharedCheck_7194_;
goto v_resetjp_7188_;
}
else
{
lean_inc(v_a_7187_);
lean_inc(v_a_7186_);
lean_dec(v___x_7172_);
v___x_7189_ = lean_box(0);
v_isShared_7190_ = v_isSharedCheck_7194_;
goto v_resetjp_7188_;
}
v_resetjp_7188_:
{
lean_object* v___x_7192_; 
if (v_isShared_7190_ == 0)
{
v___x_7192_ = v___x_7189_;
goto v_reusejp_7191_;
}
else
{
lean_object* v_reuseFailAlloc_7193_; 
v_reuseFailAlloc_7193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7193_, 0, v_a_7186_);
lean_ctor_set(v_reuseFailAlloc_7193_, 1, v_a_7187_);
v___x_7192_ = v_reuseFailAlloc_7193_;
goto v_reusejp_7191_;
}
v_reusejp_7191_:
{
return v___x_7192_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg___boxed(lean_object* v_sep_7195_, lean_object* v_stxs_7196_, lean_object* v_a_7197_, lean_object* v_a_7198_){
_start:
{
lean_object* v_res_7199_; 
v_res_7199_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(v_sep_7195_, v_stxs_7196_, v_a_7197_, v_a_7198_);
lean_dec_ref(v_a_7197_);
lean_dec_ref(v_stxs_7196_);
return v_res_7199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments(lean_object* v_ks_7200_, lean_object* v_sep_7201_, lean_object* v_stxs_7202_, lean_object* v_a_7203_, lean_object* v_a_7204_){
_start:
{
lean_object* v___x_7205_; 
v___x_7205_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(v_sep_7201_, v_stxs_7202_, v_a_7203_, v_a_7204_);
return v___x_7205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___boxed(lean_object* v_ks_7206_, lean_object* v_sep_7207_, lean_object* v_stxs_7208_, lean_object* v_a_7209_, lean_object* v_a_7210_){
_start:
{
lean_object* v_res_7211_; 
v_res_7211_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments(v_ks_7206_, v_sep_7207_, v_stxs_7208_, v_a_7209_, v_a_7210_);
lean_dec_ref(v_a_7209_);
lean_dec_ref(v_stxs_7208_);
lean_dec(v_ks_7206_);
return v_res_7211_;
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
res = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_();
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
