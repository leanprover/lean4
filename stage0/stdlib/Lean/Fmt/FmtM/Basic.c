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
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_55_) == 0)
{
lean_object* v___x_56_; size_t v___x_57_; size_t v___x_58_; 
v___x_56_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f_spec__0___closed__0));
v___x_57_ = ((size_t)1ULL);
v___x_58_ = lean_usize_add(v_i_50_, v___x_57_);
v_i_50_ = v___x_58_;
v_b_51_ = v___x_56_;
goto _start;
}
else
{
lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_60_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_60_, 0, v___x_55_);
v___x_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_60_);
lean_ctor_set(v___x_61_, 1, v___x_53_);
return v___x_61_;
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
if (lean_obj_tag(v_a_148_) == 0)
{
lean_object* v_currPos_159_; lean_object* v_searcher_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_266_; 
v_currPos_159_ = lean_ctor_get(v_a_148_, 0);
v_searcher_160_ = lean_ctor_get(v_a_148_, 1);
v_isSharedCheck_266_ = !lean_is_exclusive(v_a_148_);
if (v_isSharedCheck_266_ == 0)
{
v___x_162_ = v_a_148_;
v_isShared_163_ = v_isSharedCheck_266_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_searcher_160_);
lean_inc(v_currPos_159_);
lean_dec(v_a_148_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_266_;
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
lean_object* v_needle_208_; lean_object* v_table_209_; lean_object* v_stackPos_210_; lean_object* v_needlePos_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_265_; 
v_needle_208_ = lean_ctor_get(v_searcher_160_, 0);
v_table_209_ = lean_ctor_get(v_searcher_160_, 1);
v_stackPos_210_ = lean_ctor_get(v_searcher_160_, 2);
v_needlePos_211_ = lean_ctor_get(v_searcher_160_, 3);
v_isSharedCheck_265_ = !lean_is_exclusive(v_searcher_160_);
if (v_isSharedCheck_265_ == 0)
{
v___x_213_ = v_searcher_160_;
v_isShared_214_ = v_isSharedCheck_265_;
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
v_isShared_214_ = v_isSharedCheck_265_;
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
lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; 
lean_dec(v___x_219_);
lean_del_object(v___x_213_);
lean_dec(v_needlePos_211_);
lean_dec(v_stackPos_210_);
lean_dec_ref(v_table_209_);
lean_dec_ref(v_needle_208_);
v___x_222_ = lean_unsigned_to_nat(1u);
v___x_223_ = lean_nat_add(v_basePos_218_, v___x_222_);
lean_dec(v_basePos_218_);
v___x_224_ = lean_nat_dec_le(v___x_223_, v___x_147_);
lean_dec(v___x_223_);
if (v___x_224_ == 0)
{
lean_del_object(v___x_162_);
goto v___jp_184_;
}
else
{
lean_object* v___x_225_; 
v___x_225_ = lean_box(3);
v_it_165_ = v___x_225_;
goto v___jp_164_;
}
}
else
{
uint8_t v_stackByte_226_; lean_object* v___x_227_; uint8_t v_patByte_228_; uint8_t v___x_229_; 
lean_dec(v_basePos_218_);
lean_inc(v_stackPos_210_);
v_stackByte_226_ = lean_string_get_byte_fast(v_s_145_, v_stackPos_210_);
v___x_227_ = lean_nat_add(v_startInclusive_216_, v_needlePos_211_);
v_patByte_228_ = lean_string_get_byte_fast(v_str_215_, v___x_227_);
v___x_229_ = lean_uint8_dec_eq(v_stackByte_226_, v_patByte_228_);
if (v___x_229_ == 0)
{
lean_object* v___x_230_; uint8_t v_decide_231_; 
lean_dec(v___x_219_);
v___x_230_ = lean_unsigned_to_nat(0u);
v_decide_231_ = lean_nat_dec_eq(v_needlePos_211_, v___x_230_);
if (v_decide_231_ == 0)
{
lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v_newNeedlePos_234_; uint8_t v___x_235_; 
v___x_232_ = lean_unsigned_to_nat(1u);
v___x_233_ = lean_nat_sub(v_needlePos_211_, v___x_232_);
lean_dec(v_needlePos_211_);
v_newNeedlePos_234_ = lean_array_fget_borrowed(v_table_209_, v___x_233_);
lean_dec(v___x_233_);
v___x_235_ = lean_nat_dec_eq(v_newNeedlePos_234_, v___x_230_);
if (v___x_235_ == 0)
{
lean_object* v___x_237_; 
lean_inc(v_newNeedlePos_234_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 3, v_newNeedlePos_234_);
v___x_237_ = v___x_213_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v_needle_208_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v_table_209_);
lean_ctor_set(v_reuseFailAlloc_238_, 2, v_stackPos_210_);
lean_ctor_set(v_reuseFailAlloc_238_, 3, v_newNeedlePos_234_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
v_it_165_ = v___x_237_;
goto v___jp_164_;
}
}
else
{
lean_object* v_nextStackPos_239_; lean_object* v___x_241_; 
v_nextStackPos_239_ = l_String_Slice_posGE___redArg(v___x_146_, v_stackPos_210_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 3, v___x_230_);
lean_ctor_set(v___x_213_, 2, v_nextStackPos_239_);
v___x_241_ = v___x_213_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v_needle_208_);
lean_ctor_set(v_reuseFailAlloc_242_, 1, v_table_209_);
lean_ctor_set(v_reuseFailAlloc_242_, 2, v_nextStackPos_239_);
lean_ctor_set(v_reuseFailAlloc_242_, 3, v___x_230_);
v___x_241_ = v_reuseFailAlloc_242_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
v_it_165_ = v___x_241_;
goto v___jp_164_;
}
}
}
else
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v_nextStackPos_245_; lean_object* v___x_247_; 
lean_dec(v_needlePos_211_);
v___x_243_ = lean_unsigned_to_nat(1u);
v___x_244_ = lean_nat_add(v_stackPos_210_, v___x_243_);
lean_dec(v_stackPos_210_);
v_nextStackPos_245_ = l_String_Slice_posGE___redArg(v___x_146_, v___x_244_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 3, v___x_230_);
lean_ctor_set(v___x_213_, 2, v_nextStackPos_245_);
v___x_247_ = v___x_213_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v_needle_208_);
lean_ctor_set(v_reuseFailAlloc_248_, 1, v_table_209_);
lean_ctor_set(v_reuseFailAlloc_248_, 2, v_nextStackPos_245_);
lean_ctor_set(v_reuseFailAlloc_248_, 3, v___x_230_);
v___x_247_ = v_reuseFailAlloc_248_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
v_it_165_ = v___x_247_;
goto v___jp_164_;
}
}
}
else
{
lean_object* v___x_249_; lean_object* v_nextStackPos_250_; lean_object* v_nextNeedlePos_251_; uint8_t v_decide_252_; 
lean_del_object(v___x_162_);
v___x_249_ = lean_unsigned_to_nat(1u);
v_nextStackPos_250_ = lean_nat_add(v_stackPos_210_, v___x_249_);
lean_dec(v_stackPos_210_);
v_nextNeedlePos_251_ = lean_nat_add(v_needlePos_211_, v___x_249_);
lean_dec(v_needlePos_211_);
v_decide_252_ = lean_nat_dec_eq(v_nextNeedlePos_251_, v___x_219_);
lean_dec(v___x_219_);
if (v_decide_252_ == 0)
{
lean_object* v___x_254_; 
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 3, v_nextNeedlePos_251_);
lean_ctor_set(v___x_213_, 2, v_nextStackPos_250_);
v___x_254_ = v___x_213_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_needle_208_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v_table_209_);
lean_ctor_set(v_reuseFailAlloc_257_, 2, v_nextStackPos_250_);
lean_ctor_set(v_reuseFailAlloc_257_, 3, v_nextNeedlePos_251_);
v___x_254_ = v_reuseFailAlloc_257_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
lean_object* v___x_255_; 
v___x_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_255_, 0, v_currPos_159_);
lean_ctor_set(v___x_255_, 1, v___x_254_);
v_a_148_ = v___x_255_;
goto _start;
}
}
else
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_258_ = lean_nat_sub(v_nextStackPos_250_, v_nextNeedlePos_251_);
lean_dec(v_nextNeedlePos_251_);
v___x_259_ = l_String_Slice_pos_x21(v___x_146_, v___x_258_);
lean_dec(v___x_258_);
v___x_260_ = l_String_Slice_pos_x21(v___x_146_, v_nextStackPos_250_);
v___x_261_ = lean_unsigned_to_nat(0u);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 3, v___x_261_);
lean_ctor_set(v___x_213_, 2, v_nextStackPos_250_);
v___x_263_ = v___x_213_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_needle_208_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v_table_209_);
lean_ctor_set(v_reuseFailAlloc_264_, 2, v_nextStackPos_250_);
lean_ctor_set(v_reuseFailAlloc_264_, 3, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
v_it_171_ = v___x_263_;
v_startPos_172_ = v___x_259_;
v_endPos_173_ = v___x_260_;
goto v___jp_170_;
}
}
}
}
}
}
default: 
{
lean_del_object(v___x_162_);
goto v___jp_184_;
}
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
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg___boxed(lean_object* v_numSpaces_267_, lean_object* v_s_268_, lean_object* v___x_269_, lean_object* v___x_270_, lean_object* v_a_271_, lean_object* v_b_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(v_numSpaces_267_, v_s_268_, v___x_269_, v___x_270_, v_a_271_, v_b_272_);
lean_dec_ref(v___x_269_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__String_deindent(lean_object* v_s_276_, lean_object* v_numSpaces_277_){
_start:
{
lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_278_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
v___x_279_ = lean_unsigned_to_nat(0u);
v___x_280_ = lean_string_utf8_byte_size(v_s_276_);
lean_inc_ref(v_s_276_);
v___x_281_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_281_, 0, v_s_276_);
lean_ctor_set(v___x_281_, 1, v___x_279_);
lean_ctor_set(v___x_281_, 2, v___x_280_);
v___x_282_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_283_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__String_deindent___closed__0));
v___x_284_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(v_numSpaces_277_, v_s_276_, v___x_281_, v___x_280_, v___x_282_, v___x_283_);
lean_dec_ref_known(v___x_281_, 3);
v___x_285_ = lean_array_to_list(v___x_284_);
v___x_286_ = l_String_intercalate(v___x_278_, v___x_285_);
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1(lean_object* v_numSpaces_287_, lean_object* v_s_288_, lean_object* v___x_289_, lean_object* v___x_290_, lean_object* v_inst_291_, lean_object* v_R_292_, lean_object* v_a_293_, lean_object* v_b_294_){
_start:
{
lean_object* v___x_295_; 
v___x_295_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___redArg(v_numSpaces_287_, v_s_288_, v___x_289_, v___x_290_, v_a_293_, v_b_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1___boxed(lean_object* v_numSpaces_296_, lean_object* v_s_297_, lean_object* v___x_298_, lean_object* v___x_299_, lean_object* v_inst_300_, lean_object* v_R_301_, lean_object* v_a_302_, lean_object* v_b_303_){
_start:
{
lean_object* v_res_304_; 
v_res_304_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__1(v_numSpaces_296_, v_s_297_, v___x_298_, v___x_299_, v_inst_300_, v_R_301_, v_a_302_, v_b_303_);
lean_dec_ref(v___x_298_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_Result_ofFinalState___redArg(lean_object* v_value_305_, lean_object* v_s_306_){
_start:
{
lean_object* v___x_307_; 
v___x_307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_307_, 0, v_s_306_);
lean_ctor_set(v___x_307_, 1, v_value_305_);
return v___x_307_;
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_Result_ofFinalState(lean_object* v_00_u03b1_308_, lean_object* v_value_309_, lean_object* v_s_310_){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_311_, 0, v_s_310_);
lean_ctor_set(v___x_311_, 1, v_value_309_);
return v___x_311_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_312_ = lean_box(0);
v___x_313_ = lean_unsigned_to_nat(16u);
v___x_314_ = lean_mk_array(v___x_313_, v___x_312_);
return v___x_314_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_315_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__0, &l_Lean_FmtM_run___redArg___closed__0_once, _init_l_Lean_FmtM_run___redArg___closed__0);
v___x_316_ = lean_unsigned_to_nat(0u);
v___x_317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_317_, 0, v___x_316_);
lean_ctor_set(v___x_317_, 1, v___x_315_);
return v___x_317_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_318_ = l_Lean_ShareCommon_objectFactory;
v___x_319_ = l___private_Init_ShareCommon_0__ShareCommon_Internal_mkStateImpl(v___x_318_);
return v___x_319_;
}
}
static lean_object* _init_l_Lean_FmtM_run___redArg___closed__3(void){
_start:
{
lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_320_ = l_Lean_Fmt_firstSyntaxTagId;
v___x_321_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__2, &l_Lean_FmtM_run___redArg___closed__2_once, _init_l_Lean_FmtM_run___redArg___closed__2);
v___x_322_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__1, &l_Lean_FmtM_run___redArg___closed__1_once, _init_l_Lean_FmtM_run___redArg___closed__1);
v___x_323_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
lean_ctor_set(v___x_323_, 1, v___x_321_);
lean_ctor_set(v___x_323_, 2, v___x_320_);
lean_ctor_set(v___x_323_, 3, v___x_322_);
lean_ctor_set(v___x_323_, 4, v___x_322_);
lean_ctor_set(v___x_323_, 5, v___x_322_);
return v___x_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_run___redArg(lean_object* v_ctx_324_, lean_object* v_act_325_){
_start:
{
lean_object* v___x_326_; lean_object* v_r_327_; 
v___x_326_ = lean_obj_once(&l_Lean_FmtM_run___redArg___closed__3, &l_Lean_FmtM_run___redArg___closed__3_once, _init_l_Lean_FmtM_run___redArg___closed__3);
v_r_327_ = lean_apply_2(v_act_325_, v_ctx_324_, v___x_326_);
if (lean_obj_tag(v_r_327_) == 0)
{
lean_object* v_a_328_; lean_object* v_a_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_337_; 
v_a_328_ = lean_ctor_get(v_r_327_, 0);
v_a_329_ = lean_ctor_get(v_r_327_, 1);
v_isSharedCheck_337_ = !lean_is_exclusive(v_r_327_);
if (v_isSharedCheck_337_ == 0)
{
v___x_331_ = v_r_327_;
v_isShared_332_ = v_isSharedCheck_337_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_a_329_);
lean_inc(v_a_328_);
lean_dec(v_r_327_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_337_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_334_; 
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 1, v_a_328_);
lean_ctor_set(v___x_331_, 0, v_a_329_);
v___x_334_ = v___x_331_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v_a_329_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v_a_328_);
v___x_334_ = v_reuseFailAlloc_336_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
lean_object* v___x_335_; 
v___x_335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_335_, 0, v___x_334_);
return v___x_335_;
}
}
}
else
{
lean_object* v_a_338_; lean_object* v___x_339_; 
v_a_338_ = lean_ctor_get(v_r_327_, 0);
lean_inc(v_a_338_);
lean_dec_ref_known(v_r_327_, 2);
v___x_339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_339_, 0, v_a_338_);
return v___x_339_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_run(lean_object* v_00_u03b1_340_, lean_object* v_ctx_341_, lean_object* v_act_342_){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = l_Lean_FmtM_run___redArg(v_ctx_341_, v_act_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0(lean_object* v_00_u03b1_344_, lean_object* v_v_345_, lean_object* v_x_346_, lean_object* v___y_347_){
_start:
{
lean_object* v_toBacktrackableState_348_; lean_object* v_shareCommonState_349_; lean_object* v_freshTagId_350_; lean_object* v_missingFormatters_351_; lean_object* v_partialFormatters_352_; lean_object* v_missingChoiceResolutions_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_371_; 
v_toBacktrackableState_348_ = lean_ctor_get(v___y_347_, 0);
v_shareCommonState_349_ = lean_ctor_get(v___y_347_, 1);
v_freshTagId_350_ = lean_ctor_get(v___y_347_, 2);
v_missingFormatters_351_ = lean_ctor_get(v___y_347_, 3);
v_partialFormatters_352_ = lean_ctor_get(v___y_347_, 4);
v_missingChoiceResolutions_353_ = lean_ctor_get(v___y_347_, 5);
v_isSharedCheck_371_ = !lean_is_exclusive(v___y_347_);
if (v_isSharedCheck_371_ == 0)
{
v___x_355_ = v___y_347_;
v_isShared_356_ = v_isSharedCheck_371_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_missingChoiceResolutions_353_);
lean_inc(v_partialFormatters_352_);
lean_inc(v_missingFormatters_351_);
lean_inc(v_freshTagId_350_);
lean_inc(v_shareCommonState_349_);
lean_inc(v_toBacktrackableState_348_);
lean_dec(v___y_347_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_371_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v_fst_359_; lean_object* v_snd_360_; lean_object* v___x_362_; uint8_t v_isShared_363_; uint8_t v_isSharedCheck_370_; 
v___x_357_ = l_Lean_ShareCommon_objectFactory;
v___x_358_ = lean_state_sharecommon(v___x_357_, v_shareCommonState_349_, v_v_345_);
v_fst_359_ = lean_ctor_get(v___x_358_, 0);
v_snd_360_ = lean_ctor_get(v___x_358_, 1);
v_isSharedCheck_370_ = !lean_is_exclusive(v___x_358_);
if (v_isSharedCheck_370_ == 0)
{
v___x_362_ = v___x_358_;
v_isShared_363_ = v_isSharedCheck_370_;
goto v_resetjp_361_;
}
else
{
lean_inc(v_snd_360_);
lean_inc(v_fst_359_);
lean_dec(v___x_358_);
v___x_362_ = lean_box(0);
v_isShared_363_ = v_isSharedCheck_370_;
goto v_resetjp_361_;
}
v_resetjp_361_:
{
lean_object* v___x_365_; 
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 1, v_snd_360_);
v___x_365_ = v___x_355_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v_toBacktrackableState_348_);
lean_ctor_set(v_reuseFailAlloc_369_, 1, v_snd_360_);
lean_ctor_set(v_reuseFailAlloc_369_, 2, v_freshTagId_350_);
lean_ctor_set(v_reuseFailAlloc_369_, 3, v_missingFormatters_351_);
lean_ctor_set(v_reuseFailAlloc_369_, 4, v_partialFormatters_352_);
lean_ctor_set(v_reuseFailAlloc_369_, 5, v_missingChoiceResolutions_353_);
v___x_365_ = v_reuseFailAlloc_369_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
lean_object* v___x_367_; 
if (v_isShared_363_ == 0)
{
lean_ctor_set(v___x_362_, 1, v___x_365_);
v___x_367_ = v___x_362_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v_fst_359_);
lean_ctor_set(v_reuseFailAlloc_368_, 1, v___x_365_);
v___x_367_ = v_reuseFailAlloc_368_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
return v___x_367_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0___boxed(lean_object* v_00_u03b1_372_, lean_object* v_v_373_, lean_object* v_x_374_, lean_object* v___y_375_){
_start:
{
lean_object* v_res_376_; 
v_res_376_ = l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0(v_00_u03b1_372_, v_v_373_, v_x_374_, v___y_375_);
lean_dec_ref(v_x_374_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_FormattedWhitespace_merge(lean_object* v_t1_379_, lean_object* v_t2_380_){
_start:
{
lean_object* v_formattedLeadingRanges_381_; lean_object* v_formattedTrailingRanges_382_; lean_object* v_formattedLeadingRanges_383_; lean_object* v_formattedTrailingRanges_384_; lean_object* v___x_386_; uint8_t v_isShared_387_; uint8_t v_isSharedCheck_393_; 
v_formattedLeadingRanges_381_ = lean_ctor_get(v_t1_379_, 0);
lean_inc_ref(v_formattedLeadingRanges_381_);
v_formattedTrailingRanges_382_ = lean_ctor_get(v_t1_379_, 1);
lean_inc_ref(v_formattedTrailingRanges_382_);
lean_dec_ref(v_t1_379_);
v_formattedLeadingRanges_383_ = lean_ctor_get(v_t2_380_, 0);
v_formattedTrailingRanges_384_ = lean_ctor_get(v_t2_380_, 1);
v_isSharedCheck_393_ = !lean_is_exclusive(v_t2_380_);
if (v_isSharedCheck_393_ == 0)
{
v___x_386_ = v_t2_380_;
v_isShared_387_ = v_isSharedCheck_393_;
goto v_resetjp_385_;
}
else
{
lean_inc(v_formattedTrailingRanges_384_);
lean_inc(v_formattedLeadingRanges_383_);
lean_dec(v_t2_380_);
v___x_386_ = lean_box(0);
v_isShared_387_ = v_isSharedCheck_393_;
goto v_resetjp_385_;
}
v_resetjp_385_:
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_391_; 
v___x_388_ = l_Array_append___redArg(v_formattedLeadingRanges_381_, v_formattedLeadingRanges_383_);
lean_dec_ref(v_formattedLeadingRanges_383_);
v___x_389_ = l_Array_append___redArg(v_formattedTrailingRanges_382_, v_formattedTrailingRanges_384_);
lean_dec_ref(v_formattedTrailingRanges_384_);
if (v_isShared_387_ == 0)
{
lean_ctor_set(v___x_386_, 1, v___x_389_);
lean_ctor_set(v___x_386_, 0, v___x_388_);
v___x_391_ = v___x_386_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v___x_388_);
lean_ctor_set(v_reuseFailAlloc_392_, 1, v___x_389_);
v___x_391_ = v_reuseFailAlloc_392_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
return v___x_391_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object* v_stx_394_, lean_object* v_i_395_, lean_object* v_a_396_){
_start:
{
lean_object* v_arg_397_; uint8_t v___x_398_; 
v_arg_397_ = l_Lean_Syntax_getArg(v_stx_394_, v_i_395_);
v___x_398_ = l_Lean_Syntax_isMissing(v_arg_397_);
if (v___x_398_ == 0)
{
lean_object* v___x_399_; 
v___x_399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_399_, 0, v_arg_397_);
lean_ctor_set(v___x_399_, 1, v_a_396_);
return v___x_399_;
}
else
{
lean_object* v___x_400_; lean_object* v___x_401_; 
lean_dec(v_arg_397_);
v___x_400_ = l_Lean_Fmt_Error_partialFormatter;
v___x_401_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_401_, 0, v___x_400_);
lean_ctor_set(v___x_401_, 1, v_a_396_);
return v___x_401_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___redArg___boxed(lean_object* v_stx_402_, lean_object* v_i_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_402_, v_i_403_, v_a_404_);
lean_dec(v_i_403_);
lean_dec(v_stx_402_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21(lean_object* v_stx_406_, lean_object* v_i_407_, lean_object* v_a_408_, lean_object* v_a_409_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_406_, v_i_407_, v_a_409_);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___boxed(lean_object* v_stx_411_, lean_object* v_i_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
lean_object* v_res_415_; 
v_res_415_ = l_Lean_Fmt_getStxArg_x21(v_stx_411_, v_i_412_, v_a_413_, v_a_414_);
lean_dec_ref(v_a_413_);
lean_dec(v_i_412_);
lean_dec(v_stx_411_);
return v_res_415_;
}
}
static lean_object* _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0(void){
_start:
{
lean_object* v___x_416_; lean_object* v___f_417_; 
v___x_416_ = l_Lean_Fmt_instInhabitedError_default;
v___f_417_ = lean_alloc_closure((void*)(l_EStateM_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_417_, 0, v___x_416_);
return v___f_417_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(lean_object* v_msg_418_, lean_object* v___y_419_, lean_object* v___y_420_){
_start:
{
lean_object* v___f_421_; lean_object* v___f_422_; lean_object* v___x_703__overap_423_; lean_object* v___x_424_; 
v___f_421_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0);
v___f_422_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_422_, 0, v___f_421_);
v___x_703__overap_423_ = lean_panic_fn_borrowed(v___f_422_, v_msg_418_);
lean_dec_ref(v___f_422_);
lean_inc_ref(v___y_419_);
v___x_424_ = lean_apply_2(v___x_703__overap_423_, v___y_419_, v___y_420_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___boxed(lean_object* v_msg_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(v_msg_425_, v___y_426_, v___y_427_);
lean_dec_ref(v___y_426_);
return v_res_428_;
}
}
static lean_object* _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0(void){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_429_ = l_Lean_Fmt_instInhabitedSyntaxLineInfo_default;
v___x_430_ = lean_unsigned_to_nat(0u);
v___x_431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_431_, 0, v___x_430_);
lean_ctor_set(v___x_431_, 1, v___x_429_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(lean_object* v_msg_432_){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_433_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0);
v___x_434_ = lean_panic_fn_borrowed(v___x_433_, v_msg_432_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__0(lean_object* v_x_435_){
_start:
{
lean_object* v_startPos_436_; 
v_startPos_436_ = lean_ctor_get(v_x_435_, 4);
lean_inc(v_startPos_436_);
return v_startPos_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__0___boxed(lean_object* v_x_437_){
_start:
{
lean_object* v_res_438_; 
v_res_438_ = l_Lean_Fmt_getLineInfo_x21___lam__0(v_x_437_);
lean_dec_ref(v_x_437_);
return v_res_438_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_getLineInfo_x21___lam__1(lean_object* v_x1_439_, lean_object* v_x2_440_){
_start:
{
lean_object* v___x_441_; lean_object* v___x_442_; uint8_t v___x_443_; 
v___x_441_ = lean_unsigned_to_nat(1u);
v___x_442_ = lean_nat_add(v_x1_439_, v___x_441_);
v___x_443_ = lean_nat_dec_le(v___x_442_, v_x2_440_);
lean_dec(v___x_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__1___boxed(lean_object* v_x1_444_, lean_object* v_x2_445_){
_start:
{
uint8_t v_res_446_; lean_object* v_r_447_; 
v_res_446_ = l_Lean_Fmt_getLineInfo_x21___lam__1(v_x1_444_, v_x2_445_);
lean_dec(v_x2_445_);
lean_dec(v_x1_444_);
v_r_447_ = lean_box(v_res_446_);
return v_r_447_;
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfo_x21___closed__3(void){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_451_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__2));
v___x_452_ = lean_unsigned_to_nat(2u);
v___x_453_ = lean_unsigned_to_nat(87u);
v___x_454_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__1));
v___x_455_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_456_ = l_mkPanicMessageWithDecl(v___x_455_, v___x_454_, v___x_453_, v___x_452_, v___x_451_);
return v___x_456_;
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfo_x21___closed__9(void){
_start:
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_462_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__8));
v___x_463_ = lean_unsigned_to_nat(14u);
v___x_464_ = lean_unsigned_to_nat(22u);
v___x_465_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__7));
v___x_466_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__6));
v___x_467_ = l_mkPanicMessageWithDecl(v___x_466_, v___x_465_, v___x_464_, v___x_463_, v___x_462_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21(lean_object* v_pos_468_, lean_object* v_a_469_, lean_object* v_a_470_){
_start:
{
lean_object* v___y_475_; lean_object* v_lineInfos_489_; lean_object* v___f_490_; lean_object* v___f_491_; lean_object* v___x_492_; 
v_lineInfos_489_ = lean_ctor_get(v_a_469_, 4);
v___f_490_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_491_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
lean_inc(v_pos_468_);
v___x_492_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_489_, v_pos_468_, v___f_490_, v___f_491_);
if (lean_obj_tag(v___x_492_) == 0)
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_494_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_493_);
v___y_475_ = v___x_494_;
goto v___jp_474_;
}
else
{
lean_object* v_val_495_; 
v_val_495_ = lean_ctor_get(v___x_492_, 0);
lean_inc(v_val_495_);
lean_dec_ref_known(v___x_492_, 1);
v___y_475_ = v_val_495_;
goto v___jp_474_;
}
v___jp_471_:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__3, &l_Lean_Fmt_getLineInfo_x21___closed__3_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__3);
v___x_473_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(v___x_472_, v_a_469_, v_a_470_);
return v___x_473_;
}
v___jp_474_:
{
lean_object* v_snd_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_487_; 
v_snd_476_ = lean_ctor_get(v___y_475_, 1);
v_isSharedCheck_487_ = !lean_is_exclusive(v___y_475_);
if (v_isSharedCheck_487_ == 0)
{
lean_object* v_unused_488_; 
v_unused_488_ = lean_ctor_get(v___y_475_, 0);
lean_dec(v_unused_488_);
v___x_478_ = v___y_475_;
v_isShared_479_ = v_isSharedCheck_487_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_snd_476_);
lean_dec(v___y_475_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_487_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v_startPos_480_; lean_object* v_endPos_481_; uint8_t v___x_482_; 
v_startPos_480_ = lean_ctor_get(v_snd_476_, 4);
v_endPos_481_ = lean_ctor_get(v_snd_476_, 5);
v___x_482_ = lean_nat_dec_le(v_startPos_480_, v_pos_468_);
if (v___x_482_ == 0)
{
lean_del_object(v___x_478_);
lean_dec(v_snd_476_);
lean_dec(v_pos_468_);
goto v___jp_471_;
}
else
{
uint8_t v___x_483_; 
v___x_483_ = lean_nat_dec_le(v_pos_468_, v_endPos_481_);
lean_dec(v_pos_468_);
if (v___x_483_ == 0)
{
lean_del_object(v___x_478_);
lean_dec(v_snd_476_);
goto v___jp_471_;
}
else
{
lean_object* v___x_485_; 
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 1, v_a_470_);
lean_ctor_set(v___x_478_, 0, v_snd_476_);
v___x_485_ = v___x_478_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v_snd_476_);
lean_ctor_set(v_reuseFailAlloc_486_, 1, v_a_470_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___boxed(lean_object* v_pos_496_, lean_object* v_a_497_, lean_object* v_a_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l_Lean_Fmt_getLineInfo_x21(v_pos_496_, v_a_497_, v_a_498_);
lean_dec_ref(v_a_497_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfos_spec__1(lean_object* v_msg_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
lean_object* v___f_503_; lean_object* v___f_504_; lean_object* v___x_1262__overap_505_; lean_object* v___x_506_; 
v___f_503_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0);
v___f_504_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_504_, 0, v___f_503_);
v___x_1262__overap_505_ = lean_panic_fn_borrowed(v___f_504_, v_msg_500_);
lean_dec_ref(v___f_504_);
lean_inc_ref(v___y_501_);
v___x_506_ = lean_apply_2(v___x_1262__overap_505_, v___y_501_, v___y_502_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfos_spec__1___boxed(lean_object* v_msg_507_, lean_object* v___y_508_, lean_object* v___y_509_){
_start:
{
lean_object* v_res_510_; 
v_res_510_ = l_panic___at___00Lean_Fmt_getLineInfos_spec__1(v_msg_507_, v___y_508_, v___y_509_);
lean_dec_ref(v___y_508_);
return v_res_510_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(lean_object* v_a_511_, lean_object* v_b_512_){
_start:
{
lean_object* v_array_513_; lean_object* v_start_514_; lean_object* v_stop_515_; lean_object* v___x_517_; uint8_t v_isShared_518_; uint8_t v_isSharedCheck_528_; 
v_array_513_ = lean_ctor_get(v_a_511_, 0);
v_start_514_ = lean_ctor_get(v_a_511_, 1);
v_stop_515_ = lean_ctor_get(v_a_511_, 2);
v_isSharedCheck_528_ = !lean_is_exclusive(v_a_511_);
if (v_isSharedCheck_528_ == 0)
{
v___x_517_ = v_a_511_;
v_isShared_518_ = v_isSharedCheck_528_;
goto v_resetjp_516_;
}
else
{
lean_inc(v_stop_515_);
lean_inc(v_start_514_);
lean_inc(v_array_513_);
lean_dec(v_a_511_);
v___x_517_ = lean_box(0);
v_isShared_518_ = v_isSharedCheck_528_;
goto v_resetjp_516_;
}
v_resetjp_516_:
{
uint8_t v___x_519_; 
v___x_519_ = lean_nat_dec_lt(v_start_514_, v_stop_515_);
if (v___x_519_ == 0)
{
lean_del_object(v___x_517_);
lean_dec(v_stop_515_);
lean_dec(v_start_514_);
lean_dec_ref(v_array_513_);
return v_b_512_;
}
else
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_523_; 
v___x_520_ = lean_unsigned_to_nat(1u);
v___x_521_ = lean_nat_add(v_start_514_, v___x_520_);
lean_inc_ref(v_array_513_);
if (v_isShared_518_ == 0)
{
lean_ctor_set(v___x_517_, 1, v___x_521_);
v___x_523_ = v___x_517_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_array_513_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v___x_521_);
lean_ctor_set(v_reuseFailAlloc_527_, 2, v_stop_515_);
v___x_523_ = v_reuseFailAlloc_527_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_524_ = lean_array_fget(v_array_513_, v_start_514_);
lean_dec(v_start_514_);
lean_dec_ref(v_array_513_);
v___x_525_ = lean_array_push(v_b_512_, v___x_524_);
v_a_511_ = v___x_523_;
v_b_512_ = v___x_525_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfos___closed__3(void){
_start:
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_533_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__2));
v___x_534_ = lean_unsigned_to_nat(2u);
v___x_535_ = lean_unsigned_to_nat(95u);
v___x_536_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__1));
v___x_537_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_538_ = l_mkPanicMessageWithDecl(v___x_537_, v___x_536_, v___x_535_, v___x_534_, v___x_533_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfos(lean_object* v_pos_539_, lean_object* v_tailPos_540_, lean_object* v_a_541_, lean_object* v_a_542_){
_start:
{
lean_object* v_lineInfos_543_; lean_object* v___y_545_; lean_object* v___y_546_; lean_object* v___f_566_; lean_object* v___f_567_; lean_object* v___y_569_; lean_object* v___x_575_; 
v_lineInfos_543_ = lean_ctor_get(v_a_541_, 4);
v___f_566_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_567_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_575_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_543_, v_pos_539_, v___f_566_, v___f_567_);
if (lean_obj_tag(v___x_575_) == 0)
{
lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_576_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_577_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_576_);
v___y_569_ = v___x_577_;
goto v___jp_568_;
}
else
{
lean_object* v_val_578_; 
v_val_578_ = lean_ctor_get(v___x_575_, 0);
lean_inc(v_val_578_);
lean_dec_ref_known(v___x_575_, 1);
v___y_569_ = v_val_578_;
goto v___jp_568_;
}
v___jp_544_:
{
lean_object* v_fst_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_564_; 
v_fst_547_ = lean_ctor_get(v___y_546_, 0);
v_isSharedCheck_564_ = !lean_is_exclusive(v___y_546_);
if (v_isSharedCheck_564_ == 0)
{
lean_object* v_unused_565_; 
v_unused_565_ = lean_ctor_get(v___y_546_, 1);
lean_dec(v_unused_565_);
v___x_549_ = v___y_546_;
v_isShared_550_ = v_isSharedCheck_564_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_fst_547_);
lean_dec(v___y_546_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_564_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; uint8_t v___x_558_; 
v___x_551_ = lean_unsigned_to_nat(1u);
v___x_552_ = lean_nat_add(v_fst_547_, v___x_551_);
lean_dec(v_fst_547_);
lean_inc_ref(v_lineInfos_543_);
v___x_553_ = l_Array_toSubarray___redArg(v_lineInfos_543_, v___y_545_, v___x_552_);
v___x_554_ = lean_unsigned_to_nat(0u);
v___x_555_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__0));
v___x_556_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v___x_553_, v___x_555_);
v___x_557_ = lean_array_get_size(v___x_556_);
v___x_558_ = lean_nat_dec_eq(v___x_557_, v___x_554_);
if (v___x_558_ == 0)
{
lean_object* v___x_560_; 
if (v_isShared_550_ == 0)
{
lean_ctor_set(v___x_549_, 1, v_a_542_);
lean_ctor_set(v___x_549_, 0, v___x_556_);
v___x_560_ = v___x_549_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v_a_542_);
v___x_560_ = v_reuseFailAlloc_561_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
return v___x_560_;
}
}
else
{
lean_object* v___x_562_; lean_object* v___x_563_; 
lean_dec_ref(v___x_556_);
lean_del_object(v___x_549_);
v___x_562_ = lean_obj_once(&l_Lean_Fmt_getLineInfos___closed__3, &l_Lean_Fmt_getLineInfos___closed__3_once, _init_l_Lean_Fmt_getLineInfos___closed__3);
v___x_563_ = l_panic___at___00Lean_Fmt_getLineInfos_spec__1(v___x_562_, v_a_541_, v_a_542_);
return v___x_563_;
}
}
}
v___jp_568_:
{
lean_object* v_fst_570_; lean_object* v___x_571_; 
v_fst_570_ = lean_ctor_get(v___y_569_, 0);
lean_inc(v_fst_570_);
lean_dec_ref(v___y_569_);
v___x_571_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_543_, v_tailPos_540_, v___f_566_, v___f_567_);
if (lean_obj_tag(v___x_571_) == 0)
{
lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_572_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_573_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_572_);
v___y_545_ = v_fst_570_;
v___y_546_ = v___x_573_;
goto v___jp_544_;
}
else
{
lean_object* v_val_574_; 
v_val_574_ = lean_ctor_get(v___x_571_, 0);
lean_inc(v_val_574_);
lean_dec_ref_known(v___x_571_, 1);
v___y_545_ = v_fst_570_;
v___y_546_ = v_val_574_;
goto v___jp_544_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfos___boxed(lean_object* v_pos_579_, lean_object* v_tailPos_580_, lean_object* v_a_581_, lean_object* v_a_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l_Lean_Fmt_getLineInfos(v_pos_579_, v_tailPos_580_, v_a_581_, v_a_582_);
lean_dec_ref(v_a_581_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0(lean_object* v_inst_584_, lean_object* v_R_585_, lean_object* v_a_586_, lean_object* v_b_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v_a_586_, v_b_587_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getNextLineInfo_x3f(lean_object* v_pos_589_, lean_object* v_a_590_, lean_object* v_a_591_){
_start:
{
lean_object* v_lineInfos_592_; lean_object* v___y_594_; lean_object* v___f_614_; lean_object* v___f_615_; lean_object* v___x_616_; 
v_lineInfos_592_ = lean_ctor_get(v_a_590_, 4);
v___f_614_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_615_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_616_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_592_, v_pos_589_, v___f_614_, v___f_615_);
if (lean_obj_tag(v___x_616_) == 0)
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_618_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_617_);
v___y_594_ = v___x_618_;
goto v___jp_593_;
}
else
{
lean_object* v_val_619_; 
v_val_619_ = lean_ctor_get(v___x_616_, 0);
lean_inc(v_val_619_);
lean_dec_ref_known(v___x_616_, 1);
v___y_594_ = v_val_619_;
goto v___jp_593_;
}
v___jp_593_:
{
lean_object* v_fst_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_612_; 
v_fst_595_ = lean_ctor_get(v___y_594_, 0);
v_isSharedCheck_612_ = !lean_is_exclusive(v___y_594_);
if (v_isSharedCheck_612_ == 0)
{
lean_object* v_unused_613_; 
v_unused_613_ = lean_ctor_get(v___y_594_, 1);
lean_dec(v_unused_613_);
v___x_597_ = v___y_594_;
v_isShared_598_ = v_isSharedCheck_612_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_fst_595_);
lean_dec(v___y_594_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_612_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; uint8_t v___x_602_; 
v___x_599_ = lean_unsigned_to_nat(1u);
v___x_600_ = lean_nat_add(v_fst_595_, v___x_599_);
lean_dec(v_fst_595_);
v___x_601_ = lean_array_get_size(v_lineInfos_592_);
v___x_602_ = lean_nat_dec_lt(v___x_600_, v___x_601_);
if (v___x_602_ == 0)
{
lean_object* v___x_603_; lean_object* v___x_605_; 
lean_dec(v___x_600_);
v___x_603_ = lean_box(0);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 1, v_a_591_);
lean_ctor_set(v___x_597_, 0, v___x_603_);
v___x_605_ = v___x_597_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v___x_603_);
lean_ctor_set(v_reuseFailAlloc_606_, 1, v_a_591_);
v___x_605_ = v_reuseFailAlloc_606_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
return v___x_605_;
}
}
else
{
lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_610_; 
v___x_607_ = lean_array_fget_borrowed(v_lineInfos_592_, v___x_600_);
lean_dec(v___x_600_);
lean_inc(v___x_607_);
v___x_608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_608_, 0, v___x_607_);
if (v_isShared_598_ == 0)
{
lean_ctor_set(v___x_597_, 1, v_a_591_);
lean_ctor_set(v___x_597_, 0, v___x_608_);
v___x_610_ = v___x_597_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_a_591_);
v___x_610_ = v_reuseFailAlloc_611_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
return v___x_610_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getNextLineInfo_x3f___boxed(lean_object* v_pos_620_, lean_object* v_a_621_, lean_object* v_a_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_Fmt_getNextLineInfo_x3f(v_pos_620_, v_a_621_, v_a_622_);
lean_dec_ref(v_a_621_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(size_t v_sz_624_, size_t v_i_625_, lean_object* v_bs_626_, lean_object* v___y_627_){
_start:
{
uint8_t v___x_628_; 
v___x_628_ = lean_usize_dec_lt(v_i_625_, v_sz_624_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; 
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v_bs_626_);
lean_ctor_set(v___x_629_, 1, v___y_627_);
return v___x_629_;
}
else
{
lean_object* v_v_630_; lean_object* v_fst_631_; lean_object* v_snd_632_; lean_object* v___x_633_; lean_object* v_bs_x27_634_; lean_object* v_a_636_; lean_object* v_a_637_; 
v_v_630_ = lean_array_uget_borrowed(v_bs_626_, v_i_625_);
v_fst_631_ = lean_ctor_get(v_v_630_, 0);
lean_inc(v_fst_631_);
v_snd_632_ = lean_ctor_get(v_v_630_, 1);
lean_inc(v_snd_632_);
v___x_633_ = lean_unsigned_to_nat(0u);
v_bs_x27_634_ = lean_array_uset(v_bs_626_, v_i_625_, v___x_633_);
if (lean_obj_tag(v_snd_632_) == 0)
{
v_a_636_ = v_fst_631_;
v_a_637_ = v___y_627_;
goto v___jp_635_;
}
else
{
lean_object* v_val_642_; lean_object* v_doc_643_; lean_object* v_metaData_644_; lean_object* v___x_645_; 
v_val_642_ = lean_ctor_get(v_snd_632_, 0);
lean_inc(v_val_642_);
lean_dec_ref_known(v_snd_632_, 1);
v_doc_643_ = lean_ctor_get(v_fst_631_, 0);
lean_inc(v_doc_643_);
v_metaData_644_ = lean_ctor_get(v_fst_631_, 1);
lean_inc(v_metaData_644_);
lean_dec(v_fst_631_);
v___x_645_ = l_Lean_Fmt_TaggedDoc_taggedWhitespace___redArg(v_doc_643_, v_val_642_, v___y_627_);
if (lean_obj_tag(v___x_645_) == 0)
{
lean_object* v_a_646_; lean_object* v_a_647_; lean_object* v_doc_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_655_; 
v_a_646_ = lean_ctor_get(v___x_645_, 0);
lean_inc(v_a_646_);
v_a_647_ = lean_ctor_get(v___x_645_, 1);
lean_inc(v_a_647_);
lean_dec_ref_known(v___x_645_, 2);
v_doc_648_ = lean_ctor_get(v_a_646_, 0);
v_isSharedCheck_655_ = !lean_is_exclusive(v_a_646_);
if (v_isSharedCheck_655_ == 0)
{
lean_object* v_unused_656_; 
v_unused_656_ = lean_ctor_get(v_a_646_, 1);
lean_dec(v_unused_656_);
v___x_650_ = v_a_646_;
v_isShared_651_ = v_isSharedCheck_655_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_doc_648_);
lean_dec(v_a_646_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_655_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_653_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 1, v_metaData_644_);
v___x_653_ = v___x_650_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v_doc_648_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v_metaData_644_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
v_a_636_ = v___x_653_;
v_a_637_ = v_a_647_;
goto v___jp_635_;
}
}
}
else
{
lean_object* v_a_657_; lean_object* v_a_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_665_; 
lean_dec(v_metaData_644_);
lean_dec_ref(v_bs_x27_634_);
v_a_657_ = lean_ctor_get(v___x_645_, 0);
v_a_658_ = lean_ctor_get(v___x_645_, 1);
v_isSharedCheck_665_ = !lean_is_exclusive(v___x_645_);
if (v_isSharedCheck_665_ == 0)
{
v___x_660_ = v___x_645_;
v_isShared_661_ = v_isSharedCheck_665_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_a_658_);
lean_inc(v_a_657_);
lean_dec(v___x_645_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_665_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_663_; 
if (v_isShared_661_ == 0)
{
v___x_663_ = v___x_660_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v_a_657_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v_a_658_);
v___x_663_ = v_reuseFailAlloc_664_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
return v___x_663_;
}
}
}
}
v___jp_635_:
{
size_t v___x_638_; size_t v___x_639_; lean_object* v___x_640_; 
v___x_638_ = ((size_t)1ULL);
v___x_639_ = lean_usize_add(v_i_625_, v___x_638_);
v___x_640_ = lean_array_uset(v_bs_x27_634_, v_i_625_, v_a_636_);
v_i_625_ = v___x_639_;
v_bs_626_ = v___x_640_;
v___y_627_ = v_a_637_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg___boxed(lean_object* v_sz_666_, lean_object* v_i_667_, lean_object* v_bs_668_, lean_object* v___y_669_){
_start:
{
size_t v_sz_boxed_670_; size_t v_i_boxed_671_; lean_object* v_res_672_; 
v_sz_boxed_670_ = lean_unbox_usize(v_sz_666_);
lean_dec(v_sz_666_);
v_i_boxed_671_ = lean_unbox_usize(v_i_667_);
lean_dec(v_i_667_);
v_res_672_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_boxed_670_, v_i_boxed_671_, v_bs_668_, v___y_669_);
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWhitespace(lean_object* v_stx_673_, lean_object* v_fmtLeading_674_, lean_object* v_a_675_, lean_object* v_a_676_){
_start:
{
lean_object* v___x_677_; 
v___x_677_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f(v_stx_673_);
if (lean_obj_tag(v___x_677_) == 1)
{
lean_object* v_val_678_; lean_object* v___x_679_; 
v_val_678_ = lean_ctor_get(v___x_677_, 0);
lean_inc(v_val_678_);
lean_dec_ref_known(v___x_677_, 1);
v___x_679_ = l_Lean_Syntax_getLeading_x3f(v_val_678_);
if (lean_obj_tag(v___x_679_) == 1)
{
lean_object* v_val_680_; lean_object* v___x_681_; 
v_val_680_ = lean_ctor_get(v___x_679_, 0);
lean_inc(v_val_680_);
lean_dec_ref_known(v___x_679_, 1);
lean_inc_ref(v_a_675_);
v___x_681_ = lean_apply_4(v_fmtLeading_674_, v_val_678_, v_val_680_, v_a_675_, v_a_676_);
if (lean_obj_tag(v___x_681_) == 0)
{
lean_object* v_a_682_; lean_object* v_a_683_; size_t v_sz_684_; size_t v___x_685_; lean_object* v___x_686_; 
v_a_682_ = lean_ctor_get(v___x_681_, 0);
lean_inc(v_a_682_);
v_a_683_ = lean_ctor_get(v___x_681_, 1);
lean_inc(v_a_683_);
lean_dec_ref_known(v___x_681_, 2);
v_sz_684_ = lean_array_size(v_a_682_);
v___x_685_ = ((size_t)0ULL);
v___x_686_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_684_, v___x_685_, v_a_682_, v_a_683_);
if (lean_obj_tag(v___x_686_) == 0)
{
lean_object* v_a_687_; lean_object* v_a_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_696_; 
v_a_687_ = lean_ctor_get(v___x_686_, 0);
v_a_688_ = lean_ctor_get(v___x_686_, 1);
v_isSharedCheck_696_ = !lean_is_exclusive(v___x_686_);
if (v_isSharedCheck_696_ == 0)
{
v___x_690_ = v___x_686_;
v_isShared_691_ = v_isSharedCheck_696_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_a_688_);
lean_inc(v_a_687_);
lean_dec(v___x_686_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_696_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v___x_692_; lean_object* v___x_694_; 
v___x_692_ = l_Lean_Fmt_TaggedDoc_join(v_a_687_);
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 0, v___x_692_);
v___x_694_ = v___x_690_;
goto v_reusejp_693_;
}
else
{
lean_object* v_reuseFailAlloc_695_; 
v_reuseFailAlloc_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_695_, 0, v___x_692_);
lean_ctor_set(v_reuseFailAlloc_695_, 1, v_a_688_);
v___x_694_ = v_reuseFailAlloc_695_;
goto v_reusejp_693_;
}
v_reusejp_693_:
{
return v___x_694_;
}
}
}
else
{
lean_object* v_a_697_; lean_object* v_a_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_705_; 
v_a_697_ = lean_ctor_get(v___x_686_, 0);
v_a_698_ = lean_ctor_get(v___x_686_, 1);
v_isSharedCheck_705_ = !lean_is_exclusive(v___x_686_);
if (v_isSharedCheck_705_ == 0)
{
v___x_700_ = v___x_686_;
v_isShared_701_ = v_isSharedCheck_705_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_a_698_);
lean_inc(v_a_697_);
lean_dec(v___x_686_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_705_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v___x_703_; 
if (v_isShared_701_ == 0)
{
v___x_703_ = v___x_700_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_a_697_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v_a_698_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
}
}
else
{
lean_object* v_a_706_; lean_object* v_a_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_714_; 
v_a_706_ = lean_ctor_get(v___x_681_, 0);
v_a_707_ = lean_ctor_get(v___x_681_, 1);
v_isSharedCheck_714_ = !lean_is_exclusive(v___x_681_);
if (v_isSharedCheck_714_ == 0)
{
v___x_709_ = v___x_681_;
v_isShared_710_ = v_isSharedCheck_714_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_a_707_);
lean_inc(v_a_706_);
lean_dec(v___x_681_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_714_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v___x_712_; 
if (v_isShared_710_ == 0)
{
v___x_712_ = v___x_709_;
goto v_reusejp_711_;
}
else
{
lean_object* v_reuseFailAlloc_713_; 
v_reuseFailAlloc_713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_713_, 0, v_a_706_);
lean_ctor_set(v_reuseFailAlloc_713_, 1, v_a_707_);
v___x_712_ = v_reuseFailAlloc_713_;
goto v_reusejp_711_;
}
v_reusejp_711_:
{
return v___x_712_;
}
}
}
}
else
{
lean_object* v___x_715_; lean_object* v___x_716_; 
lean_dec(v___x_679_);
lean_dec(v_val_678_);
lean_dec_ref(v_fmtLeading_674_);
v___x_715_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_716_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_716_, 0, v___x_715_);
lean_ctor_set(v___x_716_, 1, v_a_676_);
return v___x_716_;
}
}
else
{
lean_object* v___x_717_; lean_object* v___x_718_; 
lean_dec(v___x_677_);
lean_dec_ref(v_fmtLeading_674_);
v___x_717_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_718_, 0, v___x_717_);
lean_ctor_set(v___x_718_, 1, v_a_676_);
return v___x_718_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWhitespace___boxed(lean_object* v_stx_719_, lean_object* v_fmtLeading_720_, lean_object* v_a_721_, lean_object* v_a_722_){
_start:
{
lean_object* v_res_723_; 
v_res_723_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_719_, v_fmtLeading_720_, v_a_721_, v_a_722_);
lean_dec_ref(v_a_721_);
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0(size_t v_sz_724_, size_t v_i_725_, lean_object* v_bs_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_724_, v_i_725_, v_bs_726_, v___y_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___boxed(lean_object* v_sz_730_, lean_object* v_i_731_, lean_object* v_bs_732_, lean_object* v___y_733_, lean_object* v___y_734_){
_start:
{
size_t v_sz_boxed_735_; size_t v_i_boxed_736_; lean_object* v_res_737_; 
v_sz_boxed_735_ = lean_unbox_usize(v_sz_730_);
lean_dec(v_sz_730_);
v_i_boxed_736_ = lean_unbox_usize(v_i_731_);
lean_dec(v_i_731_);
v_res_737_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0(v_sz_boxed_735_, v_i_boxed_736_, v_bs_732_, v___y_733_, v___y_734_);
lean_dec_ref(v___y_733_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWhitespace(lean_object* v_stx_738_, lean_object* v_fmtTrailing_739_, lean_object* v_a_740_, lean_object* v_a_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f(v_stx_738_);
if (lean_obj_tag(v___x_742_) == 1)
{
lean_object* v_val_743_; lean_object* v___x_744_; 
v_val_743_ = lean_ctor_get(v___x_742_, 0);
lean_inc(v_val_743_);
lean_dec_ref_known(v___x_742_, 1);
v___x_744_ = l_Lean_Syntax_getTrailing_x3f(v_val_743_);
if (lean_obj_tag(v___x_744_) == 1)
{
lean_object* v_val_745_; lean_object* v___x_746_; 
v_val_745_ = lean_ctor_get(v___x_744_, 0);
lean_inc(v_val_745_);
lean_dec_ref_known(v___x_744_, 1);
lean_inc_ref(v_a_740_);
v___x_746_ = lean_apply_4(v_fmtTrailing_739_, v_val_743_, v_val_745_, v_a_740_, v_a_741_);
if (lean_obj_tag(v___x_746_) == 0)
{
lean_object* v_a_747_; lean_object* v_a_748_; size_t v_sz_749_; size_t v___x_750_; lean_object* v___x_751_; 
v_a_747_ = lean_ctor_get(v___x_746_, 0);
lean_inc(v_a_747_);
v_a_748_ = lean_ctor_get(v___x_746_, 1);
lean_inc(v_a_748_);
lean_dec_ref_known(v___x_746_, 2);
v_sz_749_ = lean_array_size(v_a_747_);
v___x_750_ = ((size_t)0ULL);
v___x_751_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_749_, v___x_750_, v_a_747_, v_a_748_);
if (lean_obj_tag(v___x_751_) == 0)
{
lean_object* v_a_752_; lean_object* v_a_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_761_; 
v_a_752_ = lean_ctor_get(v___x_751_, 0);
v_a_753_ = lean_ctor_get(v___x_751_, 1);
v_isSharedCheck_761_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_761_ == 0)
{
v___x_755_ = v___x_751_;
v_isShared_756_ = v_isSharedCheck_761_;
goto v_resetjp_754_;
}
else
{
lean_inc(v_a_753_);
lean_inc(v_a_752_);
lean_dec(v___x_751_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_761_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
lean_object* v___x_757_; lean_object* v___x_759_; 
v___x_757_ = l_Lean_Fmt_TaggedDoc_join(v_a_752_);
if (v_isShared_756_ == 0)
{
lean_ctor_set(v___x_755_, 0, v___x_757_);
v___x_759_ = v___x_755_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_760_; 
v_reuseFailAlloc_760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_760_, 0, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_760_, 1, v_a_753_);
v___x_759_ = v_reuseFailAlloc_760_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
return v___x_759_;
}
}
}
else
{
lean_object* v_a_762_; lean_object* v_a_763_; lean_object* v___x_765_; uint8_t v_isShared_766_; uint8_t v_isSharedCheck_770_; 
v_a_762_ = lean_ctor_get(v___x_751_, 0);
v_a_763_ = lean_ctor_get(v___x_751_, 1);
v_isSharedCheck_770_ = !lean_is_exclusive(v___x_751_);
if (v_isSharedCheck_770_ == 0)
{
v___x_765_ = v___x_751_;
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
else
{
lean_inc(v_a_763_);
lean_inc(v_a_762_);
lean_dec(v___x_751_);
v___x_765_ = lean_box(0);
v_isShared_766_ = v_isSharedCheck_770_;
goto v_resetjp_764_;
}
v_resetjp_764_:
{
lean_object* v___x_768_; 
if (v_isShared_766_ == 0)
{
v___x_768_ = v___x_765_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_a_762_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v_a_763_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
return v___x_768_;
}
}
}
}
else
{
lean_object* v_a_771_; lean_object* v_a_772_; lean_object* v___x_774_; uint8_t v_isShared_775_; uint8_t v_isSharedCheck_779_; 
v_a_771_ = lean_ctor_get(v___x_746_, 0);
v_a_772_ = lean_ctor_get(v___x_746_, 1);
v_isSharedCheck_779_ = !lean_is_exclusive(v___x_746_);
if (v_isSharedCheck_779_ == 0)
{
v___x_774_ = v___x_746_;
v_isShared_775_ = v_isSharedCheck_779_;
goto v_resetjp_773_;
}
else
{
lean_inc(v_a_772_);
lean_inc(v_a_771_);
lean_dec(v___x_746_);
v___x_774_ = lean_box(0);
v_isShared_775_ = v_isSharedCheck_779_;
goto v_resetjp_773_;
}
v_resetjp_773_:
{
lean_object* v___x_777_; 
if (v_isShared_775_ == 0)
{
v___x_777_ = v___x_774_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_778_; 
v_reuseFailAlloc_778_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_778_, 0, v_a_771_);
lean_ctor_set(v_reuseFailAlloc_778_, 1, v_a_772_);
v___x_777_ = v_reuseFailAlloc_778_;
goto v_reusejp_776_;
}
v_reusejp_776_:
{
return v___x_777_;
}
}
}
}
else
{
lean_object* v___x_780_; lean_object* v___x_781_; 
lean_dec(v___x_744_);
lean_dec(v_val_743_);
lean_dec_ref(v_fmtTrailing_739_);
v___x_780_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_781_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_781_, 0, v___x_780_);
lean_ctor_set(v___x_781_, 1, v_a_741_);
return v___x_781_;
}
}
else
{
lean_object* v___x_782_; lean_object* v___x_783_; 
lean_dec(v___x_742_);
lean_dec_ref(v_fmtTrailing_739_);
v___x_782_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_783_, 0, v___x_782_);
lean_ctor_set(v___x_783_, 1, v_a_741_);
return v___x_783_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWhitespace___boxed(lean_object* v_stx_784_, lean_object* v_fmtTrailing_785_, lean_object* v_a_786_, lean_object* v_a_787_){
_start:
{
lean_object* v_res_788_; 
v_res_788_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_784_, v_fmtTrailing_785_, v_a_786_, v_a_787_);
lean_dec_ref(v_a_786_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1(lean_object* v_env_789_, lean_object* v_opts_790_, lean_object* v_kind_791_){
_start:
{
uint8_t v___x_792_; lean_object* v___x_793_; 
v___x_792_ = 1;
v___x_793_ = l_Lean_Environment_evalConst___redArg(v_env_789_, v_opts_790_, v_kind_791_, v___x_792_);
if (lean_obj_tag(v___x_793_) == 0)
{
lean_object* v___x_794_; 
lean_dec_ref_known(v___x_793_, 1);
v___x_794_ = lean_box(0);
return v___x_794_;
}
else
{
lean_object* v_a_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_802_; 
v_a_795_ = lean_ctor_get(v___x_793_, 0);
v_isSharedCheck_802_ = !lean_is_exclusive(v___x_793_);
if (v_isSharedCheck_802_ == 0)
{
v___x_797_ = v___x_793_;
v_isShared_798_ = v_isSharedCheck_802_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_a_795_);
lean_dec(v___x_793_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_802_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___x_800_; 
if (v_isShared_798_ == 0)
{
v___x_800_ = v___x_797_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v_a_795_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
return v___x_800_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1___boxed(lean_object* v_env_803_, lean_object* v_opts_804_, lean_object* v_kind_805_){
_start:
{
lean_object* v_res_806_; 
v_res_806_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1(v_env_803_, v_opts_804_, v_kind_805_);
lean_dec(v_kind_805_);
lean_dec_ref(v_opts_804_);
lean_dec_ref(v_env_803_);
return v_res_806_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0(void){
_start:
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_807_ = lean_box(0);
v___x_808_ = lean_unsigned_to_nat(16u);
v___x_809_ = lean_mk_array(v___x_808_, v___x_807_);
return v___x_809_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1(void){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_810_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0);
v___x_811_ = lean_unsigned_to_nat(0u);
v___x_812_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_812_, 0, v___x_811_);
lean_ctor_set(v___x_812_, 1, v___x_810_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(lean_object* v_env_824_, lean_object* v_opts_825_, lean_object* v_kind_826_){
_start:
{
uint8_t v___x_827_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___y_831_; uint8_t v___y_832_; lean_object* v___y_833_; lean_object* v___y_844_; lean_object* v___y_845_; uint8_t v___y_846_; lean_object* v___y_847_; uint8_t v___y_848_; lean_object* v___x_896_; 
v___x_827_ = 0;
v___x_896_ = l_Lean_Environment_find_x3f(v_env_824_, v_kind_826_, v___x_827_);
if (lean_obj_tag(v___x_896_) == 0)
{
lean_object* v___x_897_; 
v___x_897_ = lean_box(0);
return v___x_897_;
}
else
{
lean_object* v_val_898_; lean_object* v___x_899_; lean_object* v___x_900_; uint8_t v___x_901_; 
v_val_898_ = lean_ctor_get(v___x_896_, 0);
lean_inc(v_val_898_);
lean_dec_ref_known(v___x_896_, 1);
v___x_899_ = l_Lean_ConstantInfo_type(v_val_898_);
lean_dec(v_val_898_);
v___x_900_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_901_ = l_Lean_Expr_isConstOf(v___x_899_, v___x_900_);
if (v___x_901_ == 0)
{
lean_object* v___x_902_; uint8_t v___x_903_; 
v___x_902_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8));
v___x_903_ = l_Lean_Expr_isConstOf(v___x_899_, v___x_902_);
lean_dec_ref(v___x_899_);
if (v___x_903_ == 0)
{
lean_object* v___x_904_; 
v___x_904_ = lean_box(0);
return v___x_904_;
}
else
{
goto v___jp_861_;
}
}
else
{
lean_dec_ref(v___x_899_);
goto v___jp_861_;
}
}
v___jp_828_:
{
lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v___x_836_; 
v___x_834_ = lean_unsigned_to_nat(1u);
v___x_835_ = lean_nat_add(v___y_830_, v___x_834_);
lean_dec(v___y_830_);
v___x_836_ = lean_nat_dec_eq(v___x_835_, v___y_829_);
lean_dec(v___x_835_);
if (v___x_836_ == 0)
{
lean_object* v___x_837_; 
lean_dec(v___y_833_);
lean_dec(v___y_831_);
lean_dec(v___y_829_);
v___x_837_ = lean_box(0);
return v___x_837_;
}
else
{
uint8_t v___x_838_; 
v___x_838_ = lean_nat_dec_eq(v___y_829_, v___y_833_);
lean_dec(v___y_833_);
lean_dec(v___y_829_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; 
lean_dec(v___y_831_);
v___x_839_ = lean_box(0);
return v___x_839_;
}
else
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_840_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_841_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_841_, 0, v___y_831_);
lean_ctor_set(v___x_841_, 1, v___x_840_);
lean_ctor_set_uint8(v___x_841_, sizeof(void*)*2, v___y_832_);
lean_ctor_set_uint8(v___x_841_, sizeof(void*)*2 + 1, v___x_827_);
v___x_842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_842_, 0, v___x_841_);
return v___x_842_;
}
}
}
v___jp_843_:
{
lean_object* v___x_849_; lean_object* v___x_850_; 
lean_inc(v___y_847_);
lean_inc(v___y_844_);
lean_inc(v___y_845_);
v___x_849_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_849_, 0, v___y_845_);
lean_ctor_set(v___x_849_, 1, v___y_844_);
lean_ctor_set(v___x_849_, 2, v___y_847_);
v___x_850_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_850_, 0, v___x_849_);
if (v___y_848_ == 0)
{
uint8_t v___x_851_; 
v___x_851_ = lean_nat_dec_eq(v___y_845_, v___y_847_);
if (v___x_851_ == 0)
{
v___y_829_ = v___y_844_;
v___y_830_ = v___y_845_;
v___y_831_ = v___x_850_;
v___y_832_ = v___y_846_;
v___y_833_ = v___y_847_;
goto v___jp_828_;
}
else
{
lean_object* v___x_852_; lean_object* v___x_853_; uint8_t v___x_854_; 
v___x_852_ = lean_unsigned_to_nat(1u);
v___x_853_ = lean_nat_add(v___y_847_, v___x_852_);
v___x_854_ = lean_nat_dec_eq(v___y_844_, v___x_853_);
lean_dec(v___x_853_);
if (v___x_854_ == 0)
{
v___y_829_ = v___y_844_;
v___y_830_ = v___y_845_;
v___y_831_ = v___x_850_;
v___y_832_ = v___y_846_;
v___y_833_ = v___y_847_;
goto v___jp_828_;
}
else
{
lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; 
lean_dec(v___y_847_);
lean_dec(v___y_845_);
lean_dec(v___y_844_);
v___x_855_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_856_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_856_, 0, v___x_850_);
lean_ctor_set(v___x_856_, 1, v___x_855_);
lean_ctor_set_uint8(v___x_856_, sizeof(void*)*2, v___x_827_);
lean_ctor_set_uint8(v___x_856_, sizeof(void*)*2 + 1, v___x_827_);
v___x_857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_857_, 0, v___x_856_);
return v___x_857_;
}
}
}
else
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; 
lean_dec(v___y_847_);
lean_dec(v___y_845_);
lean_dec(v___y_844_);
v___x_858_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_859_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_859_, 0, v___x_850_);
lean_ctor_set(v___x_859_, 1, v___x_858_);
lean_ctor_set_uint8(v___x_859_, sizeof(void*)*2, v___x_827_);
lean_ctor_set_uint8(v___x_859_, sizeof(void*)*2 + 1, v___x_827_);
v___x_860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_860_, 0, v___x_859_);
return v___x_860_;
}
}
v___jp_861_:
{
uint8_t v___x_862_; lean_object* v___x_863_; 
v___x_862_ = 1;
v___x_863_ = l_Lean_Environment_evalConst___redArg(v_env_824_, v_opts_825_, v_kind_826_, v___x_862_);
if (lean_obj_tag(v___x_863_) == 0)
{
lean_object* v___x_864_; 
lean_dec_ref_known(v___x_863_, 1);
v___x_864_ = lean_box(0);
return v___x_864_;
}
else
{
lean_object* v_a_865_; 
v_a_865_ = lean_ctor_get(v___x_863_, 0);
lean_inc(v_a_865_);
lean_dec_ref_known(v___x_863_, 1);
if (lean_obj_tag(v_a_865_) == 4)
{
lean_object* v_p_866_; 
v_p_866_ = lean_ctor_get(v_a_865_, 3);
lean_inc_ref(v_p_866_);
if (lean_obj_tag(v_p_866_) == 2)
{
lean_object* v_name_867_; 
v_name_867_ = lean_ctor_get(v_p_866_, 0);
lean_inc(v_name_867_);
if (lean_obj_tag(v_name_867_) == 1)
{
lean_object* v_pre_868_; 
v_pre_868_ = lean_ctor_get(v_name_867_, 0);
if (lean_obj_tag(v_pre_868_) == 0)
{
lean_object* v_prec_869_; lean_object* v_lhsPrec_870_; lean_object* v_p_u2081_871_; lean_object* v_p_u2082_872_; lean_object* v_str_873_; lean_object* v___x_874_; uint8_t v___x_875_; 
v_prec_869_ = lean_ctor_get(v_a_865_, 1);
lean_inc(v_prec_869_);
v_lhsPrec_870_ = lean_ctor_get(v_a_865_, 2);
lean_inc(v_lhsPrec_870_);
lean_dec_ref_known(v_a_865_, 4);
v_p_u2081_871_ = lean_ctor_get(v_p_866_, 1);
lean_inc_ref(v_p_u2081_871_);
v_p_u2082_872_ = lean_ctor_get(v_p_866_, 2);
lean_inc_ref(v_p_u2082_872_);
lean_dec_ref_known(v_p_866_, 3);
v_str_873_ = lean_ctor_get(v_name_867_, 1);
lean_inc_ref(v_str_873_);
lean_dec_ref_known(v_name_867_, 2);
v___x_874_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2));
v___x_875_ = lean_string_dec_eq(v_str_873_, v___x_874_);
lean_dec_ref(v_str_873_);
if (v___x_875_ == 0)
{
lean_object* v___x_876_; 
lean_dec_ref(v_p_u2082_872_);
lean_dec_ref(v_p_u2081_871_);
lean_dec(v_lhsPrec_870_);
lean_dec(v_prec_869_);
v___x_876_ = lean_box(0);
return v___x_876_;
}
else
{
if (lean_obj_tag(v_p_u2081_871_) == 5)
{
lean_dec_ref_known(v_p_u2081_871_, 1);
if (lean_obj_tag(v_p_u2082_872_) == 7)
{
lean_object* v_catName_877_; 
v_catName_877_ = lean_ctor_get(v_p_u2082_872_, 0);
lean_inc(v_catName_877_);
if (lean_obj_tag(v_catName_877_) == 1)
{
lean_object* v_pre_878_; 
v_pre_878_ = lean_ctor_get(v_catName_877_, 0);
if (lean_obj_tag(v_pre_878_) == 0)
{
lean_object* v_rbp_879_; lean_object* v_str_880_; lean_object* v___x_881_; uint8_t v___x_882_; 
v_rbp_879_ = lean_ctor_get(v_p_u2082_872_, 1);
lean_inc(v_rbp_879_);
lean_dec_ref_known(v_p_u2082_872_, 2);
v_str_880_ = lean_ctor_get(v_catName_877_, 1);
lean_inc_ref(v_str_880_);
lean_dec_ref_known(v_catName_877_, 2);
v___x_881_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3));
v___x_882_ = lean_string_dec_eq(v_str_880_, v___x_881_);
lean_dec_ref(v_str_880_);
if (v___x_882_ == 0)
{
lean_object* v___x_883_; 
lean_dec(v_rbp_879_);
lean_dec(v_lhsPrec_870_);
lean_dec(v_prec_869_);
v___x_883_ = lean_box(0);
return v___x_883_;
}
else
{
uint8_t v___x_884_; 
v___x_884_ = lean_nat_dec_eq(v_prec_869_, v_lhsPrec_870_);
if (v___x_884_ == 0)
{
v___y_844_ = v_lhsPrec_870_;
v___y_845_ = v_prec_869_;
v___y_846_ = v___x_882_;
v___y_847_ = v_rbp_879_;
v___y_848_ = v___x_827_;
goto v___jp_843_;
}
else
{
lean_object* v___x_885_; lean_object* v___x_886_; uint8_t v___x_887_; 
v___x_885_ = lean_unsigned_to_nat(1u);
v___x_886_ = lean_nat_add(v_lhsPrec_870_, v___x_885_);
v___x_887_ = lean_nat_dec_eq(v___x_886_, v_rbp_879_);
lean_dec(v___x_886_);
v___y_844_ = v_lhsPrec_870_;
v___y_845_ = v_prec_869_;
v___y_846_ = v___x_882_;
v___y_847_ = v_rbp_879_;
v___y_848_ = v___x_887_;
goto v___jp_843_;
}
}
}
else
{
lean_object* v___x_888_; 
lean_dec_ref_known(v_catName_877_, 2);
lean_dec_ref_known(v_p_u2082_872_, 2);
lean_dec(v_lhsPrec_870_);
lean_dec(v_prec_869_);
v___x_888_ = lean_box(0);
return v___x_888_;
}
}
else
{
lean_object* v___x_889_; 
lean_dec_ref_known(v_p_u2082_872_, 2);
lean_dec(v_catName_877_);
lean_dec(v_lhsPrec_870_);
lean_dec(v_prec_869_);
v___x_889_ = lean_box(0);
return v___x_889_;
}
}
else
{
lean_object* v___x_890_; 
lean_dec_ref(v_p_u2082_872_);
lean_dec(v_lhsPrec_870_);
lean_dec(v_prec_869_);
v___x_890_ = lean_box(0);
return v___x_890_;
}
}
else
{
lean_object* v___x_891_; 
lean_dec_ref(v_p_u2082_872_);
lean_dec_ref(v_p_u2081_871_);
lean_dec(v_lhsPrec_870_);
lean_dec(v_prec_869_);
v___x_891_ = lean_box(0);
return v___x_891_;
}
}
}
else
{
lean_object* v___x_892_; 
lean_dec_ref_known(v_name_867_, 2);
lean_dec_ref_known(v_p_866_, 3);
lean_dec_ref_known(v_a_865_, 4);
v___x_892_ = lean_box(0);
return v___x_892_;
}
}
else
{
lean_object* v___x_893_; 
lean_dec_ref_known(v_p_866_, 3);
lean_dec(v_name_867_);
lean_dec_ref_known(v_a_865_, 4);
v___x_893_ = lean_box(0);
return v___x_893_;
}
}
else
{
lean_object* v___x_894_; 
lean_dec_ref(v_p_866_);
lean_dec_ref_known(v_a_865_, 4);
v___x_894_ = lean_box(0);
return v___x_894_;
}
}
else
{
lean_object* v___x_895_; 
lean_dec(v_a_865_);
v___x_895_ = lean_box(0);
return v___x_895_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___boxed(lean_object* v_env_905_, lean_object* v_opts_906_, lean_object* v_kind_907_){
_start:
{
lean_object* v_res_908_; 
v_res_908_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_905_, v_opts_906_, v_kind_907_);
lean_dec(v_kind_907_);
lean_dec_ref(v_opts_906_);
lean_dec_ref(v_env_905_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(lean_object* v_env_909_, lean_object* v_opts_910_, lean_object* v_kind_911_){
_start:
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; 
v___x_912_ = l_Lean_Fmt_infixFmtAttribute;
v___x_913_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_912_, v_env_909_, v_kind_911_);
v___x_914_ = l_List_head_x3f___redArg(v___x_913_);
lean_dec(v___x_913_);
if (lean_obj_tag(v___x_914_) == 0)
{
lean_object* v___x_915_; 
v___x_915_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_909_, v_opts_910_, v_kind_911_);
return v___x_915_;
}
else
{
return v___x_914_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f___boxed(lean_object* v_env_916_, lean_object* v_opts_917_, lean_object* v_kind_918_){
_start:
{
lean_object* v_res_919_; 
v_res_919_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_916_, v_opts_917_, v_kind_918_);
lean_dec(v_kind_918_);
lean_dec_ref(v_opts_917_);
lean_dec_ref(v_env_916_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1(lean_object* v_env_920_, lean_object* v_opts_921_, lean_object* v_kind_922_){
_start:
{
uint8_t v___x_923_; lean_object* v___x_924_; 
v___x_923_ = 1;
v___x_924_ = l_Lean_Environment_evalConst___redArg(v_env_920_, v_opts_921_, v_kind_922_, v___x_923_);
if (lean_obj_tag(v___x_924_) == 0)
{
lean_object* v___x_925_; 
lean_dec_ref_known(v___x_924_, 1);
v___x_925_ = lean_box(0);
return v___x_925_;
}
else
{
lean_object* v_a_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_933_; 
v_a_926_ = lean_ctor_get(v___x_924_, 0);
v_isSharedCheck_933_ = !lean_is_exclusive(v___x_924_);
if (v_isSharedCheck_933_ == 0)
{
v___x_928_ = v___x_924_;
v_isShared_929_ = v_isSharedCheck_933_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_a_926_);
lean_dec(v___x_924_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_933_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_931_; 
if (v_isShared_929_ == 0)
{
v___x_931_ = v___x_928_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v_a_926_);
v___x_931_ = v_reuseFailAlloc_932_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
return v___x_931_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1___boxed(lean_object* v_env_934_, lean_object* v_opts_935_, lean_object* v_kind_936_){
_start:
{
lean_object* v_res_937_; 
v_res_937_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1(v_env_934_, v_opts_935_, v_kind_936_);
lean_dec(v_kind_936_);
lean_dec_ref(v_opts_935_);
lean_dec_ref(v_env_934_);
return v_res_937_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(lean_object* v_env_938_, lean_object* v_opts_939_, lean_object* v_kind_940_){
_start:
{
uint8_t v___x_941_; lean_object* v___x_942_; 
v___x_941_ = 0;
v___x_942_ = l_Lean_Environment_find_x3f(v_env_938_, v_kind_940_, v___x_941_);
if (lean_obj_tag(v___x_942_) == 0)
{
return v___x_941_;
}
else
{
lean_object* v_val_943_; lean_object* v___x_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v_val_943_ = lean_ctor_get(v___x_942_, 0);
lean_inc(v_val_943_);
lean_dec_ref_known(v___x_942_, 1);
v___x_944_ = l_Lean_ConstantInfo_type(v_val_943_);
lean_dec(v_val_943_);
v___x_945_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_946_ = l_Lean_Expr_isConstOf(v___x_944_, v___x_945_);
lean_dec_ref(v___x_944_);
if (v___x_946_ == 0)
{
return v___x_946_;
}
else
{
lean_object* v___x_947_; 
v___x_947_ = l_Lean_Environment_evalConst___redArg(v_env_938_, v_opts_939_, v_kind_940_, v___x_946_);
if (lean_obj_tag(v___x_947_) == 0)
{
lean_dec_ref_known(v___x_947_, 1);
return v___x_941_;
}
else
{
lean_object* v_a_948_; 
v_a_948_ = lean_ctor_get(v___x_947_, 0);
lean_inc(v_a_948_);
lean_dec_ref_known(v___x_947_, 1);
if (lean_obj_tag(v_a_948_) == 3)
{
lean_object* v_p_949_; 
v_p_949_ = lean_ctor_get(v_a_948_, 2);
lean_inc_ref(v_p_949_);
if (lean_obj_tag(v_p_949_) == 2)
{
lean_object* v_name_950_; 
v_name_950_ = lean_ctor_get(v_p_949_, 0);
lean_inc(v_name_950_);
if (lean_obj_tag(v_name_950_) == 1)
{
lean_object* v_pre_951_; 
v_pre_951_ = lean_ctor_get(v_name_950_, 0);
if (lean_obj_tag(v_pre_951_) == 0)
{
lean_object* v_prec_952_; lean_object* v_p_u2081_953_; lean_object* v_p_u2082_954_; lean_object* v_str_955_; lean_object* v___x_956_; uint8_t v___x_957_; 
v_prec_952_ = lean_ctor_get(v_a_948_, 1);
lean_inc(v_prec_952_);
lean_dec_ref_known(v_a_948_, 3);
v_p_u2081_953_ = lean_ctor_get(v_p_949_, 1);
lean_inc_ref(v_p_u2081_953_);
v_p_u2082_954_ = lean_ctor_get(v_p_949_, 2);
lean_inc_ref(v_p_u2082_954_);
lean_dec_ref_known(v_p_949_, 3);
v_str_955_ = lean_ctor_get(v_name_950_, 1);
lean_inc_ref(v_str_955_);
lean_dec_ref_known(v_name_950_, 2);
v___x_956_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2));
v___x_957_ = lean_string_dec_eq(v_str_955_, v___x_956_);
lean_dec_ref(v_str_955_);
if (v___x_957_ == 0)
{
lean_dec_ref(v_p_u2082_954_);
lean_dec_ref(v_p_u2081_953_);
lean_dec(v_prec_952_);
return v___x_957_;
}
else
{
if (lean_obj_tag(v_p_u2081_953_) == 5)
{
lean_dec_ref_known(v_p_u2081_953_, 1);
if (lean_obj_tag(v_p_u2082_954_) == 7)
{
lean_object* v_catName_958_; 
v_catName_958_ = lean_ctor_get(v_p_u2082_954_, 0);
lean_inc(v_catName_958_);
if (lean_obj_tag(v_catName_958_) == 1)
{
lean_object* v_pre_959_; 
v_pre_959_ = lean_ctor_get(v_catName_958_, 0);
if (lean_obj_tag(v_pre_959_) == 0)
{
lean_object* v_rbp_960_; lean_object* v_str_961_; lean_object* v___x_962_; uint8_t v___x_963_; 
v_rbp_960_ = lean_ctor_get(v_p_u2082_954_, 1);
lean_inc(v_rbp_960_);
lean_dec_ref_known(v_p_u2082_954_, 2);
v_str_961_ = lean_ctor_get(v_catName_958_, 1);
lean_inc_ref(v_str_961_);
lean_dec_ref_known(v_catName_958_, 2);
v___x_962_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3));
v___x_963_ = lean_string_dec_eq(v_str_961_, v___x_962_);
lean_dec_ref(v_str_961_);
if (v___x_963_ == 0)
{
lean_dec(v_rbp_960_);
lean_dec(v_prec_952_);
return v___x_963_;
}
else
{
uint8_t v___x_964_; 
v___x_964_ = lean_nat_dec_eq(v_prec_952_, v_rbp_960_);
lean_dec(v_rbp_960_);
lean_dec(v_prec_952_);
return v___x_964_;
}
}
else
{
lean_dec_ref_known(v_catName_958_, 2);
lean_dec_ref_known(v_p_u2082_954_, 2);
lean_dec(v_prec_952_);
return v___x_941_;
}
}
else
{
lean_dec(v_catName_958_);
lean_dec_ref_known(v_p_u2082_954_, 2);
lean_dec(v_prec_952_);
return v___x_941_;
}
}
else
{
lean_dec_ref(v_p_u2082_954_);
lean_dec(v_prec_952_);
return v___x_941_;
}
}
else
{
lean_dec_ref(v_p_u2082_954_);
lean_dec_ref(v_p_u2081_953_);
lean_dec(v_prec_952_);
return v___x_941_;
}
}
}
else
{
lean_dec_ref_known(v_name_950_, 2);
lean_dec_ref_known(v_p_949_, 3);
lean_dec_ref_known(v_a_948_, 3);
return v___x_941_;
}
}
else
{
lean_dec(v_name_950_);
lean_dec_ref_known(v_p_949_, 3);
lean_dec_ref_known(v_a_948_, 3);
return v___x_941_;
}
}
else
{
lean_dec_ref_known(v_a_948_, 3);
lean_dec_ref(v_p_949_);
return v___x_941_;
}
}
else
{
lean_dec(v_a_948_);
return v___x_941_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter___boxed(lean_object* v_env_965_, lean_object* v_opts_966_, lean_object* v_kind_967_){
_start:
{
uint8_t v_res_968_; lean_object* v_r_969_; 
v_res_968_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(v_env_965_, v_opts_966_, v_kind_967_);
lean_dec(v_kind_967_);
lean_dec_ref(v_opts_966_);
lean_dec_ref(v_env_965_);
v_r_969_ = lean_box(v_res_968_);
return v_r_969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1(lean_object* v_env_970_, lean_object* v_opts_971_, lean_object* v_kind_972_){
_start:
{
uint8_t v___x_973_; lean_object* v___x_974_; 
v___x_973_ = 1;
v___x_974_ = l_Lean_Environment_evalConst___redArg(v_env_970_, v_opts_971_, v_kind_972_, v___x_973_);
if (lean_obj_tag(v___x_974_) == 0)
{
lean_object* v___x_975_; 
lean_dec_ref_known(v___x_974_, 1);
v___x_975_ = lean_box(0);
return v___x_975_;
}
else
{
lean_object* v_a_976_; lean_object* v___x_978_; uint8_t v_isShared_979_; uint8_t v_isSharedCheck_983_; 
v_a_976_ = lean_ctor_get(v___x_974_, 0);
v_isSharedCheck_983_ = !lean_is_exclusive(v___x_974_);
if (v_isSharedCheck_983_ == 0)
{
v___x_978_ = v___x_974_;
v_isShared_979_ = v_isSharedCheck_983_;
goto v_resetjp_977_;
}
else
{
lean_inc(v_a_976_);
lean_dec(v___x_974_);
v___x_978_ = lean_box(0);
v_isShared_979_ = v_isSharedCheck_983_;
goto v_resetjp_977_;
}
v_resetjp_977_:
{
lean_object* v___x_981_; 
if (v_isShared_979_ == 0)
{
v___x_981_ = v___x_978_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_982_; 
v_reuseFailAlloc_982_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_982_, 0, v_a_976_);
v___x_981_ = v_reuseFailAlloc_982_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
return v___x_981_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1___boxed(lean_object* v_env_984_, lean_object* v_opts_985_, lean_object* v_kind_986_){
_start:
{
lean_object* v_res_987_; 
v_res_987_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1(v_env_984_, v_opts_985_, v_kind_986_);
lean_dec(v_kind_986_);
lean_dec_ref(v_opts_985_);
lean_dec_ref(v_env_984_);
return v_res_987_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(lean_object* v_env_988_, lean_object* v_opts_989_, lean_object* v_kind_990_){
_start:
{
uint8_t v___x_991_; lean_object* v___x_992_; 
v___x_991_ = 0;
v___x_992_ = l_Lean_Environment_find_x3f(v_env_988_, v_kind_990_, v___x_991_);
if (lean_obj_tag(v___x_992_) == 0)
{
return v___x_991_;
}
else
{
lean_object* v_val_993_; lean_object* v___x_994_; lean_object* v___x_995_; uint8_t v___x_996_; 
v_val_993_ = lean_ctor_get(v___x_992_, 0);
lean_inc(v_val_993_);
lean_dec_ref_known(v___x_992_, 1);
v___x_994_ = l_Lean_ConstantInfo_type(v_val_993_);
lean_dec(v_val_993_);
v___x_995_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8));
v___x_996_ = l_Lean_Expr_isConstOf(v___x_994_, v___x_995_);
lean_dec_ref(v___x_994_);
if (v___x_996_ == 0)
{
return v___x_996_;
}
else
{
lean_object* v___x_997_; 
v___x_997_ = l_Lean_Environment_evalConst___redArg(v_env_988_, v_opts_989_, v_kind_990_, v___x_996_);
if (lean_obj_tag(v___x_997_) == 0)
{
lean_dec_ref_known(v___x_997_, 1);
return v___x_991_;
}
else
{
lean_object* v_a_998_; 
v_a_998_ = lean_ctor_get(v___x_997_, 0);
lean_inc(v_a_998_);
lean_dec_ref_known(v___x_997_, 1);
if (lean_obj_tag(v_a_998_) == 4)
{
lean_object* v_p_999_; 
v_p_999_ = lean_ctor_get(v_a_998_, 3);
if (lean_obj_tag(v_p_999_) == 5)
{
lean_object* v_prec_1000_; lean_object* v_lhsPrec_1001_; uint8_t v___x_1002_; 
v_prec_1000_ = lean_ctor_get(v_a_998_, 1);
lean_inc(v_prec_1000_);
v_lhsPrec_1001_ = lean_ctor_get(v_a_998_, 2);
lean_inc(v_lhsPrec_1001_);
lean_dec_ref_known(v_a_998_, 4);
v___x_1002_ = lean_nat_dec_eq(v_prec_1000_, v_lhsPrec_1001_);
lean_dec(v_lhsPrec_1001_);
lean_dec(v_prec_1000_);
return v___x_1002_;
}
else
{
lean_dec_ref_known(v_a_998_, 4);
return v___x_991_;
}
}
else
{
lean_dec(v_a_998_);
return v___x_991_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter___boxed(lean_object* v_env_1003_, lean_object* v_opts_1004_, lean_object* v_kind_1005_){
_start:
{
uint8_t v_res_1006_; lean_object* v_r_1007_; 
v_res_1006_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(v_env_1003_, v_opts_1004_, v_kind_1005_);
lean_dec(v_kind_1005_);
lean_dec_ref(v_opts_1004_);
lean_dec_ref(v_env_1003_);
v_r_1007_ = lean_box(v_res_1006_);
return v_r_1007_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(lean_object* v_a_1134_, lean_object* v_as_1135_, size_t v_i_1136_, size_t v_stop_1137_){
_start:
{
uint8_t v___x_1138_; 
v___x_1138_ = lean_usize_dec_eq(v_i_1136_, v_stop_1137_);
if (v___x_1138_ == 0)
{
lean_object* v___x_1139_; uint8_t v___x_1140_; 
v___x_1139_ = lean_array_uget_borrowed(v_as_1135_, v_i_1136_);
v___x_1140_ = lean_name_eq(v_a_1134_, v___x_1139_);
if (v___x_1140_ == 0)
{
size_t v___x_1141_; size_t v___x_1142_; 
v___x_1141_ = ((size_t)1ULL);
v___x_1142_ = lean_usize_add(v_i_1136_, v___x_1141_);
v_i_1136_ = v___x_1142_;
goto _start;
}
else
{
return v___x_1140_;
}
}
else
{
uint8_t v___x_1144_; 
v___x_1144_ = 0;
return v___x_1144_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0___boxed(lean_object* v_a_1145_, lean_object* v_as_1146_, lean_object* v_i_1147_, lean_object* v_stop_1148_){
_start:
{
size_t v_i_boxed_1149_; size_t v_stop_boxed_1150_; uint8_t v_res_1151_; lean_object* v_r_1152_; 
v_i_boxed_1149_ = lean_unbox_usize(v_i_1147_);
lean_dec(v_i_1147_);
v_stop_boxed_1150_ = lean_unbox_usize(v_stop_1148_);
lean_dec(v_stop_1148_);
v_res_1151_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(v_a_1145_, v_as_1146_, v_i_boxed_1149_, v_stop_boxed_1150_);
lean_dec_ref(v_as_1146_);
lean_dec(v_a_1145_);
v_r_1152_ = lean_box(v_res_1151_);
return v_r_1152_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(lean_object* v_as_1153_, lean_object* v_a_1154_){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; uint8_t v___x_1157_; 
v___x_1155_ = lean_unsigned_to_nat(0u);
v___x_1156_ = lean_array_get_size(v_as_1153_);
v___x_1157_ = lean_nat_dec_lt(v___x_1155_, v___x_1156_);
if (v___x_1157_ == 0)
{
return v___x_1157_;
}
else
{
size_t v___x_1158_; size_t v___x_1159_; uint8_t v___x_1160_; 
v___x_1158_ = ((size_t)0ULL);
v___x_1159_ = lean_usize_of_nat(v___x_1156_);
v___x_1160_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(v_a_1154_, v_as_1153_, v___x_1158_, v___x_1159_);
return v___x_1160_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0___boxed(lean_object* v_as_1161_, lean_object* v_a_1162_){
_start:
{
uint8_t v_res_1163_; lean_object* v_r_1164_; 
v_res_1163_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v_as_1161_, v_a_1162_);
lean_dec(v_a_1162_);
lean_dec_ref(v_as_1161_);
v_r_1164_ = lean_box(v_res_1163_);
return v_r_1164_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(lean_object* v_x_1170_){
_start:
{
switch(lean_obj_tag(v_x_1170_))
{
case 5:
{
uint8_t v___x_1171_; 
v___x_1171_ = 1;
return v___x_1171_;
}
case 6:
{
uint8_t v___x_1172_; 
v___x_1172_ = 1;
return v___x_1172_;
}
case 12:
{
uint8_t v___x_1173_; 
v___x_1173_ = 1;
return v___x_1173_;
}
case 0:
{
lean_object* v_name_1174_; lean_object* v___x_1175_; uint8_t v___x_1176_; 
v_name_1174_ = lean_ctor_get(v_x_1170_, 0);
v___x_1175_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases));
v___x_1176_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v___x_1175_, v_name_1174_);
return v___x_1176_;
}
case 1:
{
lean_object* v_name_1177_; lean_object* v_p_1178_; lean_object* v___x_1179_; uint8_t v___x_1180_; 
v_name_1177_ = lean_ctor_get(v_x_1170_, 0);
v_p_1178_ = lean_ctor_get(v_x_1170_, 1);
v___x_1179_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases));
v___x_1180_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v___x_1179_, v_name_1177_);
if (v___x_1180_ == 0)
{
return v___x_1180_;
}
else
{
v_x_1170_ = v_p_1178_;
goto _start;
}
}
case 2:
{
lean_object* v_name_1182_; lean_object* v_p_u2081_1183_; lean_object* v_p_u2082_1184_; lean_object* v___x_1188_; uint8_t v___x_1189_; 
v_name_1182_ = lean_ctor_get(v_x_1170_, 0);
v_p_u2081_1183_ = lean_ctor_get(v_x_1170_, 1);
v_p_u2082_1184_ = lean_ctor_get(v_x_1170_, 2);
v___x_1188_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__0));
v___x_1189_ = lean_name_eq(v_name_1182_, v___x_1188_);
if (v___x_1189_ == 0)
{
lean_object* v___x_1190_; uint8_t v___x_1191_; 
v___x_1190_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__2));
v___x_1191_ = lean_name_eq(v_name_1182_, v___x_1190_);
if (v___x_1191_ == 0)
{
return v___x_1191_;
}
else
{
goto v___jp_1185_;
}
}
else
{
goto v___jp_1185_;
}
v___jp_1185_:
{
uint8_t v___x_1186_; 
v___x_1186_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_p_u2081_1183_);
if (v___x_1186_ == 0)
{
return v___x_1186_;
}
else
{
v_x_1170_ = v_p_u2082_1184_;
goto _start;
}
}
}
case 3:
{
lean_object* v_p_1192_; 
v_p_1192_ = lean_ctor_get(v_x_1170_, 2);
v_x_1170_ = v_p_1192_;
goto _start;
}
case 9:
{
lean_object* v_p_1194_; 
v_p_1194_ = lean_ctor_get(v_x_1170_, 2);
v_x_1170_ = v_p_1194_;
goto _start;
}
default: 
{
uint8_t v___x_1196_; 
v___x_1196_ = 0;
return v___x_1196_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___boxed(lean_object* v_x_1197_){
_start:
{
uint8_t v_res_1198_; lean_object* v_r_1199_; 
v_res_1198_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_x_1197_);
lean_dec_ref(v_x_1197_);
v_r_1199_ = lean_box(v_res_1198_);
return v_r_1199_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1(lean_object* v_env_1200_, lean_object* v_opts_1201_, lean_object* v_kind_1202_){
_start:
{
uint8_t v___x_1203_; lean_object* v___x_1204_; 
v___x_1203_ = 1;
v___x_1204_ = l_Lean_Environment_evalConst___redArg(v_env_1200_, v_opts_1201_, v_kind_1202_, v___x_1203_);
if (lean_obj_tag(v___x_1204_) == 0)
{
lean_object* v___x_1205_; 
lean_dec_ref_known(v___x_1204_, 1);
v___x_1205_ = lean_box(0);
return v___x_1205_;
}
else
{
lean_object* v_a_1206_; lean_object* v___x_1208_; uint8_t v_isShared_1209_; uint8_t v_isSharedCheck_1213_; 
v_a_1206_ = lean_ctor_get(v___x_1204_, 0);
v_isSharedCheck_1213_ = !lean_is_exclusive(v___x_1204_);
if (v_isSharedCheck_1213_ == 0)
{
v___x_1208_ = v___x_1204_;
v_isShared_1209_ = v_isSharedCheck_1213_;
goto v_resetjp_1207_;
}
else
{
lean_inc(v_a_1206_);
lean_dec(v___x_1204_);
v___x_1208_ = lean_box(0);
v_isShared_1209_ = v_isSharedCheck_1213_;
goto v_resetjp_1207_;
}
v_resetjp_1207_:
{
lean_object* v___x_1211_; 
if (v_isShared_1209_ == 0)
{
v___x_1211_ = v___x_1208_;
goto v_reusejp_1210_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v_a_1206_);
v___x_1211_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1210_;
}
v_reusejp_1210_:
{
return v___x_1211_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1___boxed(lean_object* v_env_1214_, lean_object* v_opts_1215_, lean_object* v_kind_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1(v_env_1214_, v_opts_1215_, v_kind_1216_);
lean_dec(v_kind_1216_);
lean_dec_ref(v_opts_1215_);
lean_dec_ref(v_env_1214_);
return v_res_1217_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(lean_object* v_env_1218_, lean_object* v_opts_1219_, lean_object* v_kind_1220_){
_start:
{
uint8_t v___x_1221_; lean_object* v___x_1222_; 
v___x_1221_ = 0;
v___x_1222_ = l_Lean_Environment_find_x3f(v_env_1218_, v_kind_1220_, v___x_1221_);
if (lean_obj_tag(v___x_1222_) == 0)
{
return v___x_1221_;
}
else
{
lean_object* v_val_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; uint8_t v___x_1226_; 
v_val_1223_ = lean_ctor_get(v___x_1222_, 0);
lean_inc(v_val_1223_);
lean_dec_ref_known(v___x_1222_, 1);
v___x_1224_ = l_Lean_ConstantInfo_type(v_val_1223_);
lean_dec(v_val_1223_);
v___x_1225_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_1226_ = l_Lean_Expr_isConstOf(v___x_1224_, v___x_1225_);
lean_dec_ref(v___x_1224_);
if (v___x_1226_ == 0)
{
return v___x_1226_;
}
else
{
lean_object* v___x_1227_; 
v___x_1227_ = l_Lean_Environment_evalConst___redArg(v_env_1218_, v_opts_1219_, v_kind_1220_, v___x_1226_);
if (lean_obj_tag(v___x_1227_) == 0)
{
lean_dec_ref_known(v___x_1227_, 1);
return v___x_1221_;
}
else
{
lean_object* v_a_1228_; 
v_a_1228_ = lean_ctor_get(v___x_1227_, 0);
lean_inc(v_a_1228_);
lean_dec_ref_known(v___x_1227_, 1);
if (lean_obj_tag(v_a_1228_) == 4)
{
lean_dec_ref_known(v_a_1228_, 4);
return v___x_1221_;
}
else
{
uint8_t v___x_1229_; 
v___x_1229_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_a_1228_);
lean_dec(v_a_1228_);
return v___x_1229_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter___boxed(lean_object* v_env_1230_, lean_object* v_opts_1231_, lean_object* v_kind_1232_){
_start:
{
uint8_t v_res_1233_; lean_object* v_r_1234_; 
v_res_1233_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(v_env_1230_, v_opts_1231_, v_kind_1232_);
lean_dec(v_kind_1232_);
lean_dec_ref(v_opts_1231_);
lean_dec_ref(v_env_1230_);
v_r_1234_ = lean_box(v_res_1233_);
return v_r_1234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getConditionalFormatter_x3f(lean_object* v_env_1235_, lean_object* v_kind_1236_){
_start:
{
lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; 
v___x_1237_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_1238_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_1237_, v_env_1235_, v_kind_1236_);
v___x_1239_ = l_List_head_x3f___redArg(v___x_1238_);
lean_dec(v___x_1238_);
return v___x_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getConditionalFormatter_x3f___boxed(lean_object* v_env_1240_, lean_object* v_kind_1241_){
_start:
{
lean_object* v_res_1242_; 
v_res_1242_ = l_Lean_Fmt_getConditionalFormatter_x3f(v_env_1240_, v_kind_1241_);
lean_dec(v_kind_1241_);
lean_dec_ref(v_env_1240_);
return v_res_1242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getQuantifierFormatter_x3f(lean_object* v_env_1243_, lean_object* v_kind_1244_){
_start:
{
lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
v___x_1245_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_1246_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_1245_, v_env_1243_, v_kind_1244_);
v___x_1247_ = l_List_head_x3f___redArg(v___x_1246_);
lean_dec(v___x_1246_);
return v___x_1247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getQuantifierFormatter_x3f___boxed(lean_object* v_env_1248_, lean_object* v_kind_1249_){
_start:
{
lean_object* v_res_1250_; 
v_res_1250_ = l_Lean_Fmt_getQuantifierFormatter_x3f(v_env_1248_, v_kind_1249_);
lean_dec(v_kind_1249_);
lean_dec_ref(v_env_1248_);
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1(lean_object* v_msg_1265_){
_start:
{
lean_object* v___f_1266_; lean_object* v___f_1267_; lean_object* v___f_1268_; lean_object* v___f_1269_; lean_object* v___f_1270_; lean_object* v___f_1271_; lean_object* v___f_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___f_1266_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__0));
v___f_1267_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__1));
v___f_1268_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__2));
v___f_1269_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__3));
v___f_1270_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__4));
v___f_1271_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__5));
v___f_1272_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__6));
v___x_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1273_, 0, v___f_1266_);
lean_ctor_set(v___x_1273_, 1, v___f_1267_);
v___x_1274_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
lean_ctor_set(v___x_1274_, 1, v___f_1268_);
lean_ctor_set(v___x_1274_, 2, v___f_1269_);
lean_ctor_set(v___x_1274_, 3, v___f_1270_);
lean_ctor_set(v___x_1274_, 4, v___f_1271_);
v___x_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1275_, 0, v___x_1274_);
lean_ctor_set(v___x_1275_, 1, v___f_1272_);
v___x_1276_ = ((lean_object*)(l_Lean_Fmt_instInhabitedQuantifierChain_default));
v___x_1277_ = l_instInhabitedOfMonad___redArg(v___x_1275_, v___x_1276_);
v___x_1278_ = lean_panic_fn_borrowed(v___x_1277_, v_msg_1265_);
lean_dec(v___x_1277_);
return v___x_1278_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(lean_object* v_env_1279_, lean_object* v_a_1280_){
_start:
{
lean_object* v_snd_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1344_; 
v_snd_1281_ = lean_ctor_get(v_a_1280_, 1);
v_isSharedCheck_1344_ = !lean_is_exclusive(v_a_1280_);
if (v_isSharedCheck_1344_ == 0)
{
lean_object* v_unused_1345_; 
v_unused_1345_ = lean_ctor_get(v_a_1280_, 0);
lean_dec(v_unused_1345_);
v___x_1283_ = v_a_1280_;
v_isShared_1284_ = v_isSharedCheck_1344_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_snd_1281_);
lean_dec(v_a_1280_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1344_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v_snd_1285_; lean_object* v_fst_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1343_; 
v_snd_1285_ = lean_ctor_get(v_snd_1281_, 1);
v_fst_1286_ = lean_ctor_get(v_snd_1281_, 0);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_snd_1281_);
if (v_isSharedCheck_1343_ == 0)
{
v___x_1288_ = v_snd_1281_;
v_isShared_1289_ = v_isSharedCheck_1343_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_snd_1285_);
lean_inc(v_fst_1286_);
lean_dec(v_snd_1281_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1343_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
if (lean_obj_tag(v_fst_1286_) == 1)
{
lean_object* v_fst_1290_; lean_object* v_snd_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1325_; 
v_fst_1290_ = lean_ctor_get(v_snd_1285_, 0);
v_snd_1291_ = lean_ctor_get(v_snd_1285_, 1);
v_isSharedCheck_1325_ = !lean_is_exclusive(v_snd_1285_);
if (v_isSharedCheck_1325_ == 0)
{
v___x_1293_ = v_snd_1285_;
v_isShared_1294_ = v_isSharedCheck_1325_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_snd_1291_);
lean_inc(v_fst_1290_);
lean_dec(v_snd_1285_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1325_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
lean_object* v_val_1295_; lean_object* v___x_1296_; 
v_val_1295_ = lean_ctor_get(v_fst_1286_, 0);
lean_inc(v_val_1295_);
lean_inc(v_fst_1290_);
v___x_1296_ = lean_apply_1(v_val_1295_, v_fst_1290_);
if (lean_obj_tag(v___x_1296_) == 1)
{
lean_object* v_val_1297_; lean_object* v_toQuantifierHeadComponents_1298_; lean_object* v_body_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1305_; 
lean_dec(v_fst_1290_);
lean_dec_ref_known(v_fst_1286_, 1);
v_val_1297_ = lean_ctor_get(v___x_1296_, 0);
lean_inc(v_val_1297_);
lean_dec_ref_known(v___x_1296_, 1);
v_toQuantifierHeadComponents_1298_ = lean_ctor_get(v_val_1297_, 0);
lean_inc_ref(v_toQuantifierHeadComponents_1298_);
v_body_1299_ = lean_ctor_get(v_val_1297_, 1);
lean_inc_n(v_body_1299_, 2);
lean_dec(v_val_1297_);
v___x_1300_ = lean_box(0);
v___x_1301_ = lean_array_push(v_snd_1291_, v_toQuantifierHeadComponents_1298_);
v___x_1302_ = l_Lean_Syntax_getKind(v_body_1299_);
v___x_1303_ = l_Lean_Fmt_getQuantifierFormatter_x3f(v_env_1279_, v___x_1302_);
lean_dec(v___x_1302_);
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 1, v___x_1301_);
lean_ctor_set(v___x_1293_, 0, v_body_1299_);
v___x_1305_ = v___x_1293_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v_body_1299_);
lean_ctor_set(v_reuseFailAlloc_1313_, 1, v___x_1301_);
v___x_1305_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
lean_object* v___x_1307_; 
if (v_isShared_1289_ == 0)
{
lean_ctor_set(v___x_1288_, 1, v___x_1305_);
lean_ctor_set(v___x_1288_, 0, v___x_1303_);
v___x_1307_ = v___x_1288_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v___x_1303_);
lean_ctor_set(v_reuseFailAlloc_1312_, 1, v___x_1305_);
v___x_1307_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
lean_object* v___x_1309_; 
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 1, v___x_1307_);
lean_ctor_set(v___x_1283_, 0, v___x_1300_);
v___x_1309_ = v___x_1283_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v___x_1300_);
lean_ctor_set(v_reuseFailAlloc_1311_, 1, v___x_1307_);
v___x_1309_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
v_a_1280_ = v___x_1309_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1317_; 
lean_dec(v___x_1296_);
lean_inc(v_fst_1290_);
lean_inc(v_snd_1291_);
v___x_1314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1314_, 0, v_snd_1291_);
lean_ctor_set(v___x_1314_, 1, v_fst_1290_);
v___x_1315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1315_, 0, v___x_1314_);
if (v_isShared_1294_ == 0)
{
v___x_1317_ = v___x_1293_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v_fst_1290_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v_snd_1291_);
v___x_1317_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
lean_object* v___x_1319_; 
if (v_isShared_1289_ == 0)
{
lean_ctor_set(v___x_1288_, 1, v___x_1317_);
v___x_1319_ = v___x_1288_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_fst_1286_);
lean_ctor_set(v_reuseFailAlloc_1323_, 1, v___x_1317_);
v___x_1319_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
lean_object* v___x_1321_; 
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 1, v___x_1319_);
lean_ctor_set(v___x_1283_, 0, v___x_1315_);
v___x_1321_ = v___x_1283_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v___x_1315_);
lean_ctor_set(v_reuseFailAlloc_1322_, 1, v___x_1319_);
v___x_1321_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
return v___x_1321_;
}
}
}
}
}
}
else
{
lean_object* v_fst_1326_; lean_object* v_snd_1327_; lean_object* v___x_1329_; uint8_t v_isShared_1330_; uint8_t v_isSharedCheck_1342_; 
v_fst_1326_ = lean_ctor_get(v_snd_1285_, 0);
v_snd_1327_ = lean_ctor_get(v_snd_1285_, 1);
v_isSharedCheck_1342_ = !lean_is_exclusive(v_snd_1285_);
if (v_isSharedCheck_1342_ == 0)
{
v___x_1329_ = v_snd_1285_;
v_isShared_1330_ = v_isSharedCheck_1342_;
goto v_resetjp_1328_;
}
else
{
lean_inc(v_snd_1327_);
lean_inc(v_fst_1326_);
lean_dec(v_snd_1285_);
v___x_1329_ = lean_box(0);
v_isShared_1330_ = v_isSharedCheck_1342_;
goto v_resetjp_1328_;
}
v_resetjp_1328_:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1334_; 
lean_inc(v_fst_1326_);
lean_inc(v_snd_1327_);
v___x_1331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1331_, 0, v_snd_1327_);
lean_ctor_set(v___x_1331_, 1, v_fst_1326_);
v___x_1332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1331_);
if (v_isShared_1330_ == 0)
{
v___x_1334_ = v___x_1329_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_fst_1326_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v_snd_1327_);
v___x_1334_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
lean_object* v___x_1336_; 
if (v_isShared_1289_ == 0)
{
lean_ctor_set(v___x_1288_, 1, v___x_1334_);
v___x_1336_ = v___x_1288_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v_fst_1286_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v___x_1334_);
v___x_1336_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
lean_object* v___x_1338_; 
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 1, v___x_1336_);
lean_ctor_set(v___x_1283_, 0, v___x_1332_);
v___x_1338_ = v___x_1283_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1332_);
lean_ctor_set(v_reuseFailAlloc_1339_, 1, v___x_1336_);
v___x_1338_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
return v___x_1338_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg___boxed(lean_object* v_env_1346_, lean_object* v_a_1347_){
_start:
{
lean_object* v_res_1348_; 
v_res_1348_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1346_, v_a_1347_);
lean_dec_ref(v_env_1346_);
return v_res_1348_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3(void){
_start:
{
lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1353_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__2));
v___x_1354_ = lean_unsigned_to_nat(2u);
v___x_1355_ = lean_unsigned_to_nat(248u);
v___x_1356_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__1));
v___x_1357_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_1358_ = l_mkPanicMessageWithDecl(v___x_1357_, v___x_1356_, v___x_1355_, v___x_1354_, v___x_1353_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(lean_object* v_env_1359_, lean_object* v_deconstructQuantifier_x3f_1360_, lean_object* v_stx_1361_){
_start:
{
lean_object* v_deconstructQuantifier_x3f_1362_; lean_object* v_quantifiers_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v_fst_1369_; 
v_deconstructQuantifier_x3f_1362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_deconstructQuantifier_x3f_1362_, 0, v_deconstructQuantifier_x3f_1360_);
v_quantifiers_1363_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__0));
v___x_1364_ = lean_box(0);
v___x_1365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1365_, 0, v_stx_1361_);
lean_ctor_set(v___x_1365_, 1, v_quantifiers_1363_);
v___x_1366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1366_, 0, v_deconstructQuantifier_x3f_1362_);
lean_ctor_set(v___x_1366_, 1, v___x_1365_);
v___x_1367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1367_, 0, v___x_1364_);
lean_ctor_set(v___x_1367_, 1, v___x_1366_);
v___x_1368_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1359_, v___x_1367_);
v_fst_1369_ = lean_ctor_get(v___x_1368_, 0);
lean_inc(v_fst_1369_);
lean_dec_ref(v___x_1368_);
if (lean_obj_tag(v_fst_1369_) == 0)
{
lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___x_1370_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3);
v___x_1371_ = l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1(v___x_1370_);
return v___x_1371_;
}
else
{
lean_object* v_val_1372_; 
v_val_1372_ = lean_ctor_get(v_fst_1369_, 0);
lean_inc(v_val_1372_);
lean_dec_ref_known(v_fst_1369_, 1);
return v_val_1372_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___boxed(lean_object* v_env_1373_, lean_object* v_deconstructQuantifier_x3f_1374_, lean_object* v_stx_1375_){
_start:
{
lean_object* v_res_1376_; 
v_res_1376_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(v_env_1373_, v_deconstructQuantifier_x3f_1374_, v_stx_1375_);
lean_dec_ref(v_env_1373_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0(lean_object* v_env_1377_, lean_object* v_inst_1378_, lean_object* v_a_1379_){
_start:
{
lean_object* v___x_1380_; 
v___x_1380_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1377_, v_a_1379_);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___boxed(lean_object* v_env_1381_, lean_object* v_inst_1382_, lean_object* v_a_1383_){
_start:
{
lean_object* v_res_1384_; 
v_res_1384_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0(v_env_1381_, v_inst_1382_, v_a_1383_);
lean_dec_ref(v_env_1381_);
return v_res_1384_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(lean_object* v_x_1385_, lean_object* v_x_1386_){
_start:
{
if (lean_obj_tag(v_x_1385_) == 0)
{
if (lean_obj_tag(v_x_1386_) == 0)
{
uint8_t v___x_1387_; 
v___x_1387_ = 1;
return v___x_1387_;
}
else
{
uint8_t v___x_1388_; 
v___x_1388_ = 0;
return v___x_1388_;
}
}
else
{
if (lean_obj_tag(v_x_1386_) == 0)
{
uint8_t v___x_1389_; 
v___x_1389_ = 0;
return v___x_1389_;
}
else
{
lean_object* v_val_1390_; lean_object* v_val_1391_; uint8_t v___x_1392_; 
v_val_1390_ = lean_ctor_get(v_x_1385_, 0);
v_val_1391_ = lean_ctor_get(v_x_1386_, 0);
v___x_1392_ = l_Lean_Fmt_instBEqInfixOperationPrecs_beq(v_val_1390_, v_val_1391_);
return v___x_1392_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1___boxed(lean_object* v_x_1393_, lean_object* v_x_1394_){
_start:
{
uint8_t v_res_1395_; lean_object* v_r_1396_; 
v_res_1395_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(v_x_1393_, v_x_1394_);
lean_dec(v_x_1394_);
lean_dec(v_x_1393_);
v_r_1396_ = lean_box(v_res_1395_);
return v_r_1396_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(lean_object* v_a_1397_, lean_object* v_x_1398_){
_start:
{
if (lean_obj_tag(v_x_1398_) == 0)
{
uint8_t v___x_1399_; 
v___x_1399_ = 0;
return v___x_1399_;
}
else
{
lean_object* v_key_1400_; lean_object* v_tail_1401_; uint8_t v___x_1402_; 
v_key_1400_ = lean_ctor_get(v_x_1398_, 0);
v_tail_1401_ = lean_ctor_get(v_x_1398_, 2);
v___x_1402_ = lean_name_eq(v_key_1400_, v_a_1397_);
if (v___x_1402_ == 0)
{
v_x_1398_ = v_tail_1401_;
goto _start;
}
else
{
return v___x_1402_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg___boxed(lean_object* v_a_1404_, lean_object* v_x_1405_){
_start:
{
uint8_t v_res_1406_; lean_object* v_r_1407_; 
v_res_1406_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1404_, v_x_1405_);
lean_dec(v_x_1405_);
lean_dec(v_a_1404_);
v_r_1407_ = lean_box(v_res_1406_);
return v_r_1407_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(lean_object* v_m_1408_, lean_object* v_a_1409_){
_start:
{
lean_object* v_buckets_1410_; lean_object* v___x_1411_; uint64_t v___y_1413_; 
v_buckets_1410_ = lean_ctor_get(v_m_1408_, 1);
v___x_1411_ = lean_array_get_size(v_buckets_1410_);
if (lean_obj_tag(v_a_1409_) == 0)
{
uint64_t v___x_1427_; 
v___x_1427_ = 1723ULL;
v___y_1413_ = v___x_1427_;
goto v___jp_1412_;
}
else
{
uint64_t v_hash_1428_; 
v_hash_1428_ = lean_ctor_get_uint64(v_a_1409_, sizeof(void*)*2);
v___y_1413_ = v_hash_1428_;
goto v___jp_1412_;
}
v___jp_1412_:
{
uint64_t v___x_1414_; uint64_t v___x_1415_; uint64_t v_fold_1416_; uint64_t v___x_1417_; uint64_t v___x_1418_; uint64_t v___x_1419_; size_t v___x_1420_; size_t v___x_1421_; size_t v___x_1422_; size_t v___x_1423_; size_t v___x_1424_; lean_object* v___x_1425_; uint8_t v___x_1426_; 
v___x_1414_ = 32ULL;
v___x_1415_ = lean_uint64_shift_right(v___y_1413_, v___x_1414_);
v_fold_1416_ = lean_uint64_xor(v___y_1413_, v___x_1415_);
v___x_1417_ = 16ULL;
v___x_1418_ = lean_uint64_shift_right(v_fold_1416_, v___x_1417_);
v___x_1419_ = lean_uint64_xor(v_fold_1416_, v___x_1418_);
v___x_1420_ = lean_uint64_to_usize(v___x_1419_);
v___x_1421_ = lean_usize_of_nat(v___x_1411_);
v___x_1422_ = ((size_t)1ULL);
v___x_1423_ = lean_usize_sub(v___x_1421_, v___x_1422_);
v___x_1424_ = lean_usize_land(v___x_1420_, v___x_1423_);
v___x_1425_ = lean_array_uget_borrowed(v_buckets_1410_, v___x_1424_);
v___x_1426_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1409_, v___x_1425_);
return v___x_1426_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg___boxed(lean_object* v_m_1429_, lean_object* v_a_1430_){
_start:
{
uint8_t v_res_1431_; lean_object* v_r_1432_; 
v_res_1431_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_m_1429_, v_a_1430_);
lean_dec(v_a_1430_);
lean_dec_ref(v_m_1429_);
v_r_1432_ = lean_box(v_res_1431_);
return v_r_1432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(lean_object* v_env_1433_, lean_object* v_opts_1434_, lean_object* v_op_1435_, lean_object* v_stx_1436_){
_start:
{
lean_object* v___x_1453_; lean_object* v___x_1454_; uint8_t v___x_1455_; 
v___x_1453_ = l_Lean_Syntax_getNumArgs(v_stx_1436_);
v___x_1454_ = lean_unsigned_to_nat(3u);
v___x_1455_ = lean_nat_dec_eq(v___x_1453_, v___x_1454_);
lean_dec(v___x_1453_);
if (v___x_1455_ == 0)
{
lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1456_ = lean_unsigned_to_nat(1u);
v___x_1457_ = lean_mk_empty_array_with_capacity(v___x_1456_);
v___x_1458_ = lean_array_push(v___x_1457_, v_stx_1436_);
return v___x_1458_;
}
else
{
lean_object* v_precs_x3f_1459_; lean_object* v_extendedChainKinds_1460_; lean_object* v___x_1461_; 
v_precs_x3f_1459_ = lean_ctor_get(v_op_1435_, 0);
v_extendedChainKinds_1460_ = lean_ctor_get(v_op_1435_, 1);
lean_inc(v_stx_1436_);
v___x_1461_ = l_Lean_Syntax_getKind(v_stx_1436_);
if (lean_obj_tag(v_precs_x3f_1459_) == 0)
{
goto v___jp_1462_;
}
else
{
lean_object* v_op_x27_x3f_1467_; 
v_op_x27_x3f_1467_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_1433_, v_opts_1434_, v___x_1461_);
if (lean_obj_tag(v_op_x27_x3f_1467_) == 0)
{
goto v___jp_1462_;
}
else
{
lean_object* v_val_1468_; lean_object* v_precs_x3f_1469_; uint8_t v___x_1470_; 
v_val_1468_ = lean_ctor_get(v_op_x27_x3f_1467_, 0);
lean_inc(v_val_1468_);
lean_dec_ref_known(v_op_x27_x3f_1467_, 1);
v_precs_x3f_1469_ = lean_ctor_get(v_val_1468_, 0);
lean_inc(v_precs_x3f_1469_);
lean_dec(v_val_1468_);
v___x_1470_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(v_precs_x3f_1469_, v_precs_x3f_1459_);
lean_dec(v_precs_x3f_1469_);
if (v___x_1470_ == 0)
{
goto v___jp_1462_;
}
else
{
lean_dec(v___x_1461_);
goto v___jp_1437_;
}
}
}
v___jp_1462_:
{
uint8_t v___x_1463_; 
v___x_1463_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_extendedChainKinds_1460_, v___x_1461_);
lean_dec(v___x_1461_);
if (v___x_1463_ == 0)
{
lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; 
v___x_1464_ = lean_unsigned_to_nat(1u);
v___x_1465_ = lean_mk_empty_array_with_capacity(v___x_1464_);
v___x_1466_ = lean_array_push(v___x_1465_, v_stx_1436_);
return v___x_1466_;
}
else
{
goto v___jp_1437_;
}
}
}
v___jp_1437_:
{
lean_object* v___x_1438_; lean_object* v_op_1439_; uint8_t v___x_1440_; 
v___x_1438_ = lean_unsigned_to_nat(1u);
v_op_1439_ = l_Lean_Syntax_getArg(v_stx_1436_, v___x_1438_);
v___x_1440_ = l_Lean_Syntax_isAtom(v_op_1439_);
if (v___x_1440_ == 0)
{
lean_object* v___x_1441_; lean_object* v___x_1442_; 
lean_dec(v_op_1439_);
v___x_1441_ = lean_mk_empty_array_with_capacity(v___x_1438_);
v___x_1442_ = lean_array_push(v___x_1441_, v_stx_1436_);
return v___x_1442_;
}
else
{
lean_object* v___x_1443_; lean_object* v_left_1444_; lean_object* v___x_1445_; lean_object* v_right_1446_; lean_object* v_leftChain_1447_; lean_object* v_rightChain_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1443_ = lean_unsigned_to_nat(0u);
v_left_1444_ = l_Lean_Syntax_getArg(v_stx_1436_, v___x_1443_);
v___x_1445_ = lean_unsigned_to_nat(2u);
v_right_1446_ = l_Lean_Syntax_getArg(v_stx_1436_, v___x_1445_);
lean_dec(v_stx_1436_);
v_leftChain_1447_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1433_, v_opts_1434_, v_op_1435_, v_left_1444_);
v_rightChain_1448_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1433_, v_opts_1434_, v_op_1435_, v_right_1446_);
v___x_1449_ = lean_mk_empty_array_with_capacity(v___x_1438_);
v___x_1450_ = lean_array_push(v___x_1449_, v_op_1439_);
v___x_1451_ = l_Array_append___redArg(v_leftChain_1447_, v___x_1450_);
lean_dec_ref(v___x_1450_);
v___x_1452_ = l_Array_append___redArg(v___x_1451_, v_rightChain_1448_);
lean_dec_ref(v_rightChain_1448_);
return v___x_1452_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain___boxed(lean_object* v_env_1471_, lean_object* v_opts_1472_, lean_object* v_op_1473_, lean_object* v_stx_1474_){
_start:
{
lean_object* v_res_1475_; 
v_res_1475_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1471_, v_opts_1472_, v_op_1473_, v_stx_1474_);
lean_dec_ref(v_op_1473_);
lean_dec_ref(v_opts_1472_);
lean_dec_ref(v_env_1471_);
return v_res_1475_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0(lean_object* v_00_u03b2_1476_, lean_object* v_m_1477_, lean_object* v_a_1478_){
_start:
{
uint8_t v___x_1479_; 
v___x_1479_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_m_1477_, v_a_1478_);
return v___x_1479_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___boxed(lean_object* v_00_u03b2_1480_, lean_object* v_m_1481_, lean_object* v_a_1482_){
_start:
{
uint8_t v_res_1483_; lean_object* v_r_1484_; 
v_res_1483_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0(v_00_u03b2_1480_, v_m_1481_, v_a_1482_);
lean_dec(v_a_1482_);
lean_dec_ref(v_m_1481_);
v_r_1484_ = lean_box(v_res_1483_);
return v_r_1484_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0(lean_object* v_00_u03b2_1485_, lean_object* v_a_1486_, lean_object* v_x_1487_){
_start:
{
uint8_t v___x_1488_; 
v___x_1488_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1486_, v_x_1487_);
return v___x_1488_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1489_, lean_object* v_a_1490_, lean_object* v_x_1491_){
_start:
{
uint8_t v_res_1492_; lean_object* v_r_1493_; 
v_res_1492_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0(v_00_u03b2_1489_, v_a_1490_, v_x_1491_);
lean_dec(v_x_1491_);
lean_dec(v_a_1490_);
v_r_1493_ = lean_box(v_res_1492_);
return v_r_1493_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(lean_object* v___x_1494_, lean_object* v___x_1495_, lean_object* v___x_1496_, lean_object* v_a_1497_, lean_object* v_b_1498_){
_start:
{
lean_object* v_it_1500_; lean_object* v_startInclusive_1501_; lean_object* v_endExclusive_1502_; 
if (lean_obj_tag(v_a_1497_) == 0)
{
lean_object* v_currPos_1508_; lean_object* v_searcher_1509_; lean_object* v___x_1511_; uint8_t v_isShared_1512_; uint8_t v_isSharedCheck_1615_; 
v_currPos_1508_ = lean_ctor_get(v_a_1497_, 0);
v_searcher_1509_ = lean_ctor_get(v_a_1497_, 1);
v_isSharedCheck_1615_ = !lean_is_exclusive(v_a_1497_);
if (v_isSharedCheck_1615_ == 0)
{
v___x_1511_ = v_a_1497_;
v_isShared_1512_ = v_isSharedCheck_1615_;
goto v_resetjp_1510_;
}
else
{
lean_inc(v_searcher_1509_);
lean_inc(v_currPos_1508_);
lean_dec(v_a_1497_);
v___x_1511_ = lean_box(0);
v_isShared_1512_ = v_isSharedCheck_1615_;
goto v_resetjp_1510_;
}
v_resetjp_1510_:
{
lean_object* v_it_1514_; lean_object* v_it_1520_; lean_object* v_startPos_1521_; lean_object* v_endPos_1522_; 
switch(lean_obj_tag(v_searcher_1509_))
{
case 0:
{
lean_object* v_pos_1535_; lean_object* v___x_1537_; uint8_t v_isShared_1538_; uint8_t v_isSharedCheck_1547_; 
lean_del_object(v___x_1511_);
v_pos_1535_ = lean_ctor_get(v_searcher_1509_, 0);
v_isSharedCheck_1547_ = !lean_is_exclusive(v_searcher_1509_);
if (v_isSharedCheck_1547_ == 0)
{
v___x_1537_ = v_searcher_1509_;
v_isShared_1538_ = v_isSharedCheck_1547_;
goto v_resetjp_1536_;
}
else
{
lean_inc(v_pos_1535_);
lean_dec(v_searcher_1509_);
v___x_1537_ = lean_box(0);
v_isShared_1538_ = v_isSharedCheck_1547_;
goto v_resetjp_1536_;
}
v_resetjp_1536_:
{
lean_object* v_startInclusive_1539_; lean_object* v_endExclusive_1540_; lean_object* v___x_1541_; uint8_t v_decide_1542_; 
v_startInclusive_1539_ = lean_ctor_get(v___x_1495_, 1);
v_endExclusive_1540_ = lean_ctor_get(v___x_1495_, 2);
v___x_1541_ = lean_nat_sub(v_endExclusive_1540_, v_startInclusive_1539_);
v_decide_1542_ = lean_nat_dec_eq(v_pos_1535_, v___x_1541_);
lean_dec(v___x_1541_);
if (v_decide_1542_ == 0)
{
lean_object* v___x_1544_; 
lean_inc(v_pos_1535_);
if (v_isShared_1538_ == 0)
{
lean_ctor_set_tag(v___x_1537_, 1);
v___x_1544_ = v___x_1537_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_pos_1535_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
lean_inc(v_pos_1535_);
v_it_1520_ = v___x_1544_;
v_startPos_1521_ = v_pos_1535_;
v_endPos_1522_ = v_pos_1535_;
goto v___jp_1519_;
}
}
else
{
lean_object* v___x_1546_; 
lean_del_object(v___x_1537_);
v___x_1546_ = lean_box(3);
lean_inc(v_pos_1535_);
v_it_1520_ = v___x_1546_;
v_startPos_1521_ = v_pos_1535_;
v_endPos_1522_ = v_pos_1535_;
goto v___jp_1519_;
}
}
}
case 1:
{
lean_object* v_pos_1548_; lean_object* v___x_1550_; uint8_t v_isShared_1551_; uint8_t v_isSharedCheck_1556_; 
v_pos_1548_ = lean_ctor_get(v_searcher_1509_, 0);
v_isSharedCheck_1556_ = !lean_is_exclusive(v_searcher_1509_);
if (v_isSharedCheck_1556_ == 0)
{
v___x_1550_ = v_searcher_1509_;
v_isShared_1551_ = v_isSharedCheck_1556_;
goto v_resetjp_1549_;
}
else
{
lean_inc(v_pos_1548_);
lean_dec(v_searcher_1509_);
v___x_1550_ = lean_box(0);
v_isShared_1551_ = v_isSharedCheck_1556_;
goto v_resetjp_1549_;
}
v_resetjp_1549_:
{
lean_object* v___x_1552_; lean_object* v___x_1554_; 
v___x_1552_ = lean_string_utf8_next_fast(v___x_1494_, v_pos_1548_);
lean_dec(v_pos_1548_);
if (v_isShared_1551_ == 0)
{
lean_ctor_set_tag(v___x_1550_, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1552_);
v___x_1554_ = v___x_1550_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1552_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
v_it_1514_ = v___x_1554_;
goto v___jp_1513_;
}
}
}
case 2:
{
lean_object* v_needle_1557_; lean_object* v_table_1558_; lean_object* v_stackPos_1559_; lean_object* v_needlePos_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1614_; 
v_needle_1557_ = lean_ctor_get(v_searcher_1509_, 0);
v_table_1558_ = lean_ctor_get(v_searcher_1509_, 1);
v_stackPos_1559_ = lean_ctor_get(v_searcher_1509_, 2);
v_needlePos_1560_ = lean_ctor_get(v_searcher_1509_, 3);
v_isSharedCheck_1614_ = !lean_is_exclusive(v_searcher_1509_);
if (v_isSharedCheck_1614_ == 0)
{
v___x_1562_ = v_searcher_1509_;
v_isShared_1563_ = v_isSharedCheck_1614_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_needlePos_1560_);
lean_inc(v_stackPos_1559_);
lean_inc(v_table_1558_);
lean_inc(v_needle_1557_);
lean_dec(v_searcher_1509_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1614_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v_str_1564_; lean_object* v_startInclusive_1565_; lean_object* v_endExclusive_1566_; lean_object* v_basePos_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; uint8_t v___x_1570_; 
v_str_1564_ = lean_ctor_get(v_needle_1557_, 0);
v_startInclusive_1565_ = lean_ctor_get(v_needle_1557_, 1);
v_endExclusive_1566_ = lean_ctor_get(v_needle_1557_, 2);
v_basePos_1567_ = lean_nat_sub(v_stackPos_1559_, v_needlePos_1560_);
v___x_1568_ = lean_nat_sub(v_endExclusive_1566_, v_startInclusive_1565_);
v___x_1569_ = lean_nat_add(v_basePos_1567_, v___x_1568_);
v___x_1570_ = lean_nat_dec_le(v___x_1569_, v___x_1496_);
lean_dec(v___x_1569_);
if (v___x_1570_ == 0)
{
lean_object* v___x_1571_; lean_object* v___x_1572_; uint8_t v___x_1573_; 
lean_dec(v___x_1568_);
lean_del_object(v___x_1562_);
lean_dec(v_needlePos_1560_);
lean_dec(v_stackPos_1559_);
lean_dec_ref(v_table_1558_);
lean_dec_ref(v_needle_1557_);
v___x_1571_ = lean_unsigned_to_nat(1u);
v___x_1572_ = lean_nat_add(v_basePos_1567_, v___x_1571_);
lean_dec(v_basePos_1567_);
v___x_1573_ = lean_nat_dec_le(v___x_1572_, v___x_1496_);
lean_dec(v___x_1572_);
if (v___x_1573_ == 0)
{
lean_del_object(v___x_1511_);
goto v___jp_1533_;
}
else
{
lean_object* v___x_1574_; 
v___x_1574_ = lean_box(3);
v_it_1514_ = v___x_1574_;
goto v___jp_1513_;
}
}
else
{
uint8_t v_stackByte_1575_; lean_object* v___x_1576_; uint8_t v_patByte_1577_; uint8_t v___x_1578_; 
lean_dec(v_basePos_1567_);
lean_inc(v_stackPos_1559_);
v_stackByte_1575_ = lean_string_get_byte_fast(v___x_1494_, v_stackPos_1559_);
v___x_1576_ = lean_nat_add(v_startInclusive_1565_, v_needlePos_1560_);
v_patByte_1577_ = lean_string_get_byte_fast(v_str_1564_, v___x_1576_);
v___x_1578_ = lean_uint8_dec_eq(v_stackByte_1575_, v_patByte_1577_);
if (v___x_1578_ == 0)
{
lean_object* v___x_1579_; uint8_t v_decide_1580_; 
lean_dec(v___x_1568_);
v___x_1579_ = lean_unsigned_to_nat(0u);
v_decide_1580_ = lean_nat_dec_eq(v_needlePos_1560_, v___x_1579_);
if (v_decide_1580_ == 0)
{
lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v_newNeedlePos_1583_; uint8_t v___x_1584_; 
v___x_1581_ = lean_unsigned_to_nat(1u);
v___x_1582_ = lean_nat_sub(v_needlePos_1560_, v___x_1581_);
lean_dec(v_needlePos_1560_);
v_newNeedlePos_1583_ = lean_array_fget_borrowed(v_table_1558_, v___x_1582_);
lean_dec(v___x_1582_);
v___x_1584_ = lean_nat_dec_eq(v_newNeedlePos_1583_, v___x_1579_);
if (v___x_1584_ == 0)
{
lean_object* v___x_1586_; 
lean_inc(v_newNeedlePos_1583_);
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 3, v_newNeedlePos_1583_);
v___x_1586_ = v___x_1562_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_needle_1557_);
lean_ctor_set(v_reuseFailAlloc_1587_, 1, v_table_1558_);
lean_ctor_set(v_reuseFailAlloc_1587_, 2, v_stackPos_1559_);
lean_ctor_set(v_reuseFailAlloc_1587_, 3, v_newNeedlePos_1583_);
v___x_1586_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
v_it_1514_ = v___x_1586_;
goto v___jp_1513_;
}
}
else
{
lean_object* v_nextStackPos_1588_; lean_object* v___x_1590_; 
v_nextStackPos_1588_ = l_String_Slice_posGE___redArg(v___x_1495_, v_stackPos_1559_);
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 3, v___x_1579_);
lean_ctor_set(v___x_1562_, 2, v_nextStackPos_1588_);
v___x_1590_ = v___x_1562_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v_needle_1557_);
lean_ctor_set(v_reuseFailAlloc_1591_, 1, v_table_1558_);
lean_ctor_set(v_reuseFailAlloc_1591_, 2, v_nextStackPos_1588_);
lean_ctor_set(v_reuseFailAlloc_1591_, 3, v___x_1579_);
v___x_1590_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
v_it_1514_ = v___x_1590_;
goto v___jp_1513_;
}
}
}
else
{
lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v_nextStackPos_1594_; lean_object* v___x_1596_; 
lean_dec(v_needlePos_1560_);
v___x_1592_ = lean_unsigned_to_nat(1u);
v___x_1593_ = lean_nat_add(v_stackPos_1559_, v___x_1592_);
lean_dec(v_stackPos_1559_);
v_nextStackPos_1594_ = l_String_Slice_posGE___redArg(v___x_1495_, v___x_1593_);
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 3, v___x_1579_);
lean_ctor_set(v___x_1562_, 2, v_nextStackPos_1594_);
v___x_1596_ = v___x_1562_;
goto v_reusejp_1595_;
}
else
{
lean_object* v_reuseFailAlloc_1597_; 
v_reuseFailAlloc_1597_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1597_, 0, v_needle_1557_);
lean_ctor_set(v_reuseFailAlloc_1597_, 1, v_table_1558_);
lean_ctor_set(v_reuseFailAlloc_1597_, 2, v_nextStackPos_1594_);
lean_ctor_set(v_reuseFailAlloc_1597_, 3, v___x_1579_);
v___x_1596_ = v_reuseFailAlloc_1597_;
goto v_reusejp_1595_;
}
v_reusejp_1595_:
{
v_it_1514_ = v___x_1596_;
goto v___jp_1513_;
}
}
}
else
{
lean_object* v___x_1598_; lean_object* v_nextStackPos_1599_; lean_object* v_nextNeedlePos_1600_; uint8_t v_decide_1601_; 
lean_del_object(v___x_1511_);
v___x_1598_ = lean_unsigned_to_nat(1u);
v_nextStackPos_1599_ = lean_nat_add(v_stackPos_1559_, v___x_1598_);
lean_dec(v_stackPos_1559_);
v_nextNeedlePos_1600_ = lean_nat_add(v_needlePos_1560_, v___x_1598_);
lean_dec(v_needlePos_1560_);
v_decide_1601_ = lean_nat_dec_eq(v_nextNeedlePos_1600_, v___x_1568_);
lean_dec(v___x_1568_);
if (v_decide_1601_ == 0)
{
lean_object* v___x_1603_; 
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 3, v_nextNeedlePos_1600_);
lean_ctor_set(v___x_1562_, 2, v_nextStackPos_1599_);
v___x_1603_ = v___x_1562_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v_needle_1557_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v_table_1558_);
lean_ctor_set(v_reuseFailAlloc_1606_, 2, v_nextStackPos_1599_);
lean_ctor_set(v_reuseFailAlloc_1606_, 3, v_nextNeedlePos_1600_);
v___x_1603_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
lean_object* v___x_1604_; 
v___x_1604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1604_, 0, v_currPos_1508_);
lean_ctor_set(v___x_1604_, 1, v___x_1603_);
v_a_1497_ = v___x_1604_;
goto _start;
}
}
else
{
lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1612_; 
v___x_1607_ = lean_nat_sub(v_nextStackPos_1599_, v_nextNeedlePos_1600_);
lean_dec(v_nextNeedlePos_1600_);
v___x_1608_ = l_String_Slice_pos_x21(v___x_1495_, v___x_1607_);
lean_dec(v___x_1607_);
v___x_1609_ = l_String_Slice_pos_x21(v___x_1495_, v_nextStackPos_1599_);
v___x_1610_ = lean_unsigned_to_nat(0u);
if (v_isShared_1563_ == 0)
{
lean_ctor_set(v___x_1562_, 3, v___x_1610_);
lean_ctor_set(v___x_1562_, 2, v_nextStackPos_1599_);
v___x_1612_ = v___x_1562_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1613_; 
v_reuseFailAlloc_1613_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1613_, 0, v_needle_1557_);
lean_ctor_set(v_reuseFailAlloc_1613_, 1, v_table_1558_);
lean_ctor_set(v_reuseFailAlloc_1613_, 2, v_nextStackPos_1599_);
lean_ctor_set(v_reuseFailAlloc_1613_, 3, v___x_1610_);
v___x_1612_ = v_reuseFailAlloc_1613_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
v_it_1520_ = v___x_1612_;
v_startPos_1521_ = v___x_1608_;
v_endPos_1522_ = v___x_1609_;
goto v___jp_1519_;
}
}
}
}
}
}
default: 
{
lean_del_object(v___x_1511_);
goto v___jp_1533_;
}
}
v___jp_1513_:
{
lean_object* v___x_1516_; 
if (v_isShared_1512_ == 0)
{
lean_ctor_set(v___x_1511_, 1, v_it_1514_);
v___x_1516_ = v___x_1511_;
goto v_reusejp_1515_;
}
else
{
lean_object* v_reuseFailAlloc_1518_; 
v_reuseFailAlloc_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1518_, 0, v_currPos_1508_);
lean_ctor_set(v_reuseFailAlloc_1518_, 1, v_it_1514_);
v___x_1516_ = v_reuseFailAlloc_1518_;
goto v_reusejp_1515_;
}
v_reusejp_1515_:
{
v_a_1497_ = v___x_1516_;
goto _start;
}
}
v___jp_1519_:
{
lean_object* v_slice_1523_; lean_object* v_startInclusive_1524_; lean_object* v_endExclusive_1525_; lean_object* v___x_1527_; uint8_t v_isShared_1528_; uint8_t v_isSharedCheck_1532_; 
v_slice_1523_ = l_String_Slice_subslice_x21(v___x_1495_, v_currPos_1508_, v_startPos_1521_);
v_startInclusive_1524_ = lean_ctor_get(v_slice_1523_, 0);
v_endExclusive_1525_ = lean_ctor_get(v_slice_1523_, 1);
v_isSharedCheck_1532_ = !lean_is_exclusive(v_slice_1523_);
if (v_isSharedCheck_1532_ == 0)
{
v___x_1527_ = v_slice_1523_;
v_isShared_1528_ = v_isSharedCheck_1532_;
goto v_resetjp_1526_;
}
else
{
lean_inc(v_endExclusive_1525_);
lean_inc(v_startInclusive_1524_);
lean_dec(v_slice_1523_);
v___x_1527_ = lean_box(0);
v_isShared_1528_ = v_isSharedCheck_1532_;
goto v_resetjp_1526_;
}
v_resetjp_1526_:
{
lean_object* v_nextIt_1530_; 
if (v_isShared_1528_ == 0)
{
lean_ctor_set(v___x_1527_, 1, v_it_1520_);
lean_ctor_set(v___x_1527_, 0, v_endPos_1522_);
v_nextIt_1530_ = v___x_1527_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1531_; 
v_reuseFailAlloc_1531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1531_, 0, v_endPos_1522_);
lean_ctor_set(v_reuseFailAlloc_1531_, 1, v_it_1520_);
v_nextIt_1530_ = v_reuseFailAlloc_1531_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
v_it_1500_ = v_nextIt_1530_;
v_startInclusive_1501_ = v_startInclusive_1524_;
v_endExclusive_1502_ = v_endExclusive_1525_;
goto v___jp_1499_;
}
}
}
v___jp_1533_:
{
lean_object* v___x_1534_; 
v___x_1534_ = lean_box(1);
lean_inc(v___x_1496_);
v_it_1500_ = v___x_1534_;
v_startInclusive_1501_ = v_currPos_1508_;
v_endExclusive_1502_ = v___x_1496_;
goto v___jp_1499_;
}
}
}
else
{
lean_dec(v___x_1496_);
lean_dec_ref(v___x_1494_);
return v_b_1498_;
}
v___jp_1499_:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; 
lean_inc_ref(v___x_1494_);
v___x_1503_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1503_, 0, v___x_1494_);
lean_ctor_set(v___x_1503_, 1, v_startInclusive_1501_);
lean_ctor_set(v___x_1503_, 2, v_endExclusive_1502_);
v___x_1504_ = l_String_Slice_toString(v___x_1503_);
lean_dec_ref_known(v___x_1503_, 3);
v___x_1505_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_1504_);
v___x_1506_ = lean_array_push(v_b_1498_, v___x_1505_);
v_a_1497_ = v_it_1500_;
v_b_1498_ = v___x_1506_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg___boxed(lean_object* v___x_1616_, lean_object* v___x_1617_, lean_object* v___x_1618_, lean_object* v_a_1619_, lean_object* v_b_1620_){
_start:
{
lean_object* v_res_1621_; 
v_res_1621_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1616_, v___x_1617_, v___x_1618_, v_a_1619_, v_b_1620_);
lean_dec_ref(v___x_1617_);
return v_res_1621_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtRawAsInSource___closed__3(void){
_start:
{
lean_object* v___x_1626_; 
v___x_1626_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v___x_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawAsInSource(uint8_t v_isFallback_1628_, lean_object* v_stx_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_){
_start:
{
uint8_t v___x_1632_; lean_object* v___x_1633_; 
v___x_1632_ = 0;
v___x_1633_ = l_Lean_Syntax_getPos_x3f(v_stx_1629_, v___x_1632_);
if (lean_obj_tag(v___x_1633_) == 1)
{
lean_object* v_val_1634_; lean_object* v___x_1635_; 
v_val_1634_ = lean_ctor_get(v___x_1633_, 0);
lean_inc(v_val_1634_);
lean_dec_ref_known(v___x_1633_, 1);
v___x_1635_ = l_Lean_Syntax_getTailPos_x3f(v_stx_1629_, v___x_1632_);
if (lean_obj_tag(v___x_1635_) == 1)
{
lean_object* v_text_1636_; lean_object* v_val_1637_; lean_object* v___x_1639_; uint8_t v_isShared_1640_; uint8_t v_isSharedCheck_1687_; 
v_text_1636_ = lean_ctor_get(v_a_1630_, 1);
v_val_1637_ = lean_ctor_get(v___x_1635_, 0);
v_isSharedCheck_1687_ = !lean_is_exclusive(v___x_1635_);
if (v_isSharedCheck_1687_ == 0)
{
v___x_1639_ = v___x_1635_;
v_isShared_1640_ = v_isSharedCheck_1687_;
goto v_resetjp_1638_;
}
else
{
lean_inc(v_val_1637_);
lean_dec(v___x_1635_);
v___x_1639_ = lean_box(0);
v_isShared_1640_ = v_isSharedCheck_1687_;
goto v_resetjp_1638_;
}
v_resetjp_1638_:
{
lean_object* v_source_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
v_source_1641_ = lean_ctor_get(v_text_1636_, 0);
v___x_1642_ = lean_unsigned_to_nat(0u);
v___x_1643_ = lean_string_utf8_byte_size(v_source_1641_);
lean_inc_ref(v_source_1641_);
v___x_1644_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1644_, 0, v_source_1641_);
lean_ctor_set(v___x_1644_, 1, v___x_1642_);
lean_ctor_set(v___x_1644_, 2, v___x_1643_);
v___x_1645_ = l_String_Slice_pos_x3f(v___x_1644_, v_val_1634_);
if (lean_obj_tag(v___x_1645_) == 0)
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1650_; 
lean_dec_ref_known(v___x_1644_, 3);
lean_dec(v_val_1637_);
v___x_1646_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__0));
v___x_1647_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__1));
v___x_1648_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1648_, 0, v_stx_1629_);
lean_ctor_set(v___x_1648_, 1, v___x_1646_);
lean_ctor_set(v___x_1648_, 2, v___x_1647_);
if (v_isShared_1640_ == 0)
{
lean_ctor_set_tag(v___x_1639_, 2);
lean_ctor_set(v___x_1639_, 0, v___x_1648_);
v___x_1650_ = v___x_1639_;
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
lean_ctor_set(v___x_1651_, 1, v_a_1631_);
return v___x_1651_;
}
}
else
{
lean_object* v_val_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1686_; 
lean_del_object(v___x_1639_);
v_val_1653_ = lean_ctor_get(v___x_1645_, 0);
v_isSharedCheck_1686_ = !lean_is_exclusive(v___x_1645_);
if (v_isSharedCheck_1686_ == 0)
{
v___x_1655_ = v___x_1645_;
v_isShared_1656_ = v_isSharedCheck_1686_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_val_1653_);
lean_dec(v___x_1645_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1686_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1657_; 
v___x_1657_ = l_String_Slice_pos_x3f(v___x_1644_, v_val_1637_);
lean_dec_ref_known(v___x_1644_, 3);
if (lean_obj_tag(v___x_1657_) == 0)
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1662_; 
lean_dec(v_val_1653_);
v___x_1658_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__0));
v___x_1659_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__1));
v___x_1660_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1660_, 0, v_stx_1629_);
lean_ctor_set(v___x_1660_, 1, v___x_1658_);
lean_ctor_set(v___x_1660_, 2, v___x_1659_);
if (v_isShared_1656_ == 0)
{
lean_ctor_set_tag(v___x_1655_, 2);
lean_ctor_set(v___x_1655_, 0, v___x_1660_);
v___x_1662_ = v___x_1655_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v___x_1660_);
v___x_1662_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
lean_object* v___x_1663_; 
v___x_1663_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1663_, 0, v___x_1662_);
lean_ctor_set(v___x_1663_, 1, v_a_1631_);
return v___x_1663_;
}
}
else
{
lean_object* v_val_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; 
lean_del_object(v___x_1655_);
v_val_1665_ = lean_ctor_get(v___x_1657_, 0);
lean_inc(v_val_1665_);
lean_dec_ref_known(v___x_1657_, 1);
v___x_1666_ = lean_string_utf8_extract_fast(v_source_1641_, v_val_1653_, v_val_1665_);
lean_dec(v_val_1665_);
lean_dec(v_val_1653_);
v___x_1667_ = lean_string_utf8_byte_size(v___x_1666_);
lean_inc_ref(v___x_1666_);
v___x_1668_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1666_);
lean_ctor_set(v___x_1668_, 1, v___x_1642_);
lean_ctor_set(v___x_1668_, 2, v___x_1667_);
v___x_1669_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_1670_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v___x_1671_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1666_, v___x_1668_, v___x_1667_, v___x_1669_, v___x_1670_);
lean_dec_ref_known(v___x_1668_, 3);
v___x_1672_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1673_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1672_, v___x_1671_);
v___x_1674_ = l_Lean_Fmt_Doc_unindented___override___redArg(v___x_1632_, v___x_1673_);
v___x_1675_ = l_Lean_Fmt_TaggedDoc_taggedNode___redArg(v___x_1674_, v_stx_1629_, v_a_1631_);
lean_dec(v_stx_1629_);
if (lean_obj_tag(v___x_1675_) == 0)
{
if (v_isFallback_1628_ == 0)
{
return v___x_1675_;
}
else
{
lean_object* v_a_1676_; lean_object* v_a_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1685_; 
v_a_1676_ = lean_ctor_get(v___x_1675_, 0);
v_a_1677_ = lean_ctor_get(v___x_1675_, 1);
v_isSharedCheck_1685_ = !lean_is_exclusive(v___x_1675_);
if (v_isSharedCheck_1685_ == 0)
{
v___x_1679_ = v___x_1675_;
v_isShared_1680_ = v_isSharedCheck_1685_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_a_1677_);
lean_inc(v_a_1676_);
lean_dec(v___x_1675_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1685_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v___x_1681_; lean_object* v___x_1683_; 
v___x_1681_ = l_Lean_Fmt_TaggedDoc_mkRawFallback(v_a_1676_);
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 0, v___x_1681_);
v___x_1683_ = v___x_1679_;
goto v_reusejp_1682_;
}
else
{
lean_object* v_reuseFailAlloc_1684_; 
v_reuseFailAlloc_1684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1684_, 0, v___x_1681_);
lean_ctor_set(v_reuseFailAlloc_1684_, 1, v_a_1677_);
v___x_1683_ = v_reuseFailAlloc_1684_;
goto v_reusejp_1682_;
}
v_reusejp_1682_:
{
return v___x_1683_;
}
}
}
}
else
{
return v___x_1675_;
}
}
}
}
}
}
else
{
lean_object* v___x_1688_; lean_object* v___x_1689_; 
lean_dec(v___x_1635_);
lean_dec(v_val_1634_);
v___x_1688_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_1689_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_1688_, v_stx_1629_, v_a_1631_);
lean_dec(v_stx_1629_);
return v___x_1689_;
}
}
else
{
lean_object* v___x_1690_; lean_object* v___x_1691_; 
lean_dec(v___x_1633_);
v___x_1690_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_1691_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_1690_, v_stx_1629_, v_a_1631_);
lean_dec(v_stx_1629_);
return v___x_1691_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawAsInSource___boxed(lean_object* v_isFallback_1692_, lean_object* v_stx_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_){
_start:
{
uint8_t v_isFallback_boxed_1696_; lean_object* v_res_1697_; 
v_isFallback_boxed_1696_ = lean_unbox(v_isFallback_1692_);
v_res_1697_ = l_Lean_Fmt_fmtRawAsInSource(v_isFallback_boxed_1696_, v_stx_1693_, v_a_1694_, v_a_1695_);
lean_dec_ref(v_a_1694_);
return v_res_1697_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0(lean_object* v___x_1698_, lean_object* v___x_1699_, lean_object* v___x_1700_, lean_object* v_inst_1701_, lean_object* v_R_1702_, lean_object* v_a_1703_, lean_object* v_b_1704_){
_start:
{
lean_object* v___x_1705_; 
v___x_1705_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1698_, v___x_1699_, v___x_1700_, v_a_1703_, v_b_1704_);
return v___x_1705_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___boxed(lean_object* v___x_1706_, lean_object* v___x_1707_, lean_object* v___x_1708_, lean_object* v_inst_1709_, lean_object* v_R_1710_, lean_object* v_a_1711_, lean_object* v_b_1712_){
_start:
{
lean_object* v_res_1713_; 
v_res_1713_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0(v___x_1706_, v___x_1707_, v___x_1708_, v_inst_1709_, v_R_1710_, v_a_1711_, v_b_1712_);
lean_dec_ref(v___x_1707_);
return v_res_1713_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(lean_object* v_token_1714_){
_start:
{
lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v_lines_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; uint8_t v___x_1723_; 
v___x_1715_ = lean_unsigned_to_nat(0u);
v___x_1716_ = lean_string_utf8_byte_size(v_token_1714_);
lean_inc_ref(v_token_1714_);
v___x_1717_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1717_, 0, v_token_1714_);
lean_ctor_set(v___x_1717_, 1, v___x_1715_);
lean_ctor_set(v___x_1717_, 2, v___x_1716_);
v___x_1718_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_1719_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v_lines_1720_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v_token_1714_, v___x_1717_, v___x_1716_, v___x_1718_, v___x_1719_);
lean_dec_ref_known(v___x_1717_, 3);
v___x_1721_ = lean_array_get_size(v_lines_1720_);
v___x_1722_ = lean_unsigned_to_nat(1u);
v___x_1723_ = lean_nat_dec_eq(v___x_1721_, v___x_1722_);
if (v___x_1723_ == 0)
{
lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; 
v___x_1724_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1725_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1724_, v_lines_1720_);
v___x_1726_ = l_Lean_Fmt_Doc_unindented___override___redArg(v___x_1723_, v___x_1725_);
return v___x_1726_;
}
else
{
lean_object* v___x_1727_; lean_object* v___x_1728_; 
v___x_1727_ = lean_box(0);
v___x_1728_ = lean_array_get(v___x_1727_, v_lines_1720_, v___x_1715_);
lean_dec_ref(v_lines_1720_);
return v___x_1728_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(size_t v_sz_1729_, size_t v_i_1730_, lean_object* v_bs_1731_){
_start:
{
uint8_t v___x_1732_; 
v___x_1732_ = lean_usize_dec_lt(v_i_1730_, v_sz_1729_);
if (v___x_1732_ == 0)
{
return v_bs_1731_;
}
else
{
lean_object* v_v_1733_; lean_object* v___x_1734_; lean_object* v_bs_x27_1735_; lean_object* v___x_1736_; size_t v___x_1737_; size_t v___x_1738_; lean_object* v___x_1739_; 
v_v_1733_ = lean_array_uget(v_bs_1731_, v_i_1730_);
v___x_1734_ = lean_unsigned_to_nat(0u);
v_bs_x27_1735_ = lean_array_uset(v_bs_1731_, v_i_1730_, v___x_1734_);
v___x_1736_ = l_Lean_Fmt_Doc_text___override___redArg(v_v_1733_);
v___x_1737_ = ((size_t)1ULL);
v___x_1738_ = lean_usize_add(v_i_1730_, v___x_1737_);
v___x_1739_ = lean_array_uset(v_bs_x27_1735_, v_i_1730_, v___x_1736_);
v_i_1730_ = v___x_1738_;
v_bs_1731_ = v___x_1739_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2___boxed(lean_object* v_sz_1741_, lean_object* v_i_1742_, lean_object* v_bs_1743_){
_start:
{
size_t v_sz_boxed_1744_; size_t v_i_boxed_1745_; lean_object* v_res_1746_; 
v_sz_boxed_1744_ = lean_unbox_usize(v_sz_1741_);
lean_dec(v_sz_1741_);
v_i_boxed_1745_ = lean_unbox_usize(v_i_1742_);
lean_dec(v_i_1742_);
v_res_1746_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_boxed_1744_, v_i_boxed_1745_, v_bs_1743_);
return v_res_1746_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(lean_object* v_ctx_1747_, size_t v_sz_1748_, size_t v_i_1749_, lean_object* v_bs_1750_){
_start:
{
uint8_t v___x_1751_; 
v___x_1751_ = lean_usize_dec_lt(v_i_1749_, v_sz_1748_);
if (v___x_1751_ == 0)
{
lean_dec_ref(v_ctx_1747_);
return v_bs_1750_;
}
else
{
lean_object* v_v_1752_; lean_object* v_str_1753_; lean_object* v_startPos_1754_; lean_object* v_stopPos_1755_; lean_object* v_anchorColumnPos_1756_; lean_object* v___x_1757_; lean_object* v_bs_x27_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; size_t v___x_1761_; size_t v___x_1762_; lean_object* v___x_1763_; 
v_v_1752_ = lean_array_uget_borrowed(v_bs_1750_, v_i_1749_);
v_str_1753_ = lean_ctor_get(v_v_1752_, 0);
lean_inc_ref(v_str_1753_);
v_startPos_1754_ = lean_ctor_get(v_v_1752_, 1);
lean_inc(v_startPos_1754_);
v_stopPos_1755_ = lean_ctor_get(v_v_1752_, 2);
lean_inc(v_stopPos_1755_);
v_anchorColumnPos_1756_ = lean_ctor_get(v_ctx_1747_, 0);
v___x_1757_ = lean_unsigned_to_nat(0u);
v_bs_x27_1758_ = lean_array_uset(v_bs_1750_, v_i_1749_, v___x_1757_);
v___x_1759_ = lean_string_utf8_extract(v_str_1753_, v_startPos_1754_, v_stopPos_1755_);
lean_dec(v_stopPos_1755_);
lean_dec(v_startPos_1754_);
lean_dec_ref(v_str_1753_);
lean_inc(v_anchorColumnPos_1756_);
v___x_1760_ = l___private_Lean_Fmt_FmtM_Basic_0__String_deindent(v___x_1759_, v_anchorColumnPos_1756_);
v___x_1761_ = ((size_t)1ULL);
v___x_1762_ = lean_usize_add(v_i_1749_, v___x_1761_);
v___x_1763_ = lean_array_uset(v_bs_x27_1758_, v_i_1749_, v___x_1760_);
v_i_1749_ = v___x_1762_;
v_bs_1750_ = v___x_1763_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1___boxed(lean_object* v_ctx_1765_, lean_object* v_sz_1766_, lean_object* v_i_1767_, lean_object* v_bs_1768_){
_start:
{
size_t v_sz_boxed_1769_; size_t v_i_boxed_1770_; lean_object* v_res_1771_; 
v_sz_boxed_1769_ = lean_unbox_usize(v_sz_1766_);
lean_dec(v_sz_1766_);
v_i_boxed_1770_ = lean_unbox_usize(v_i_1767_);
lean_dec(v_i_1767_);
v_res_1771_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1765_, v_sz_boxed_1769_, v_i_boxed_1770_, v_bs_1768_);
return v_res_1771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(lean_object* v_a_1772_, lean_object* v_b_1773_){
_start:
{
lean_object* v_array_1774_; lean_object* v_start_1775_; lean_object* v_stop_1776_; lean_object* v___x_1778_; uint8_t v_isShared_1779_; uint8_t v_isSharedCheck_1789_; 
v_array_1774_ = lean_ctor_get(v_a_1772_, 0);
v_start_1775_ = lean_ctor_get(v_a_1772_, 1);
v_stop_1776_ = lean_ctor_get(v_a_1772_, 2);
v_isSharedCheck_1789_ = !lean_is_exclusive(v_a_1772_);
if (v_isSharedCheck_1789_ == 0)
{
v___x_1778_ = v_a_1772_;
v_isShared_1779_ = v_isSharedCheck_1789_;
goto v_resetjp_1777_;
}
else
{
lean_inc(v_stop_1776_);
lean_inc(v_start_1775_);
lean_inc(v_array_1774_);
lean_dec(v_a_1772_);
v___x_1778_ = lean_box(0);
v_isShared_1779_ = v_isSharedCheck_1789_;
goto v_resetjp_1777_;
}
v_resetjp_1777_:
{
uint8_t v___x_1780_; 
v___x_1780_ = lean_nat_dec_lt(v_start_1775_, v_stop_1776_);
if (v___x_1780_ == 0)
{
lean_del_object(v___x_1778_);
lean_dec(v_stop_1776_);
lean_dec(v_start_1775_);
lean_dec_ref(v_array_1774_);
return v_b_1773_;
}
else
{
lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1784_; 
v___x_1781_ = lean_unsigned_to_nat(1u);
v___x_1782_ = lean_nat_add(v_start_1775_, v___x_1781_);
lean_inc_ref(v_array_1774_);
if (v_isShared_1779_ == 0)
{
lean_ctor_set(v___x_1778_, 1, v___x_1782_);
v___x_1784_ = v___x_1778_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v_array_1774_);
lean_ctor_set(v_reuseFailAlloc_1788_, 1, v___x_1782_);
lean_ctor_set(v_reuseFailAlloc_1788_, 2, v_stop_1776_);
v___x_1784_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
lean_object* v___x_1785_; lean_object* v___x_1786_; 
v___x_1785_ = lean_array_fget(v_array_1774_, v_start_1775_);
lean_dec(v_start_1775_);
lean_dec_ref(v_array_1774_);
v___x_1786_ = lean_array_push(v_b_1773_, v___x_1785_);
v_a_1772_ = v___x_1784_;
v_b_1773_ = v___x_1786_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg(lean_object* v_ctx_1794_, lean_object* v_trailing_1795_, lean_object* v_a_1796_){
_start:
{
lean_object* v_lastTokenTailPos_1797_; lean_object* v_startPos_1798_; uint8_t v___x_1799_; 
v_lastTokenTailPos_1797_ = lean_ctor_get(v_ctx_1794_, 2);
v_startPos_1798_ = lean_ctor_get(v_trailing_1795_, 1);
v___x_1799_ = lean_nat_dec_le(v_lastTokenTailPos_1797_, v_startPos_1798_);
if (v___x_1799_ == 0)
{
lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v_lines_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v_str_1806_; lean_object* v_startPos_1807_; lean_object* v_stopPos_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; size_t v_sz_1817_; size_t v___x_1818_; lean_object* v___x_1819_; lean_object* v_newLines_1820_; size_t v_sz_1821_; lean_object* v_formatted_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; 
v___x_1800_ = l_instInhabitedRaw__1;
v___x_1801_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
lean_inc_ref(v_trailing_1795_);
v___x_1802_ = l_Substring_Raw_splitOn(v_trailing_1795_, v___x_1801_);
v_lines_1803_ = lean_array_mk(v___x_1802_);
v___x_1804_ = lean_unsigned_to_nat(0u);
v___x_1805_ = lean_array_get_borrowed(v___x_1800_, v_lines_1803_, v___x_1804_);
v_str_1806_ = lean_ctor_get(v___x_1805_, 0);
v_startPos_1807_ = lean_ctor_get(v___x_1805_, 1);
v_stopPos_1808_ = lean_ctor_get(v___x_1805_, 2);
v___x_1809_ = lean_string_utf8_extract(v_str_1806_, v_startPos_1807_, v_stopPos_1808_);
v___x_1810_ = lean_unsigned_to_nat(1u);
v___x_1811_ = lean_mk_empty_array_with_capacity(v___x_1810_);
lean_inc_ref(v___x_1811_);
v___x_1812_ = lean_array_push(v___x_1811_, v___x_1809_);
v___x_1813_ = lean_array_get_size(v_lines_1803_);
v___x_1814_ = l_Array_toSubarray___redArg(v_lines_1803_, v___x_1810_, v___x_1813_);
v___x_1815_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__0));
v___x_1816_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(v___x_1814_, v___x_1815_);
v_sz_1817_ = lean_array_size(v___x_1816_);
v___x_1818_ = ((size_t)0ULL);
v___x_1819_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1794_, v_sz_1817_, v___x_1818_, v___x_1816_);
v_newLines_1820_ = l_Array_append___redArg(v___x_1812_, v___x_1819_);
lean_dec_ref(v___x_1819_);
v_sz_1821_ = lean_array_size(v_newLines_1820_);
v_formatted_1822_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_1821_, v___x_1818_, v_newLines_1820_);
v___x_1823_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1824_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1823_, v_formatted_1822_);
v___x_1825_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1824_);
v___x_1826_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(v_trailing_1795_);
lean_dec_ref(v_trailing_1795_);
v___x_1827_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1827_, 0, v___x_1826_);
v___x_1828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1825_);
lean_ctor_set(v___x_1828_, 1, v___x_1827_);
v___x_1829_ = lean_array_push(v___x_1811_, v___x_1828_);
v___x_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1830_, 0, v___x_1829_);
lean_ctor_set(v___x_1830_, 1, v_a_1796_);
return v___x_1830_;
}
else
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
lean_dec_ref(v_trailing_1795_);
lean_dec_ref(v_ctx_1794_);
v___x_1831_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1));
v___x_1832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1832_, 0, v___x_1831_);
lean_ctor_set(v___x_1832_, 1, v_a_1796_);
return v___x_1832_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing(lean_object* v_ctx_1833_, lean_object* v___trailingTk_1834_, lean_object* v_trailing_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_){
_start:
{
lean_object* v___x_1838_; 
v___x_1838_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg(v_ctx_1833_, v_trailing_1835_, v_a_1837_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___boxed(lean_object* v_ctx_1839_, lean_object* v___trailingTk_1840_, lean_object* v_trailing_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_){
_start:
{
lean_object* v_res_1844_; 
v_res_1844_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing(v_ctx_1839_, v___trailingTk_1840_, v_trailing_1841_, v_a_1842_, v_a_1843_);
lean_dec_ref(v_a_1842_);
lean_dec(v___trailingTk_1840_);
return v_res_1844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0(lean_object* v_inst_1845_, lean_object* v_R_1846_, lean_object* v_a_1847_, lean_object* v_b_1848_){
_start:
{
lean_object* v___x_1849_; 
v___x_1849_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(v_a_1847_, v_b_1848_);
return v___x_1849_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___redArg(lean_object* v_ctx_1850_, lean_object* v_leading_1851_, lean_object* v_a_1852_){
_start:
{
lean_object* v_stopPos_1853_; lean_object* v_firstTokenPos_1854_; uint8_t v___x_1855_; 
v_stopPos_1853_ = lean_ctor_get(v_leading_1851_, 2);
v_firstTokenPos_1854_ = lean_ctor_get(v_ctx_1850_, 1);
v___x_1855_ = lean_nat_dec_le(v_stopPos_1853_, v_firstTokenPos_1854_);
if (v___x_1855_ == 0)
{
lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v_lines_1858_; size_t v_sz_1859_; size_t v___x_1860_; lean_object* v_newLines_1861_; size_t v_sz_1862_; lean_object* v_formatted_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1856_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
lean_inc_ref(v_leading_1851_);
v___x_1857_ = l_Substring_Raw_splitOn(v_leading_1851_, v___x_1856_);
v_lines_1858_ = lean_array_mk(v___x_1857_);
v_sz_1859_ = lean_array_size(v_lines_1858_);
v___x_1860_ = ((size_t)0ULL);
v_newLines_1861_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1850_, v_sz_1859_, v___x_1860_, v_lines_1858_);
v_sz_1862_ = lean_array_size(v_newLines_1861_);
v_formatted_1863_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_1862_, v___x_1860_, v_newLines_1861_);
v___x_1864_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1865_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1864_, v_formatted_1863_);
v___x_1866_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1865_);
v___x_1867_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(v_leading_1851_);
lean_dec_ref(v_leading_1851_);
v___x_1868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1868_, 0, v___x_1867_);
v___x_1869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1869_, 0, v___x_1866_);
lean_ctor_set(v___x_1869_, 1, v___x_1868_);
v___x_1870_ = lean_unsigned_to_nat(1u);
v___x_1871_ = lean_mk_empty_array_with_capacity(v___x_1870_);
v___x_1872_ = lean_array_push(v___x_1871_, v___x_1869_);
v___x_1873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1872_);
lean_ctor_set(v___x_1873_, 1, v_a_1852_);
return v___x_1873_;
}
else
{
lean_object* v___x_1874_; lean_object* v___x_1875_; 
lean_dec_ref(v_leading_1851_);
lean_dec_ref(v_ctx_1850_);
v___x_1874_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1));
v___x_1875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1874_);
lean_ctor_set(v___x_1875_, 1, v_a_1852_);
return v___x_1875_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading(lean_object* v_ctx_1876_, lean_object* v___leadingTk_1877_, lean_object* v_leading_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_){
_start:
{
lean_object* v___x_1881_; 
v___x_1881_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___redArg(v_ctx_1876_, v_leading_1878_, v_a_1880_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___boxed(lean_object* v_ctx_1882_, lean_object* v___leadingTk_1883_, lean_object* v_leading_1884_, lean_object* v_a_1885_, lean_object* v_a_1886_){
_start:
{
lean_object* v_res_1887_; 
v_res_1887_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading(v_ctx_1882_, v___leadingTk_1883_, v_leading_1884_, v_a_1885_, v_a_1886_);
lean_dec_ref(v_a_1885_);
lean_dec(v___leadingTk_1883_);
return v_res_1887_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(lean_object* v_stx_1888_, lean_object* v_token_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_){
_start:
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
lean_inc_ref(v_a_1890_);
v___x_1893_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___boxed), 5, 1);
lean_closure_set(v___x_1893_, 0, v_a_1890_);
lean_inc(v_stx_1888_);
v___x_1894_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_1888_, v___x_1893_, v_a_1891_, v_a_1892_);
if (lean_obj_tag(v___x_1894_) == 0)
{
lean_object* v_a_1895_; lean_object* v_a_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; 
v_a_1895_ = lean_ctor_get(v___x_1894_, 0);
lean_inc(v_a_1895_);
v_a_1896_ = lean_ctor_get(v___x_1894_, 1);
lean_inc(v_a_1896_);
lean_dec_ref_known(v___x_1894_, 2);
lean_inc_ref(v_a_1890_);
v___x_1897_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___boxed), 5, 1);
lean_closure_set(v___x_1897_, 0, v_a_1890_);
lean_inc(v_stx_1888_);
v___x_1898_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_1888_, v___x_1897_, v_a_1891_, v_a_1896_);
if (lean_obj_tag(v___x_1898_) == 0)
{
lean_object* v_a_1899_; lean_object* v_a_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; 
v_a_1899_ = lean_ctor_get(v___x_1898_, 0);
lean_inc(v_a_1899_);
v_a_1900_ = lean_ctor_get(v___x_1898_, 1);
lean_inc(v_a_1900_);
lean_dec_ref_known(v___x_1898_, 2);
v___x_1901_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(v_token_1889_);
v___x_1902_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_1901_, v_stx_1888_, v_a_1900_);
lean_dec(v_stx_1888_);
if (lean_obj_tag(v___x_1902_) == 0)
{
lean_object* v_a_1903_; lean_object* v_a_1904_; lean_object* v___x_1906_; uint8_t v_isShared_1907_; uint8_t v_isSharedCheck_1945_; 
v_a_1903_ = lean_ctor_get(v___x_1902_, 0);
v_a_1904_ = lean_ctor_get(v___x_1902_, 1);
v_isSharedCheck_1945_ = !lean_is_exclusive(v___x_1902_);
if (v_isSharedCheck_1945_ == 0)
{
v___x_1906_ = v___x_1902_;
v_isShared_1907_ = v_isSharedCheck_1945_;
goto v_resetjp_1905_;
}
else
{
lean_inc(v_a_1904_);
lean_inc(v_a_1903_);
lean_dec(v___x_1902_);
v___x_1906_ = lean_box(0);
v_isShared_1907_ = v_isSharedCheck_1945_;
goto v_resetjp_1905_;
}
v_resetjp_1905_:
{
lean_object* v___y_1909_; uint8_t v___x_1935_; 
v___x_1935_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1895_);
if (v___x_1935_ == 0)
{
uint8_t v___x_1936_; 
v___x_1936_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1903_);
if (v___x_1936_ == 0)
{
lean_object* v_doc_1937_; lean_object* v_doc_1938_; uint8_t v___x_1939_; 
v_doc_1937_ = lean_ctor_get(v_a_1895_, 0);
lean_inc(v_doc_1937_);
lean_dec(v_a_1895_);
v_doc_1938_ = lean_ctor_get(v_a_1903_, 0);
lean_inc(v_doc_1938_);
lean_dec(v_a_1903_);
v___x_1939_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1937_);
if (v___x_1939_ == 0)
{
uint8_t v___x_1940_; 
v___x_1940_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1938_);
if (v___x_1940_ == 0)
{
lean_object* v___x_1941_; lean_object* v___x_1942_; 
v___x_1941_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1937_, v_doc_1938_);
v___x_1942_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1941_);
v___y_1909_ = v___x_1942_;
goto v___jp_1908_;
}
else
{
lean_object* v___x_1943_; 
lean_dec(v_doc_1938_);
v___x_1943_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1937_);
v___y_1909_ = v___x_1943_;
goto v___jp_1908_;
}
}
else
{
lean_object* v___x_1944_; 
lean_dec(v_doc_1937_);
v___x_1944_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1938_);
v___y_1909_ = v___x_1944_;
goto v___jp_1908_;
}
}
else
{
lean_dec(v_a_1903_);
v___y_1909_ = v_a_1895_;
goto v___jp_1908_;
}
}
else
{
lean_dec(v_a_1895_);
v___y_1909_ = v_a_1903_;
goto v___jp_1908_;
}
v___jp_1908_:
{
uint8_t v___x_1910_; 
v___x_1910_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_1909_);
if (v___x_1910_ == 0)
{
uint8_t v___x_1911_; 
v___x_1911_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1899_);
if (v___x_1911_ == 0)
{
lean_object* v_doc_1912_; lean_object* v_doc_1913_; uint8_t v___x_1914_; 
v_doc_1912_ = lean_ctor_get(v___y_1909_, 0);
lean_inc(v_doc_1912_);
lean_dec_ref(v___y_1909_);
v_doc_1913_ = lean_ctor_get(v_a_1899_, 0);
lean_inc(v_doc_1913_);
lean_dec(v_a_1899_);
v___x_1914_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1912_);
if (v___x_1914_ == 0)
{
uint8_t v___x_1915_; 
v___x_1915_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1913_);
if (v___x_1915_ == 0)
{
lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1919_; 
v___x_1916_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1912_, v_doc_1913_);
v___x_1917_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1916_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 0, v___x_1917_);
v___x_1919_ = v___x_1906_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v___x_1917_);
lean_ctor_set(v_reuseFailAlloc_1920_, 1, v_a_1904_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
return v___x_1919_;
}
}
else
{
lean_object* v___x_1921_; lean_object* v___x_1923_; 
lean_dec(v_doc_1913_);
v___x_1921_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1912_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 0, v___x_1921_);
v___x_1923_ = v___x_1906_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v___x_1921_);
lean_ctor_set(v_reuseFailAlloc_1924_, 1, v_a_1904_);
v___x_1923_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
return v___x_1923_;
}
}
}
else
{
lean_object* v___x_1925_; lean_object* v___x_1927_; 
lean_dec(v_doc_1912_);
v___x_1925_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1913_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 0, v___x_1925_);
v___x_1927_ = v___x_1906_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v___x_1925_);
lean_ctor_set(v_reuseFailAlloc_1928_, 1, v_a_1904_);
v___x_1927_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
return v___x_1927_;
}
}
}
else
{
lean_object* v___x_1930_; 
lean_dec(v_a_1899_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 0, v___y_1909_);
v___x_1930_ = v___x_1906_;
goto v_reusejp_1929_;
}
else
{
lean_object* v_reuseFailAlloc_1931_; 
v_reuseFailAlloc_1931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1931_, 0, v___y_1909_);
lean_ctor_set(v_reuseFailAlloc_1931_, 1, v_a_1904_);
v___x_1930_ = v_reuseFailAlloc_1931_;
goto v_reusejp_1929_;
}
v_reusejp_1929_:
{
return v___x_1930_;
}
}
}
else
{
lean_object* v___x_1933_; 
lean_dec_ref(v___y_1909_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 0, v_a_1899_);
v___x_1933_ = v___x_1906_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v_a_1899_);
lean_ctor_set(v_reuseFailAlloc_1934_, 1, v_a_1904_);
v___x_1933_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
return v___x_1933_;
}
}
}
}
}
else
{
lean_dec(v_a_1899_);
lean_dec(v_a_1895_);
return v___x_1902_;
}
}
else
{
lean_dec(v_a_1895_);
lean_dec_ref(v_token_1889_);
lean_dec(v_stx_1888_);
return v___x_1898_;
}
}
else
{
lean_dec_ref(v_token_1889_);
lean_dec(v_stx_1888_);
return v___x_1894_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken___boxed(lean_object* v_stx_1946_, lean_object* v_token_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_){
_start:
{
lean_object* v_res_1951_; 
v_res_1951_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1946_, v_token_1947_, v_a_1948_, v_a_1949_, v_a_1950_);
lean_dec_ref(v_a_1949_);
lean_dec_ref(v_a_1948_);
return v_res_1951_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(lean_object* v_stx_1955_, uint8_t v_isRoot_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_){
_start:
{
switch(lean_obj_tag(v_stx_1955_))
{
case 0:
{
lean_object* v___x_1960_; lean_object* v___x_1961_; 
v___x_1960_ = l_Lean_Fmt_TaggedDoc_failure;
v___x_1961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1960_);
lean_ctor_set(v___x_1961_, 1, v_a_1959_);
return v___x_1961_;
}
case 1:
{
lean_object* v_kind_1962_; lean_object* v_args_1963_; lean_object* v___y_1965_; lean_object* v___y_1966_; lean_object* v___y_1967_; lean_object* v___x_2011_; uint8_t v___x_2012_; 
v_kind_1962_ = lean_ctor_get(v_stx_1955_, 1);
v_args_1963_ = lean_ctor_get(v_stx_1955_, 2);
v___x_2011_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_2012_ = lean_name_eq(v_kind_1962_, v___x_2011_);
if (v___x_2012_ == 0)
{
v___y_1965_ = v_a_1957_;
v___y_1966_ = v_a_1958_;
v___y_1967_ = v_a_1959_;
goto v___jp_1964_;
}
else
{
lean_object* v___x_2013_; lean_object* v___x_2014_; uint8_t v___x_2015_; 
v___x_2013_ = lean_unsigned_to_nat(0u);
v___x_2014_ = lean_array_get_size(v_args_1963_);
v___x_2015_ = lean_nat_dec_lt(v___x_2013_, v___x_2014_);
if (v___x_2015_ == 0)
{
v___y_1965_ = v_a_1957_;
v___y_1966_ = v_a_1958_;
v___y_1967_ = v_a_1959_;
goto v___jp_1964_;
}
else
{
lean_object* v___x_2016_; 
lean_inc_ref(v_args_1963_);
lean_dec_ref_known(v_stx_1955_, 3);
v___x_2016_ = lean_array_fget(v_args_1963_, v___x_2013_);
lean_dec_ref(v_args_1963_);
v_stx_1955_ = v___x_2016_;
goto _start;
}
}
v___jp_1964_:
{
size_t v_sz_1968_; size_t v___x_1969_; lean_object* v___x_1970_; 
v_sz_1968_ = lean_array_size(v_args_1963_);
v___x_1969_ = ((size_t)0ULL);
lean_inc_ref(v_args_1963_);
v___x_1970_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(v_sz_1968_, v___x_1969_, v_args_1963_, v___y_1965_, v___y_1966_, v___y_1967_);
if (lean_obj_tag(v___x_1970_) == 0)
{
lean_object* v_a_1971_; lean_object* v_a_1972_; lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_2001_; 
v_a_1971_ = lean_ctor_get(v___x_1970_, 0);
v_a_1972_ = lean_ctor_get(v___x_1970_, 1);
v_isSharedCheck_2001_ = !lean_is_exclusive(v___x_1970_);
if (v_isSharedCheck_2001_ == 0)
{
v___x_1974_ = v___x_1970_;
v_isShared_1975_ = v_isSharedCheck_2001_;
goto v_resetjp_1973_;
}
else
{
lean_inc(v_a_1972_);
lean_inc(v_a_1971_);
lean_dec(v___x_1970_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_2001_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
lean_object* v___x_1976_; 
v___x_1976_ = l_Lean_Fmt_TaggedDoc_join(v_a_1971_);
if (v_isRoot_1956_ == 0)
{
lean_object* v_doc_1977_; lean_object* v_metaData_1978_; lean_object* v___x_1979_; 
lean_del_object(v___x_1974_);
v_doc_1977_ = lean_ctor_get(v___x_1976_, 0);
lean_inc(v_doc_1977_);
v_metaData_1978_ = lean_ctor_get(v___x_1976_, 1);
lean_inc(v_metaData_1978_);
lean_dec_ref(v___x_1976_);
v___x_1979_ = l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(v_doc_1977_, v_stx_1955_, v_a_1972_);
lean_dec_ref_known(v_stx_1955_, 3);
if (lean_obj_tag(v___x_1979_) == 0)
{
lean_object* v_a_1980_; lean_object* v_a_1981_; lean_object* v___x_1983_; uint8_t v_isShared_1984_; uint8_t v_isSharedCheck_1997_; 
v_a_1980_ = lean_ctor_get(v___x_1979_, 0);
v_a_1981_ = lean_ctor_get(v___x_1979_, 1);
v_isSharedCheck_1997_ = !lean_is_exclusive(v___x_1979_);
if (v_isSharedCheck_1997_ == 0)
{
v___x_1983_ = v___x_1979_;
v_isShared_1984_ = v_isSharedCheck_1997_;
goto v_resetjp_1982_;
}
else
{
lean_inc(v_a_1981_);
lean_inc(v_a_1980_);
lean_dec(v___x_1979_);
v___x_1983_ = lean_box(0);
v_isShared_1984_ = v_isSharedCheck_1997_;
goto v_resetjp_1982_;
}
v_resetjp_1982_:
{
lean_object* v_doc_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_1995_; 
v_doc_1985_ = lean_ctor_get(v_a_1980_, 0);
v_isSharedCheck_1995_ = !lean_is_exclusive(v_a_1980_);
if (v_isSharedCheck_1995_ == 0)
{
lean_object* v_unused_1996_; 
v_unused_1996_ = lean_ctor_get(v_a_1980_, 1);
lean_dec(v_unused_1996_);
v___x_1987_ = v_a_1980_;
v_isShared_1988_ = v_isSharedCheck_1995_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_doc_1985_);
lean_dec(v_a_1980_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_1995_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v___x_1990_; 
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 1, v_metaData_1978_);
v___x_1990_ = v___x_1987_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v_doc_1985_);
lean_ctor_set(v_reuseFailAlloc_1994_, 1, v_metaData_1978_);
v___x_1990_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
lean_object* v___x_1992_; 
if (v_isShared_1984_ == 0)
{
lean_ctor_set(v___x_1983_, 0, v___x_1990_);
v___x_1992_ = v___x_1983_;
goto v_reusejp_1991_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v___x_1990_);
lean_ctor_set(v_reuseFailAlloc_1993_, 1, v_a_1981_);
v___x_1992_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1991_;
}
v_reusejp_1991_:
{
return v___x_1992_;
}
}
}
}
}
else
{
lean_dec(v_metaData_1978_);
return v___x_1979_;
}
}
else
{
lean_object* v___x_1999_; 
lean_dec_ref_known(v_stx_1955_, 3);
if (v_isShared_1975_ == 0)
{
lean_ctor_set(v___x_1974_, 0, v___x_1976_);
v___x_1999_ = v___x_1974_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v___x_1976_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v_a_1972_);
v___x_1999_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
return v___x_1999_;
}
}
}
}
else
{
lean_object* v_a_2002_; lean_object* v_a_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2010_; 
lean_dec_ref_known(v_stx_1955_, 3);
v_a_2002_ = lean_ctor_get(v___x_1970_, 0);
v_a_2003_ = lean_ctor_get(v___x_1970_, 1);
v_isSharedCheck_2010_ = !lean_is_exclusive(v___x_1970_);
if (v_isSharedCheck_2010_ == 0)
{
v___x_2005_ = v___x_1970_;
v_isShared_2006_ = v_isSharedCheck_2010_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_a_2003_);
lean_inc(v_a_2002_);
lean_dec(v___x_1970_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2010_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v___x_2008_; 
if (v_isShared_2006_ == 0)
{
v___x_2008_ = v___x_2005_;
goto v_reusejp_2007_;
}
else
{
lean_object* v_reuseFailAlloc_2009_; 
v_reuseFailAlloc_2009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2009_, 0, v_a_2002_);
lean_ctor_set(v_reuseFailAlloc_2009_, 1, v_a_2003_);
v___x_2008_ = v_reuseFailAlloc_2009_;
goto v_reusejp_2007_;
}
v_reusejp_2007_:
{
return v___x_2008_;
}
}
}
}
}
case 2:
{
lean_object* v_val_2018_; lean_object* v___x_2019_; 
v_val_2018_ = lean_ctor_get(v_stx_1955_, 1);
lean_inc_ref(v_val_2018_);
v___x_2019_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1955_, v_val_2018_, v_a_1957_, v_a_1958_, v_a_1959_);
return v___x_2019_;
}
default: 
{
lean_object* v_rawVal_2020_; lean_object* v_str_2021_; lean_object* v_startPos_2022_; lean_object* v_stopPos_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; 
v_rawVal_2020_ = lean_ctor_get(v_stx_1955_, 1);
v_str_2021_ = lean_ctor_get(v_rawVal_2020_, 0);
v_startPos_2022_ = lean_ctor_get(v_rawVal_2020_, 1);
v_stopPos_2023_ = lean_ctor_get(v_rawVal_2020_, 2);
v___x_2024_ = lean_string_utf8_extract(v_str_2021_, v_startPos_2022_, v_stopPos_2023_);
v___x_2025_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1955_, v___x_2024_, v_a_1957_, v_a_1958_, v_a_1959_);
return v___x_2025_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(size_t v_sz_2026_, size_t v_i_2027_, lean_object* v_bs_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_){
_start:
{
uint8_t v___x_2032_; 
v___x_2032_ = lean_usize_dec_lt(v_i_2027_, v_sz_2026_);
if (v___x_2032_ == 0)
{
lean_object* v___x_2033_; 
v___x_2033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2033_, 0, v_bs_2028_);
lean_ctor_set(v___x_2033_, 1, v___y_2031_);
return v___x_2033_;
}
else
{
lean_object* v_v_2034_; uint8_t v___x_2035_; lean_object* v___x_2036_; 
v_v_2034_ = lean_array_uget_borrowed(v_bs_2028_, v_i_2027_);
v___x_2035_ = 0;
lean_inc(v_v_2034_);
v___x_2036_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_v_2034_, v___x_2035_, v___y_2029_, v___y_2030_, v___y_2031_);
if (lean_obj_tag(v___x_2036_) == 0)
{
lean_object* v_a_2037_; lean_object* v_a_2038_; lean_object* v___x_2039_; lean_object* v_bs_x27_2040_; size_t v___x_2041_; size_t v___x_2042_; lean_object* v___x_2043_; 
v_a_2037_ = lean_ctor_get(v___x_2036_, 0);
lean_inc(v_a_2037_);
v_a_2038_ = lean_ctor_get(v___x_2036_, 1);
lean_inc(v_a_2038_);
lean_dec_ref_known(v___x_2036_, 2);
v___x_2039_ = lean_unsigned_to_nat(0u);
v_bs_x27_2040_ = lean_array_uset(v_bs_2028_, v_i_2027_, v___x_2039_);
v___x_2041_ = ((size_t)1ULL);
v___x_2042_ = lean_usize_add(v_i_2027_, v___x_2041_);
v___x_2043_ = lean_array_uset(v_bs_x27_2040_, v_i_2027_, v_a_2037_);
v_i_2027_ = v___x_2042_;
v_bs_2028_ = v___x_2043_;
v___y_2031_ = v_a_2038_;
goto _start;
}
else
{
lean_object* v_a_2045_; lean_object* v_a_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2053_; 
lean_dec_ref(v_bs_2028_);
v_a_2045_ = lean_ctor_get(v___x_2036_, 0);
v_a_2046_ = lean_ctor_get(v___x_2036_, 1);
v_isSharedCheck_2053_ = !lean_is_exclusive(v___x_2036_);
if (v_isSharedCheck_2053_ == 0)
{
v___x_2048_ = v___x_2036_;
v_isShared_2049_ = v_isSharedCheck_2053_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_a_2046_);
lean_inc(v_a_2045_);
lean_dec(v___x_2036_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2053_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v___x_2051_; 
if (v_isShared_2049_ == 0)
{
v___x_2051_ = v___x_2048_;
goto v_reusejp_2050_;
}
else
{
lean_object* v_reuseFailAlloc_2052_; 
v_reuseFailAlloc_2052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2052_, 0, v_a_2045_);
lean_ctor_set(v_reuseFailAlloc_2052_, 1, v_a_2046_);
v___x_2051_ = v_reuseFailAlloc_2052_;
goto v_reusejp_2050_;
}
v_reusejp_2050_:
{
return v___x_2051_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0___boxed(lean_object* v_sz_2054_, lean_object* v_i_2055_, lean_object* v_bs_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_){
_start:
{
size_t v_sz_boxed_2060_; size_t v_i_boxed_2061_; lean_object* v_res_2062_; 
v_sz_boxed_2060_ = lean_unbox_usize(v_sz_2054_);
lean_dec(v_sz_2054_);
v_i_boxed_2061_ = lean_unbox_usize(v_i_2055_);
lean_dec(v_i_2055_);
v_res_2062_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(v_sz_boxed_2060_, v_i_boxed_2061_, v_bs_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
lean_dec_ref(v___y_2058_);
lean_dec_ref(v___y_2057_);
return v_res_2062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___boxed(lean_object* v_stx_2063_, lean_object* v_isRoot_2064_, lean_object* v_a_2065_, lean_object* v_a_2066_, lean_object* v_a_2067_){
_start:
{
uint8_t v_isRoot_boxed_2068_; lean_object* v_res_2069_; 
v_isRoot_boxed_2068_ = lean_unbox(v_isRoot_2064_);
v_res_2069_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_stx_2063_, v_isRoot_boxed_2068_, v_a_2065_, v_a_2066_, v_a_2067_);
lean_dec_ref(v_a_2066_);
lean_dec_ref(v_a_2065_);
return v_res_2069_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(lean_object* v_stx_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_){
_start:
{
uint8_t v___x_2073_; lean_object* v___x_2074_; 
v___x_2073_ = 0;
v___x_2074_ = l_Lean_Syntax_getPos_x3f(v_stx_2070_, v___x_2073_);
if (lean_obj_tag(v___x_2074_) == 1)
{
lean_object* v_val_2075_; lean_object* v___x_2076_; 
v_val_2075_ = lean_ctor_get(v___x_2074_, 0);
lean_inc(v_val_2075_);
lean_dec_ref_known(v___x_2074_, 1);
v___x_2076_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2070_, v___x_2073_);
if (lean_obj_tag(v___x_2076_) == 1)
{
lean_object* v_val_2077_; lean_object* v___x_2078_; 
v_val_2077_ = lean_ctor_get(v___x_2076_, 0);
lean_inc(v_val_2077_);
lean_dec_ref_known(v___x_2076_, 1);
v___x_2078_ = l_Lean_Fmt_getLineInfos(v_val_2075_, v_val_2077_, v_a_2071_, v_a_2072_);
if (lean_obj_tag(v___x_2078_) == 0)
{
lean_object* v_a_2079_; lean_object* v_a_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2091_; 
v_a_2079_ = lean_ctor_get(v___x_2078_, 0);
v_a_2080_ = lean_ctor_get(v___x_2078_, 1);
v_isSharedCheck_2091_ = !lean_is_exclusive(v___x_2078_);
if (v_isSharedCheck_2091_ == 0)
{
v___x_2082_ = v___x_2078_;
v_isShared_2083_ = v_isSharedCheck_2091_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_a_2080_);
lean_inc(v_a_2079_);
lean_dec(v___x_2078_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2091_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; uint8_t v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2089_; 
v___x_2084_ = lean_unsigned_to_nat(1u);
v___x_2085_ = lean_array_get_size(v_a_2079_);
lean_dec(v_a_2079_);
v___x_2086_ = lean_nat_dec_lt(v___x_2084_, v___x_2085_);
v___x_2087_ = lean_box(v___x_2086_);
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 0, v___x_2087_);
v___x_2089_ = v___x_2082_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2090_; 
v_reuseFailAlloc_2090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2090_, 0, v___x_2087_);
lean_ctor_set(v_reuseFailAlloc_2090_, 1, v_a_2080_);
v___x_2089_ = v_reuseFailAlloc_2090_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
return v___x_2089_;
}
}
}
else
{
lean_object* v_a_2092_; lean_object* v_a_2093_; lean_object* v___x_2095_; uint8_t v_isShared_2096_; uint8_t v_isSharedCheck_2100_; 
v_a_2092_ = lean_ctor_get(v___x_2078_, 0);
v_a_2093_ = lean_ctor_get(v___x_2078_, 1);
v_isSharedCheck_2100_ = !lean_is_exclusive(v___x_2078_);
if (v_isSharedCheck_2100_ == 0)
{
v___x_2095_ = v___x_2078_;
v_isShared_2096_ = v_isSharedCheck_2100_;
goto v_resetjp_2094_;
}
else
{
lean_inc(v_a_2093_);
lean_inc(v_a_2092_);
lean_dec(v___x_2078_);
v___x_2095_ = lean_box(0);
v_isShared_2096_ = v_isSharedCheck_2100_;
goto v_resetjp_2094_;
}
v_resetjp_2094_:
{
lean_object* v___x_2098_; 
if (v_isShared_2096_ == 0)
{
v___x_2098_ = v___x_2095_;
goto v_reusejp_2097_;
}
else
{
lean_object* v_reuseFailAlloc_2099_; 
v_reuseFailAlloc_2099_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2099_, 0, v_a_2092_);
lean_ctor_set(v_reuseFailAlloc_2099_, 1, v_a_2093_);
v___x_2098_ = v_reuseFailAlloc_2099_;
goto v_reusejp_2097_;
}
v_reusejp_2097_:
{
return v___x_2098_;
}
}
}
}
else
{
lean_object* v___x_2101_; lean_object* v___x_2102_; 
lean_dec(v___x_2076_);
lean_dec(v_val_2075_);
v___x_2101_ = lean_box(v___x_2073_);
v___x_2102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2102_, 0, v___x_2101_);
lean_ctor_set(v___x_2102_, 1, v_a_2072_);
return v___x_2102_;
}
}
else
{
lean_object* v___x_2103_; lean_object* v___x_2104_; 
lean_dec(v___x_2074_);
v___x_2103_ = lean_box(v___x_2073_);
v___x_2104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2104_, 0, v___x_2103_);
lean_ctor_set(v___x_2104_, 1, v_a_2072_);
return v___x_2104_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline___boxed(lean_object* v_stx_2105_, lean_object* v_a_2106_, lean_object* v_a_2107_){
_start:
{
lean_object* v_res_2108_; 
v_res_2108_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(v_stx_2105_, v_a_2106_, v_a_2107_);
lean_dec_ref(v_a_2106_);
lean_dec(v_stx_2105_);
return v_res_2108_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_fmtRaw_spec__4(lean_object* v_msg_2109_){
_start:
{
lean_object* v___x_2110_; lean_object* v___x_2111_; 
v___x_2110_ = lean_unsigned_to_nat(0u);
v___x_2111_ = lean_panic_fn_borrowed(v___x_2110_, v_msg_2109_);
return v___x_2111_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(lean_object* v_x2_2112_, lean_object* v_as_2113_, size_t v_i_2114_, size_t v_stop_2115_){
_start:
{
uint8_t v___x_2116_; 
v___x_2116_ = lean_usize_dec_eq(v_i_2114_, v_stop_2115_);
if (v___x_2116_ == 0)
{
lean_object* v_startPos_2117_; lean_object* v___x_2118_; lean_object* v_start_2119_; uint8_t v___x_2120_; 
v_startPos_2117_ = lean_ctor_get(v_x2_2112_, 4);
v___x_2118_ = lean_array_uget_borrowed(v_as_2113_, v_i_2114_);
v_start_2119_ = lean_ctor_get(v___x_2118_, 0);
v___x_2120_ = lean_nat_dec_le(v_startPos_2117_, v_start_2119_);
if (v___x_2120_ == 0)
{
uint8_t v___x_2121_; 
v___x_2121_ = 1;
return v___x_2121_;
}
else
{
size_t v___x_2122_; size_t v___x_2123_; 
v___x_2122_ = ((size_t)1ULL);
v___x_2123_ = lean_usize_add(v_i_2114_, v___x_2122_);
v_i_2114_ = v___x_2123_;
goto _start;
}
}
else
{
uint8_t v___x_2125_; 
v___x_2125_ = 0;
return v___x_2125_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0___boxed(lean_object* v_x2_2126_, lean_object* v_as_2127_, lean_object* v_i_2128_, lean_object* v_stop_2129_){
_start:
{
size_t v_i_boxed_2130_; size_t v_stop_boxed_2131_; uint8_t v_res_2132_; lean_object* v_r_2133_; 
v_i_boxed_2130_ = lean_unbox_usize(v_i_2128_);
lean_dec(v_i_2128_);
v_stop_boxed_2131_ = lean_unbox_usize(v_stop_2129_);
lean_dec(v_stop_2129_);
v_res_2132_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(v_x2_2126_, v_as_2127_, v_i_boxed_2130_, v_stop_boxed_2131_);
lean_dec_ref(v_as_2127_);
lean_dec_ref(v_x2_2126_);
v_r_2133_ = lean_box(v_res_2132_);
return v_r_2133_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(lean_object* v_as_2134_, size_t v_i_2135_, size_t v_stop_2136_, lean_object* v_b_2137_){
_start:
{
lean_object* v___y_2139_; uint8_t v___x_2143_; 
v___x_2143_ = lean_usize_dec_eq(v_i_2135_, v_stop_2136_);
if (v___x_2143_ == 0)
{
lean_object* v___x_2144_; lean_object* v_length_2145_; lean_object* v_indentation_2146_; lean_object* v_tokenRanges_2147_; lean_object* v___x_2151_; lean_object* v___x_2152_; uint8_t v___x_2153_; 
v___x_2144_ = lean_array_uget_borrowed(v_as_2134_, v_i_2135_);
v_length_2145_ = lean_ctor_get(v___x_2144_, 0);
v_indentation_2146_ = lean_ctor_get(v___x_2144_, 1);
v_tokenRanges_2147_ = lean_ctor_get(v___x_2144_, 3);
v___x_2151_ = lean_unsigned_to_nat(0u);
v___x_2152_ = lean_array_get_size(v_tokenRanges_2147_);
v___x_2153_ = lean_nat_dec_lt(v___x_2151_, v___x_2152_);
if (v___x_2153_ == 0)
{
goto v___jp_2148_;
}
else
{
if (v___x_2153_ == 0)
{
goto v___jp_2148_;
}
else
{
size_t v___x_2154_; size_t v___x_2155_; uint8_t v___x_2156_; 
v___x_2154_ = ((size_t)0ULL);
v___x_2155_ = lean_usize_of_nat(v___x_2152_);
v___x_2156_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(v___x_2144_, v_tokenRanges_2147_, v___x_2154_, v___x_2155_);
if (v___x_2156_ == 0)
{
goto v___jp_2148_;
}
else
{
v___y_2139_ = v_b_2137_;
goto v___jp_2138_;
}
}
}
v___jp_2148_:
{
uint8_t v___x_2149_; 
v___x_2149_ = lean_nat_dec_lt(v_indentation_2146_, v_length_2145_);
if (v___x_2149_ == 0)
{
v___y_2139_ = v_b_2137_;
goto v___jp_2138_;
}
else
{
lean_object* v___x_2150_; 
lean_inc(v___x_2144_);
v___x_2150_ = lean_array_push(v_b_2137_, v___x_2144_);
v___y_2139_ = v___x_2150_;
goto v___jp_2138_;
}
}
}
else
{
return v_b_2137_;
}
v___jp_2138_:
{
size_t v___x_2140_; size_t v___x_2141_; 
v___x_2140_ = ((size_t)1ULL);
v___x_2141_ = lean_usize_add(v_i_2135_, v___x_2140_);
v_i_2135_ = v___x_2141_;
v_b_2137_ = v___y_2139_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5___boxed(lean_object* v_as_2157_, lean_object* v_i_2158_, lean_object* v_stop_2159_, lean_object* v_b_2160_){
_start:
{
size_t v_i_boxed_2161_; size_t v_stop_boxed_2162_; lean_object* v_res_2163_; 
v_i_boxed_2161_ = lean_unbox_usize(v_i_2158_);
lean_dec(v_i_2158_);
v_stop_boxed_2162_ = lean_unbox_usize(v_stop_2159_);
lean_dec(v_stop_2159_);
v_res_2163_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(v_as_2157_, v_i_boxed_2161_, v_stop_boxed_2162_, v_b_2160_);
lean_dec_ref(v_as_2157_);
return v_res_2163_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(lean_object* v___x_2164_, lean_object* v___x_2165_, lean_object* v___x_2166_, lean_object* v_as_2167_, size_t v_i_2168_, size_t v_stop_2169_){
_start:
{
uint8_t v___x_2170_; 
v___x_2170_ = lean_usize_dec_eq(v_i_2168_, v_stop_2169_);
if (v___x_2170_ == 0)
{
uint8_t v___x_2171_; uint8_t v___y_2173_; lean_object* v___x_2177_; uint8_t v___x_2178_; 
v___x_2171_ = 1;
v___x_2177_ = lean_array_uget_borrowed(v_as_2167_, v_i_2168_);
v___x_2178_ = lean_nat_dec_le(v___x_2164_, v___x_2177_);
if (v___x_2178_ == 0)
{
lean_object* v___x_2179_; uint8_t v___x_2180_; 
v___x_2179_ = lean_unsigned_to_nat(1u);
v___x_2180_ = lean_nat_dec_lt(v___x_2179_, v___x_2165_);
v___y_2173_ = v___x_2180_;
goto v___jp_2172_;
}
else
{
uint8_t v___x_2181_; 
v___x_2181_ = lean_nat_dec_le(v___x_2164_, v___x_2166_);
v___y_2173_ = v___x_2181_;
goto v___jp_2172_;
}
v___jp_2172_:
{
if (v___y_2173_ == 0)
{
size_t v___x_2174_; size_t v___x_2175_; 
v___x_2174_ = ((size_t)1ULL);
v___x_2175_ = lean_usize_add(v_i_2168_, v___x_2174_);
v_i_2168_ = v___x_2175_;
goto _start;
}
else
{
return v___x_2171_;
}
}
}
else
{
uint8_t v___x_2182_; 
v___x_2182_ = 0;
return v___x_2182_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2___boxed(lean_object* v___x_2183_, lean_object* v___x_2184_, lean_object* v___x_2185_, lean_object* v_as_2186_, lean_object* v_i_2187_, lean_object* v_stop_2188_){
_start:
{
size_t v_i_boxed_2189_; size_t v_stop_boxed_2190_; uint8_t v_res_2191_; lean_object* v_r_2192_; 
v_i_boxed_2189_ = lean_unbox_usize(v_i_2187_);
lean_dec(v_i_2187_);
v_stop_boxed_2190_ = lean_unbox_usize(v_stop_2188_);
lean_dec(v_stop_2188_);
v_res_2191_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(v___x_2183_, v___x_2184_, v___x_2185_, v_as_2186_, v_i_boxed_2189_, v_stop_boxed_2190_);
lean_dec_ref(v_as_2186_);
lean_dec(v___x_2185_);
lean_dec(v___x_2184_);
lean_dec(v___x_2183_);
v_r_2192_ = lean_box(v_res_2191_);
return v_r_2192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(size_t v_sz_2193_, size_t v_i_2194_, lean_object* v_bs_2195_){
_start:
{
uint8_t v___x_2196_; 
v___x_2196_ = lean_usize_dec_lt(v_i_2194_, v_sz_2193_);
if (v___x_2196_ == 0)
{
return v_bs_2195_;
}
else
{
lean_object* v_v_2197_; lean_object* v_indentation_2198_; lean_object* v___x_2199_; lean_object* v_bs_x27_2200_; size_t v___x_2201_; size_t v___x_2202_; lean_object* v___x_2203_; 
v_v_2197_ = lean_array_uget_borrowed(v_bs_2195_, v_i_2194_);
v_indentation_2198_ = lean_ctor_get(v_v_2197_, 1);
lean_inc(v_indentation_2198_);
v___x_2199_ = lean_unsigned_to_nat(0u);
v_bs_x27_2200_ = lean_array_uset(v_bs_2195_, v_i_2194_, v___x_2199_);
v___x_2201_ = ((size_t)1ULL);
v___x_2202_ = lean_usize_add(v_i_2194_, v___x_2201_);
v___x_2203_ = lean_array_uset(v_bs_x27_2200_, v_i_2194_, v_indentation_2198_);
v_i_2194_ = v___x_2202_;
v_bs_2195_ = v___x_2203_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1___boxed(lean_object* v_sz_2205_, lean_object* v_i_2206_, lean_object* v_bs_2207_){
_start:
{
size_t v_sz_boxed_2208_; size_t v_i_boxed_2209_; lean_object* v_res_2210_; 
v_sz_boxed_2208_ = lean_unbox_usize(v_sz_2205_);
lean_dec(v_sz_2205_);
v_i_boxed_2209_ = lean_unbox_usize(v_i_2206_);
lean_dec(v_i_2206_);
v_res_2210_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(v_sz_boxed_2208_, v_i_boxed_2209_, v_bs_2207_);
return v_res_2210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(lean_object* v_as_2211_, size_t v_i_2212_, size_t v_stop_2213_, lean_object* v_b_2214_){
_start:
{
lean_object* v___y_2216_; uint8_t v___x_2220_; 
v___x_2220_ = lean_usize_dec_eq(v_i_2212_, v_stop_2213_);
if (v___x_2220_ == 0)
{
lean_object* v___x_2221_; uint8_t v___x_2222_; 
v___x_2221_ = lean_array_uget_borrowed(v_as_2211_, v_i_2212_);
v___x_2222_ = lean_nat_dec_le(v_b_2214_, v___x_2221_);
if (v___x_2222_ == 0)
{
v___y_2216_ = v___x_2221_;
goto v___jp_2215_;
}
else
{
v___y_2216_ = v_b_2214_;
goto v___jp_2215_;
}
}
else
{
lean_inc(v_b_2214_);
return v_b_2214_;
}
v___jp_2215_:
{
size_t v___x_2217_; size_t v___x_2218_; 
v___x_2217_ = ((size_t)1ULL);
v___x_2218_ = lean_usize_add(v_i_2212_, v___x_2217_);
v_i_2212_ = v___x_2218_;
v_b_2214_ = v___y_2216_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5___boxed(lean_object* v_as_2223_, lean_object* v_i_2224_, lean_object* v_stop_2225_, lean_object* v_b_2226_){
_start:
{
size_t v_i_boxed_2227_; size_t v_stop_boxed_2228_; lean_object* v_res_2229_; 
v_i_boxed_2227_ = lean_unbox_usize(v_i_2224_);
lean_dec(v_i_2224_);
v_stop_boxed_2228_ = lean_unbox_usize(v_stop_2225_);
lean_dec(v_stop_2225_);
v_res_2229_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(v_as_2223_, v_i_boxed_2227_, v_stop_boxed_2228_, v_b_2226_);
lean_dec(v_b_2226_);
lean_dec_ref(v_as_2223_);
return v_res_2229_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(lean_object* v_arr_2230_){
_start:
{
lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; uint8_t v___x_2235_; 
v___x_2231_ = lean_unsigned_to_nat(0u);
v___x_2232_ = lean_array_fget_borrowed(v_arr_2230_, v___x_2231_);
v___x_2233_ = lean_unsigned_to_nat(1u);
v___x_2234_ = lean_array_get_size(v_arr_2230_);
v___x_2235_ = lean_nat_dec_lt(v___x_2233_, v___x_2234_);
if (v___x_2235_ == 0)
{
lean_inc(v___x_2232_);
return v___x_2232_;
}
else
{
size_t v___x_2236_; size_t v___x_2237_; lean_object* v___x_2238_; 
v___x_2236_ = ((size_t)1ULL);
v___x_2237_ = lean_usize_of_nat(v___x_2234_);
v___x_2238_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(v_arr_2230_, v___x_2236_, v___x_2237_, v___x_2232_);
return v___x_2238_;
}
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg___boxed(lean_object* v_arr_2239_){
_start:
{
lean_object* v_res_2240_; 
v_res_2240_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2239_);
lean_dec_ref(v_arr_2239_);
return v_res_2240_;
}
}
LEAN_EXPORT lean_object* l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(lean_object* v_arr_2241_){
_start:
{
lean_object* v___x_2242_; lean_object* v___x_2243_; uint8_t v___x_2244_; 
v___x_2242_ = lean_array_get_size(v_arr_2241_);
v___x_2243_ = lean_unsigned_to_nat(0u);
v___x_2244_ = lean_nat_dec_eq(v___x_2242_, v___x_2243_);
if (v___x_2244_ == 0)
{
lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2245_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2241_);
v___x_2246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2246_, 0, v___x_2245_);
return v___x_2246_;
}
else
{
lean_object* v___x_2247_; 
v___x_2247_ = lean_box(0);
return v___x_2247_;
}
}
}
LEAN_EXPORT lean_object* l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3___boxed(lean_object* v_arr_2248_){
_start:
{
lean_object* v_res_2249_; 
v_res_2249_ = l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(v_arr_2248_);
lean_dec_ref(v_arr_2248_);
return v_res_2249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRaw(uint8_t v_isFallback_2250_, lean_object* v_stx_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_){
_start:
{
lean_object* v_rawDoc_2255_; lean_object* v___y_2256_; uint8_t v___y_2261_; lean_object* v_rawDoc_2262_; lean_object* v___y_2263_; lean_object* v___y_2280_; uint8_t v___y_2281_; lean_object* v___y_2282_; lean_object* v___y_2285_; uint8_t v___y_2286_; lean_object* v___y_2287_; uint8_t v___x_2291_; lean_object* v___x_2292_; 
v___x_2291_ = 0;
v___x_2292_ = l_Lean_Syntax_getPos_x3f(v_stx_2251_, v___x_2291_);
if (lean_obj_tag(v___x_2292_) == 1)
{
lean_object* v_val_2293_; lean_object* v___x_2294_; 
v_val_2293_ = lean_ctor_get(v___x_2292_, 0);
lean_inc(v_val_2293_);
lean_dec_ref_known(v___x_2292_, 1);
v___x_2294_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2251_, v___x_2291_);
if (lean_obj_tag(v___x_2294_) == 1)
{
lean_object* v_val_2295_; lean_object* v___x_2296_; 
v_val_2295_ = lean_ctor_get(v___x_2294_, 0);
lean_inc_n(v_val_2295_, 2);
lean_dec_ref_known(v___x_2294_, 1);
lean_inc(v_val_2293_);
v___x_2296_ = l_Lean_Fmt_getLineInfos(v_val_2293_, v_val_2295_, v_a_2252_, v_a_2253_);
if (lean_obj_tag(v___x_2296_) == 0)
{
lean_object* v_a_2297_; lean_object* v_a_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v_indentation_2302_; lean_object* v_line_2303_; lean_object* v_startPos_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; size_t v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2325_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; uint8_t v___x_2341_; 
v_a_2297_ = lean_ctor_get(v___x_2296_, 0);
lean_inc_n(v_a_2297_, 2);
v_a_2298_ = lean_ctor_get(v___x_2296_, 1);
lean_inc(v_a_2298_);
lean_dec_ref_known(v___x_2296_, 2);
v___x_2299_ = l_Lean_Fmt_instInhabitedSyntaxLineInfo_default;
v___x_2300_ = lean_unsigned_to_nat(0u);
v___x_2301_ = lean_array_get_borrowed(v___x_2299_, v_a_2297_, v___x_2300_);
v_indentation_2302_ = lean_ctor_get(v___x_2301_, 1);
lean_inc(v_indentation_2302_);
v_line_2303_ = lean_ctor_get(v___x_2301_, 2);
v_startPos_2304_ = lean_ctor_get(v___x_2301_, 4);
v___x_2305_ = lean_nat_sub(v_val_2293_, v_startPos_2304_);
v___x_2306_ = l_String_Pos_Raw_offsetOfPosAux(v_line_2303_, v___x_2305_, v___x_2300_, v___x_2300_);
lean_dec(v___x_2305_);
v___x_2307_ = lean_unsigned_to_nat(1u);
v___x_2336_ = lean_array_get_size(v_a_2297_);
v___x_2337_ = l_Array_toSubarray___redArg(v_a_2297_, v___x_2307_, v___x_2336_);
v___x_2338_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__0));
v___x_2339_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v___x_2337_, v___x_2338_);
v___x_2340_ = lean_array_get_size(v___x_2339_);
v___x_2341_ = lean_nat_dec_lt(v___x_2300_, v___x_2340_);
if (v___x_2341_ == 0)
{
lean_dec_ref(v___x_2339_);
v___y_2325_ = v___x_2338_;
goto v___jp_2324_;
}
else
{
size_t v___x_2342_; size_t v___x_2343_; lean_object* v___x_2344_; 
v___x_2342_ = ((size_t)0ULL);
v___x_2343_ = lean_usize_of_nat(v___x_2340_);
v___x_2344_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(v___x_2339_, v___x_2342_, v___x_2343_, v___x_2338_);
lean_dec_ref(v___x_2339_);
v___y_2325_ = v___x_2344_;
goto v___jp_2324_;
}
v___jp_2308_:
{
uint8_t v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2312_ = 1;
v___x_2313_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2313_, 0, v___y_2311_);
lean_ctor_set(v___x_2313_, 1, v_val_2293_);
lean_ctor_set(v___x_2313_, 2, v_val_2295_);
lean_inc(v_stx_2251_);
v___x_2314_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_stx_2251_, v___x_2312_, v___x_2313_, v_a_2252_, v_a_2298_);
lean_dec_ref_known(v___x_2313_, 3);
if (lean_obj_tag(v___x_2314_) == 0)
{
lean_object* v_a_2315_; lean_object* v_a_2316_; lean_object* v___x_2317_; uint8_t v___x_2318_; 
v_a_2315_ = lean_ctor_get(v___x_2314_, 0);
lean_inc(v_a_2315_);
v_a_2316_ = lean_ctor_get(v___x_2314_, 1);
lean_inc(v_a_2316_);
lean_dec_ref_known(v___x_2314_, 2);
v___x_2317_ = lean_array_get_size(v_a_2297_);
lean_dec(v_a_2297_);
v___x_2318_ = lean_nat_dec_lt(v___x_2307_, v___x_2317_);
if (v___x_2318_ == 0)
{
lean_dec_ref(v___y_2310_);
lean_dec(v___x_2306_);
lean_dec(v_indentation_2302_);
v___y_2280_ = v_a_2316_;
v___y_2281_ = v___x_2318_;
v___y_2282_ = v_a_2315_;
goto v___jp_2279_;
}
else
{
uint8_t v___x_2319_; 
v___x_2319_ = lean_nat_dec_le(v___x_2306_, v_indentation_2302_);
if (v___x_2319_ == 0)
{
lean_object* v___x_2320_; uint8_t v___x_2321_; 
v___x_2320_ = lean_array_get_size(v___y_2310_);
v___x_2321_ = lean_nat_dec_lt(v___x_2300_, v___x_2320_);
if (v___x_2321_ == 0)
{
lean_dec_ref(v___y_2310_);
lean_dec(v___x_2306_);
lean_dec(v_indentation_2302_);
v___y_2285_ = v_a_2316_;
v___y_2286_ = v___x_2318_;
v___y_2287_ = v_a_2315_;
goto v___jp_2284_;
}
else
{
if (v___x_2321_ == 0)
{
lean_dec_ref(v___y_2310_);
lean_dec(v___x_2306_);
lean_dec(v_indentation_2302_);
v___y_2285_ = v_a_2316_;
v___y_2286_ = v___x_2318_;
v___y_2287_ = v_a_2315_;
goto v___jp_2284_;
}
else
{
size_t v___x_2322_; uint8_t v___x_2323_; 
v___x_2322_ = lean_usize_of_nat(v___x_2320_);
v___x_2323_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(v___x_2306_, v___x_2317_, v_indentation_2302_, v___y_2310_, v___y_2309_, v___x_2322_);
lean_dec_ref(v___y_2310_);
lean_dec(v_indentation_2302_);
lean_dec(v___x_2306_);
if (v___x_2323_ == 0)
{
v___y_2285_ = v_a_2316_;
v___y_2286_ = v___x_2318_;
v___y_2287_ = v_a_2315_;
goto v___jp_2284_;
}
else
{
v___y_2280_ = v_a_2316_;
v___y_2281_ = v___x_2318_;
v___y_2282_ = v_a_2315_;
goto v___jp_2279_;
}
}
}
}
else
{
lean_dec_ref(v___y_2310_);
lean_dec(v___x_2306_);
lean_dec(v_indentation_2302_);
v___y_2285_ = v_a_2316_;
v___y_2286_ = v___x_2318_;
v___y_2287_ = v_a_2315_;
goto v___jp_2284_;
}
}
}
else
{
lean_dec_ref(v___y_2310_);
lean_dec(v___x_2306_);
lean_dec(v_indentation_2302_);
lean_dec(v_a_2297_);
lean_dec(v_stx_2251_);
return v___x_2314_;
}
}
v___jp_2324_:
{
lean_object* v___x_2326_; lean_object* v___x_2327_; size_t v_sz_2328_; size_t v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2326_ = lean_mk_empty_array_with_capacity(v___x_2307_);
lean_inc(v___x_2306_);
v___x_2327_ = lean_array_push(v___x_2326_, v___x_2306_);
v_sz_2328_ = lean_array_size(v___y_2325_);
v___x_2329_ = ((size_t)0ULL);
v___x_2330_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(v_sz_2328_, v___x_2329_, v___y_2325_);
v___x_2331_ = l_Array_append___redArg(v___x_2327_, v___x_2330_);
v___x_2332_ = l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(v___x_2331_);
lean_dec_ref(v___x_2331_);
if (lean_obj_tag(v___x_2332_) == 0)
{
lean_object* v___x_2333_; lean_object* v___x_2334_; 
v___x_2333_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_2334_ = l_panic___at___00Lean_Fmt_fmtRaw_spec__4(v___x_2333_);
v___y_2309_ = v___x_2329_;
v___y_2310_ = v___x_2330_;
v___y_2311_ = v___x_2334_;
goto v___jp_2308_;
}
else
{
lean_object* v_val_2335_; 
v_val_2335_ = lean_ctor_get(v___x_2332_, 0);
lean_inc(v_val_2335_);
lean_dec_ref_known(v___x_2332_, 1);
v___y_2309_ = v___x_2329_;
v___y_2310_ = v___x_2330_;
v___y_2311_ = v_val_2335_;
goto v___jp_2308_;
}
}
}
else
{
lean_object* v_a_2345_; lean_object* v_a_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2353_; 
lean_dec(v_val_2295_);
lean_dec(v_val_2293_);
lean_dec(v_stx_2251_);
v_a_2345_ = lean_ctor_get(v___x_2296_, 0);
v_a_2346_ = lean_ctor_get(v___x_2296_, 1);
v_isSharedCheck_2353_ = !lean_is_exclusive(v___x_2296_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2348_ = v___x_2296_;
v_isShared_2349_ = v_isSharedCheck_2353_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_a_2346_);
lean_inc(v_a_2345_);
lean_dec(v___x_2296_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2353_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___x_2351_; 
if (v_isShared_2349_ == 0)
{
v___x_2351_ = v___x_2348_;
goto v_reusejp_2350_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v_a_2345_);
lean_ctor_set(v_reuseFailAlloc_2352_, 1, v_a_2346_);
v___x_2351_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2350_;
}
v_reusejp_2350_:
{
return v___x_2351_;
}
}
}
}
else
{
lean_object* v___x_2354_; lean_object* v___x_2355_; 
lean_dec(v___x_2294_);
lean_dec(v_val_2293_);
v___x_2354_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_2355_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_2354_, v_stx_2251_, v_a_2253_);
lean_dec(v_stx_2251_);
return v___x_2355_;
}
}
else
{
lean_object* v___x_2356_; lean_object* v___x_2357_; 
lean_dec(v___x_2292_);
v___x_2356_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_2357_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_2356_, v_stx_2251_, v_a_2253_);
lean_dec(v_stx_2251_);
return v___x_2357_;
}
v___jp_2254_:
{
if (v_isFallback_2250_ == 0)
{
lean_object* v___x_2257_; 
v___x_2257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2257_, 0, v_rawDoc_2255_);
lean_ctor_set(v___x_2257_, 1, v___y_2256_);
return v___x_2257_;
}
else
{
lean_object* v___x_2258_; lean_object* v___x_2259_; 
v___x_2258_ = l_Lean_Fmt_TaggedDoc_mkRawFallback(v_rawDoc_2255_);
v___x_2259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2258_);
lean_ctor_set(v___x_2259_, 1, v___y_2256_);
return v___x_2259_;
}
}
v___jp_2260_:
{
lean_object* v_doc_2264_; lean_object* v_metaData_2265_; lean_object* v___x_2266_; 
v_doc_2264_ = lean_ctor_get(v_rawDoc_2262_, 0);
lean_inc(v_doc_2264_);
v_metaData_2265_ = lean_ctor_get(v_rawDoc_2262_, 1);
lean_inc(v_metaData_2265_);
lean_dec_ref(v_rawDoc_2262_);
v___x_2266_ = l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(v_doc_2264_, v_stx_2251_, v___y_2263_);
lean_dec(v_stx_2251_);
if (lean_obj_tag(v___x_2266_) == 0)
{
lean_object* v_a_2267_; lean_object* v_a_2268_; lean_object* v_doc_2269_; lean_object* v___x_2271_; uint8_t v_isShared_2272_; uint8_t v_isSharedCheck_2277_; 
v_a_2267_ = lean_ctor_get(v___x_2266_, 0);
lean_inc(v_a_2267_);
v_a_2268_ = lean_ctor_get(v___x_2266_, 1);
lean_inc(v_a_2268_);
lean_dec_ref_known(v___x_2266_, 2);
v_doc_2269_ = lean_ctor_get(v_a_2267_, 0);
v_isSharedCheck_2277_ = !lean_is_exclusive(v_a_2267_);
if (v_isSharedCheck_2277_ == 0)
{
lean_object* v_unused_2278_; 
v_unused_2278_ = lean_ctor_get(v_a_2267_, 1);
lean_dec(v_unused_2278_);
v___x_2271_ = v_a_2267_;
v_isShared_2272_ = v_isSharedCheck_2277_;
goto v_resetjp_2270_;
}
else
{
lean_inc(v_doc_2269_);
lean_dec(v_a_2267_);
v___x_2271_ = lean_box(0);
v_isShared_2272_ = v_isSharedCheck_2277_;
goto v_resetjp_2270_;
}
v_resetjp_2270_:
{
lean_object* v___x_2274_; 
if (v_isShared_2272_ == 0)
{
lean_ctor_set(v___x_2271_, 1, v_metaData_2265_);
v___x_2274_ = v___x_2271_;
goto v_reusejp_2273_;
}
else
{
lean_object* v_reuseFailAlloc_2276_; 
v_reuseFailAlloc_2276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2276_, 0, v_doc_2269_);
lean_ctor_set(v_reuseFailAlloc_2276_, 1, v_metaData_2265_);
v___x_2274_ = v_reuseFailAlloc_2276_;
goto v_reusejp_2273_;
}
v_reusejp_2273_:
{
if (v___y_2261_ == 0)
{
v_rawDoc_2255_ = v___x_2274_;
v___y_2256_ = v_a_2268_;
goto v___jp_2254_;
}
else
{
lean_object* v___x_2275_; 
v___x_2275_ = l_Lean_Fmt_TaggedDoc_markMultiLineRaw(v___x_2274_);
v_rawDoc_2255_ = v___x_2275_;
v___y_2256_ = v_a_2268_;
goto v___jp_2254_;
}
}
}
}
else
{
lean_dec(v_metaData_2265_);
return v___x_2266_;
}
}
v___jp_2279_:
{
lean_object* v___x_2283_; 
v___x_2283_ = l_Lean_Fmt_TaggedDoc_nested(v___y_2282_);
v___y_2261_ = v___y_2281_;
v_rawDoc_2262_ = v___x_2283_;
v___y_2263_ = v___y_2280_;
goto v___jp_2260_;
}
v___jp_2284_:
{
lean_object* v_doc_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; 
v_doc_2288_ = lean_ctor_get(v___y_2287_, 0);
lean_inc(v_doc_2288_);
lean_dec_ref(v___y_2287_);
v___x_2289_ = l_Lean_Fmt_Doc_aligned___override___redArg(v_doc_2288_);
v___x_2290_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2289_);
v___y_2261_ = v___y_2286_;
v_rawDoc_2262_ = v___x_2290_;
v___y_2263_ = v___y_2285_;
goto v___jp_2260_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRaw___boxed(lean_object* v_isFallback_2358_, lean_object* v_stx_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_){
_start:
{
uint8_t v_isFallback_boxed_2362_; lean_object* v_res_2363_; 
v_isFallback_boxed_2362_ = lean_unbox(v_isFallback_2358_);
v_res_2363_ = l_Lean_Fmt_fmtRaw(v_isFallback_boxed_2362_, v_stx_2359_, v_a_2360_, v_a_2361_);
lean_dec_ref(v_a_2360_);
return v_res_2363_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3(lean_object* v_arr_2364_, lean_object* v_h_2365_){
_start:
{
lean_object* v___x_2366_; 
v___x_2366_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2364_);
return v___x_2366_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___boxed(lean_object* v_arr_2367_, lean_object* v_h_2368_){
_start:
{
lean_object* v_res_2369_; 
v_res_2369_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3(v_arr_2367_, v_h_2368_);
lean_dec_ref(v_arr_2367_);
return v_res_2369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___lam__0(lean_object* v_a_2370_, lean_object* v_____r_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_){
_start:
{
lean_object* v___x_2374_; lean_object* v___x_2375_; 
v___x_2374_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2374_, 0, v_a_2370_);
v___x_2375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2375_, 0, v___x_2374_);
lean_ctor_set(v___x_2375_, 1, v___y_2373_);
return v___x_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___lam__0___boxed(lean_object* v_a_2376_, lean_object* v_____r_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_){
_start:
{
lean_object* v_res_2380_; 
v_res_2380_ = l_Lean_Fmt_fmtWith___lam__0(v_a_2376_, v_____r_2377_, v___y_2378_, v___y_2379_);
lean_dec_ref(v___y_2378_);
return v_res_2380_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(lean_object* v_a_2381_, lean_object* v_b_2382_, lean_object* v_x_2383_){
_start:
{
if (lean_obj_tag(v_x_2383_) == 0)
{
lean_dec(v_b_2382_);
lean_dec_ref(v_a_2381_);
return v_x_2383_;
}
else
{
lean_object* v_key_2384_; lean_object* v_value_2385_; lean_object* v_tail_2386_; lean_object* v___x_2388_; uint8_t v_isShared_2389_; uint8_t v_isSharedCheck_2398_; 
v_key_2384_ = lean_ctor_get(v_x_2383_, 0);
v_value_2385_ = lean_ctor_get(v_x_2383_, 1);
v_tail_2386_ = lean_ctor_get(v_x_2383_, 2);
v_isSharedCheck_2398_ = !lean_is_exclusive(v_x_2383_);
if (v_isSharedCheck_2398_ == 0)
{
v___x_2388_ = v_x_2383_;
v_isShared_2389_ = v_isSharedCheck_2398_;
goto v_resetjp_2387_;
}
else
{
lean_inc(v_tail_2386_);
lean_inc(v_value_2385_);
lean_inc(v_key_2384_);
lean_dec(v_x_2383_);
v___x_2388_ = lean_box(0);
v_isShared_2389_ = v_isSharedCheck_2398_;
goto v_resetjp_2387_;
}
v_resetjp_2387_:
{
uint8_t v___x_2390_; 
v___x_2390_ = l_Lean_Syntax_instBEqRange_beq(v_key_2384_, v_a_2381_);
if (v___x_2390_ == 0)
{
lean_object* v___x_2391_; lean_object* v___x_2393_; 
v___x_2391_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(v_a_2381_, v_b_2382_, v_tail_2386_);
if (v_isShared_2389_ == 0)
{
lean_ctor_set(v___x_2388_, 2, v___x_2391_);
v___x_2393_ = v___x_2388_;
goto v_reusejp_2392_;
}
else
{
lean_object* v_reuseFailAlloc_2394_; 
v_reuseFailAlloc_2394_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2394_, 0, v_key_2384_);
lean_ctor_set(v_reuseFailAlloc_2394_, 1, v_value_2385_);
lean_ctor_set(v_reuseFailAlloc_2394_, 2, v___x_2391_);
v___x_2393_ = v_reuseFailAlloc_2394_;
goto v_reusejp_2392_;
}
v_reusejp_2392_:
{
return v___x_2393_;
}
}
else
{
lean_object* v___x_2396_; 
lean_dec(v_value_2385_);
lean_dec(v_key_2384_);
if (v_isShared_2389_ == 0)
{
lean_ctor_set(v___x_2388_, 1, v_b_2382_);
lean_ctor_set(v___x_2388_, 0, v_a_2381_);
v___x_2396_ = v___x_2388_;
goto v_reusejp_2395_;
}
else
{
lean_object* v_reuseFailAlloc_2397_; 
v_reuseFailAlloc_2397_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2397_, 0, v_a_2381_);
lean_ctor_set(v_reuseFailAlloc_2397_, 1, v_b_2382_);
lean_ctor_set(v_reuseFailAlloc_2397_, 2, v_tail_2386_);
v___x_2396_ = v_reuseFailAlloc_2397_;
goto v_reusejp_2395_;
}
v_reusejp_2395_:
{
return v___x_2396_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_2399_, lean_object* v_x_2400_){
_start:
{
if (lean_obj_tag(v_x_2400_) == 0)
{
return v_x_2399_;
}
else
{
lean_object* v_key_2401_; lean_object* v_value_2402_; lean_object* v_tail_2403_; lean_object* v___x_2405_; uint8_t v_isShared_2406_; uint8_t v_isSharedCheck_2426_; 
v_key_2401_ = lean_ctor_get(v_x_2400_, 0);
v_value_2402_ = lean_ctor_get(v_x_2400_, 1);
v_tail_2403_ = lean_ctor_get(v_x_2400_, 2);
v_isSharedCheck_2426_ = !lean_is_exclusive(v_x_2400_);
if (v_isSharedCheck_2426_ == 0)
{
v___x_2405_ = v_x_2400_;
v_isShared_2406_ = v_isSharedCheck_2426_;
goto v_resetjp_2404_;
}
else
{
lean_inc(v_tail_2403_);
lean_inc(v_value_2402_);
lean_inc(v_key_2401_);
lean_dec(v_x_2400_);
v___x_2405_ = lean_box(0);
v_isShared_2406_ = v_isSharedCheck_2426_;
goto v_resetjp_2404_;
}
v_resetjp_2404_:
{
lean_object* v___x_2407_; uint64_t v___x_2408_; uint64_t v___x_2409_; uint64_t v___x_2410_; uint64_t v_fold_2411_; uint64_t v___x_2412_; uint64_t v___x_2413_; uint64_t v___x_2414_; size_t v___x_2415_; size_t v___x_2416_; size_t v___x_2417_; size_t v___x_2418_; size_t v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2422_; 
v___x_2407_ = lean_array_get_size(v_x_2399_);
v___x_2408_ = l_Lean_Syntax_instHashableRange_hash(v_key_2401_);
v___x_2409_ = 32ULL;
v___x_2410_ = lean_uint64_shift_right(v___x_2408_, v___x_2409_);
v_fold_2411_ = lean_uint64_xor(v___x_2408_, v___x_2410_);
v___x_2412_ = 16ULL;
v___x_2413_ = lean_uint64_shift_right(v_fold_2411_, v___x_2412_);
v___x_2414_ = lean_uint64_xor(v_fold_2411_, v___x_2413_);
v___x_2415_ = lean_uint64_to_usize(v___x_2414_);
v___x_2416_ = lean_usize_of_nat(v___x_2407_);
v___x_2417_ = ((size_t)1ULL);
v___x_2418_ = lean_usize_sub(v___x_2416_, v___x_2417_);
v___x_2419_ = lean_usize_land(v___x_2415_, v___x_2418_);
v___x_2420_ = lean_array_uget_borrowed(v_x_2399_, v___x_2419_);
lean_inc(v___x_2420_);
if (v_isShared_2406_ == 0)
{
lean_ctor_set(v___x_2405_, 2, v___x_2420_);
v___x_2422_ = v___x_2405_;
goto v_reusejp_2421_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v_key_2401_);
lean_ctor_set(v_reuseFailAlloc_2425_, 1, v_value_2402_);
lean_ctor_set(v_reuseFailAlloc_2425_, 2, v___x_2420_);
v___x_2422_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2421_;
}
v_reusejp_2421_:
{
lean_object* v___x_2423_; 
v___x_2423_ = lean_array_uset(v_x_2399_, v___x_2419_, v___x_2422_);
v_x_2399_ = v___x_2423_;
v_x_2400_ = v_tail_2403_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2427_, lean_object* v_source_2428_, lean_object* v_target_2429_){
_start:
{
lean_object* v___x_2430_; uint8_t v___x_2431_; 
v___x_2430_ = lean_array_get_size(v_source_2428_);
v___x_2431_ = lean_nat_dec_lt(v_i_2427_, v___x_2430_);
if (v___x_2431_ == 0)
{
lean_dec_ref(v_source_2428_);
lean_dec(v_i_2427_);
return v_target_2429_;
}
else
{
lean_object* v_es_2432_; lean_object* v___x_2433_; lean_object* v_source_2434_; lean_object* v_target_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; 
v_es_2432_ = lean_array_fget(v_source_2428_, v_i_2427_);
v___x_2433_ = lean_box(0);
v_source_2434_ = lean_array_fset(v_source_2428_, v_i_2427_, v___x_2433_);
v_target_2435_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(v_target_2429_, v_es_2432_);
v___x_2436_ = lean_unsigned_to_nat(1u);
v___x_2437_ = lean_nat_add(v_i_2427_, v___x_2436_);
lean_dec(v_i_2427_);
v_i_2427_ = v___x_2437_;
v_source_2428_ = v_source_2434_;
v_target_2429_ = v_target_2435_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1___redArg(lean_object* v_data_2439_){
_start:
{
lean_object* v___x_2440_; lean_object* v___x_2441_; lean_object* v_nbuckets_2442_; lean_object* v___x_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; 
v___x_2440_ = lean_array_get_size(v_data_2439_);
v___x_2441_ = lean_unsigned_to_nat(2u);
v_nbuckets_2442_ = lean_nat_mul(v___x_2440_, v___x_2441_);
v___x_2443_ = lean_unsigned_to_nat(0u);
v___x_2444_ = lean_box(0);
v___x_2445_ = lean_mk_array(v_nbuckets_2442_, v___x_2444_);
v___x_2446_ = lean_array_propagate_mark(v_data_2439_, v___x_2445_);
v___x_2447_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(v___x_2443_, v_data_2439_, v___x_2446_);
return v___x_2447_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(lean_object* v_a_2448_, lean_object* v_x_2449_){
_start:
{
if (lean_obj_tag(v_x_2449_) == 0)
{
uint8_t v___x_2450_; 
v___x_2450_ = 0;
return v___x_2450_;
}
else
{
lean_object* v_key_2451_; lean_object* v_tail_2452_; uint8_t v___x_2453_; 
v_key_2451_ = lean_ctor_get(v_x_2449_, 0);
v_tail_2452_ = lean_ctor_get(v_x_2449_, 2);
v___x_2453_ = l_Lean_Syntax_instBEqRange_beq(v_key_2451_, v_a_2448_);
if (v___x_2453_ == 0)
{
v_x_2449_ = v_tail_2452_;
goto _start;
}
else
{
return v___x_2453_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg___boxed(lean_object* v_a_2455_, lean_object* v_x_2456_){
_start:
{
uint8_t v_res_2457_; lean_object* v_r_2458_; 
v_res_2457_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(v_a_2455_, v_x_2456_);
lean_dec(v_x_2456_);
lean_dec_ref(v_a_2455_);
v_r_2458_ = lean_box(v_res_2457_);
return v_r_2458_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(lean_object* v_m_2459_, lean_object* v_a_2460_, lean_object* v_b_2461_){
_start:
{
lean_object* v_size_2462_; lean_object* v_buckets_2463_; lean_object* v___x_2465_; uint8_t v_isShared_2466_; uint8_t v_isSharedCheck_2506_; 
v_size_2462_ = lean_ctor_get(v_m_2459_, 0);
v_buckets_2463_ = lean_ctor_get(v_m_2459_, 1);
v_isSharedCheck_2506_ = !lean_is_exclusive(v_m_2459_);
if (v_isSharedCheck_2506_ == 0)
{
v___x_2465_ = v_m_2459_;
v_isShared_2466_ = v_isSharedCheck_2506_;
goto v_resetjp_2464_;
}
else
{
lean_inc(v_buckets_2463_);
lean_inc(v_size_2462_);
lean_dec(v_m_2459_);
v___x_2465_ = lean_box(0);
v_isShared_2466_ = v_isSharedCheck_2506_;
goto v_resetjp_2464_;
}
v_resetjp_2464_:
{
lean_object* v___x_2467_; uint64_t v___x_2468_; uint64_t v___x_2469_; uint64_t v___x_2470_; uint64_t v_fold_2471_; uint64_t v___x_2472_; uint64_t v___x_2473_; uint64_t v___x_2474_; size_t v___x_2475_; size_t v___x_2476_; size_t v___x_2477_; size_t v___x_2478_; size_t v___x_2479_; lean_object* v_bkt_2480_; uint8_t v___x_2481_; 
v___x_2467_ = lean_array_get_size(v_buckets_2463_);
v___x_2468_ = l_Lean_Syntax_instHashableRange_hash(v_a_2460_);
v___x_2469_ = 32ULL;
v___x_2470_ = lean_uint64_shift_right(v___x_2468_, v___x_2469_);
v_fold_2471_ = lean_uint64_xor(v___x_2468_, v___x_2470_);
v___x_2472_ = 16ULL;
v___x_2473_ = lean_uint64_shift_right(v_fold_2471_, v___x_2472_);
v___x_2474_ = lean_uint64_xor(v_fold_2471_, v___x_2473_);
v___x_2475_ = lean_uint64_to_usize(v___x_2474_);
v___x_2476_ = lean_usize_of_nat(v___x_2467_);
v___x_2477_ = ((size_t)1ULL);
v___x_2478_ = lean_usize_sub(v___x_2476_, v___x_2477_);
v___x_2479_ = lean_usize_land(v___x_2475_, v___x_2478_);
v_bkt_2480_ = lean_array_uget_borrowed(v_buckets_2463_, v___x_2479_);
v___x_2481_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(v_a_2460_, v_bkt_2480_);
if (v___x_2481_ == 0)
{
lean_object* v___x_2482_; lean_object* v_size_x27_2483_; lean_object* v___x_2484_; lean_object* v_buckets_x27_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; uint8_t v___x_2491_; 
v___x_2482_ = lean_unsigned_to_nat(1u);
v_size_x27_2483_ = lean_nat_add(v_size_2462_, v___x_2482_);
lean_dec(v_size_2462_);
lean_inc(v_bkt_2480_);
v___x_2484_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2484_, 0, v_a_2460_);
lean_ctor_set(v___x_2484_, 1, v_b_2461_);
lean_ctor_set(v___x_2484_, 2, v_bkt_2480_);
v_buckets_x27_2485_ = lean_array_uset(v_buckets_2463_, v___x_2479_, v___x_2484_);
v___x_2486_ = lean_unsigned_to_nat(4u);
v___x_2487_ = lean_nat_mul(v_size_x27_2483_, v___x_2486_);
v___x_2488_ = lean_unsigned_to_nat(3u);
v___x_2489_ = lean_nat_div(v___x_2487_, v___x_2488_);
lean_dec(v___x_2487_);
v___x_2490_ = lean_array_get_size(v_buckets_x27_2485_);
v___x_2491_ = lean_nat_dec_le(v___x_2489_, v___x_2490_);
lean_dec(v___x_2489_);
if (v___x_2491_ == 0)
{
lean_object* v_val_2492_; lean_object* v___x_2494_; 
v_val_2492_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1___redArg(v_buckets_x27_2485_);
if (v_isShared_2466_ == 0)
{
lean_ctor_set(v___x_2465_, 1, v_val_2492_);
lean_ctor_set(v___x_2465_, 0, v_size_x27_2483_);
v___x_2494_ = v___x_2465_;
goto v_reusejp_2493_;
}
else
{
lean_object* v_reuseFailAlloc_2495_; 
v_reuseFailAlloc_2495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2495_, 0, v_size_x27_2483_);
lean_ctor_set(v_reuseFailAlloc_2495_, 1, v_val_2492_);
v___x_2494_ = v_reuseFailAlloc_2495_;
goto v_reusejp_2493_;
}
v_reusejp_2493_:
{
return v___x_2494_;
}
}
else
{
lean_object* v___x_2497_; 
if (v_isShared_2466_ == 0)
{
lean_ctor_set(v___x_2465_, 1, v_buckets_x27_2485_);
lean_ctor_set(v___x_2465_, 0, v_size_x27_2483_);
v___x_2497_ = v___x_2465_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v_size_x27_2483_);
lean_ctor_set(v_reuseFailAlloc_2498_, 1, v_buckets_x27_2485_);
v___x_2497_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2496_;
}
v_reusejp_2496_:
{
return v___x_2497_;
}
}
}
else
{
lean_object* v___x_2499_; lean_object* v_buckets_x27_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2504_; 
lean_inc(v_bkt_2480_);
v___x_2499_ = lean_box(0);
v_buckets_x27_2500_ = lean_array_uset(v_buckets_2463_, v___x_2479_, v___x_2499_);
v___x_2501_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(v_a_2460_, v_b_2461_, v_bkt_2480_);
v___x_2502_ = lean_array_uset(v_buckets_x27_2500_, v___x_2479_, v___x_2501_);
if (v_isShared_2466_ == 0)
{
lean_ctor_set(v___x_2465_, 1, v___x_2502_);
v___x_2504_ = v___x_2465_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2505_; 
v_reuseFailAlloc_2505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2505_, 0, v_size_2462_);
lean_ctor_set(v_reuseFailAlloc_2505_, 1, v___x_2502_);
v___x_2504_ = v_reuseFailAlloc_2505_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
return v___x_2504_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith(lean_object* v_f_2507_, lean_object* v_formatterName_2508_, lean_object* v_stx_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_){
_start:
{
lean_object* v___y_2513_; lean_object* v_a_2525_; lean_object* v_a_2526_; lean_object* v___x_2562_; 
lean_inc_ref(v_a_2510_);
lean_inc(v_stx_2509_);
v___x_2562_ = lean_apply_3(v_f_2507_, v_stx_2509_, v_a_2510_, v_a_2511_);
if (lean_obj_tag(v___x_2562_) == 0)
{
lean_object* v_a_2563_; lean_object* v_a_2564_; lean_object* v___x_2565_; 
v_a_2563_ = lean_ctor_get(v___x_2562_, 0);
lean_inc(v_a_2563_);
v_a_2564_ = lean_ctor_get(v___x_2562_, 1);
lean_inc(v_a_2564_);
lean_dec_ref_known(v___x_2562_, 2);
v___x_2565_ = l_Lean_Fmt_TaggedDoc_tag___redArg(v_a_2563_, v_stx_2509_, v_a_2564_);
if (lean_obj_tag(v___x_2565_) == 0)
{
lean_object* v_a_2566_; lean_object* v_a_2567_; lean_object* v___x_2569_; uint8_t v_isShared_2570_; uint8_t v_isSharedCheck_2591_; 
lean_dec(v_stx_2509_);
lean_dec(v_formatterName_2508_);
v_a_2566_ = lean_ctor_get(v___x_2565_, 1);
v_a_2567_ = lean_ctor_get(v___x_2565_, 0);
v_isSharedCheck_2591_ = !lean_is_exclusive(v___x_2565_);
if (v_isSharedCheck_2591_ == 0)
{
v___x_2569_ = v___x_2565_;
v_isShared_2570_ = v_isSharedCheck_2591_;
goto v_resetjp_2568_;
}
else
{
lean_inc(v_a_2566_);
lean_inc(v_a_2567_);
lean_dec(v___x_2565_);
v___x_2569_ = lean_box(0);
v_isShared_2570_ = v_isSharedCheck_2591_;
goto v_resetjp_2568_;
}
v_resetjp_2568_:
{
lean_object* v_toBacktrackableState_2571_; lean_object* v_shareCommonState_2572_; lean_object* v_freshTagId_2573_; lean_object* v_missingFormatters_2574_; lean_object* v_partialFormatters_2575_; lean_object* v_missingChoiceResolutions_2576_; lean_object* v___x_2578_; uint8_t v_isShared_2579_; uint8_t v_isSharedCheck_2590_; 
v_toBacktrackableState_2571_ = lean_ctor_get(v_a_2566_, 0);
v_shareCommonState_2572_ = lean_ctor_get(v_a_2566_, 1);
v_freshTagId_2573_ = lean_ctor_get(v_a_2566_, 2);
v_missingFormatters_2574_ = lean_ctor_get(v_a_2566_, 3);
v_partialFormatters_2575_ = lean_ctor_get(v_a_2566_, 4);
v_missingChoiceResolutions_2576_ = lean_ctor_get(v_a_2566_, 5);
v_isSharedCheck_2590_ = !lean_is_exclusive(v_a_2566_);
if (v_isSharedCheck_2590_ == 0)
{
v___x_2578_ = v_a_2566_;
v_isShared_2579_ = v_isSharedCheck_2590_;
goto v_resetjp_2577_;
}
else
{
lean_inc(v_missingChoiceResolutions_2576_);
lean_inc(v_partialFormatters_2575_);
lean_inc(v_missingFormatters_2574_);
lean_inc(v_freshTagId_2573_);
lean_inc(v_shareCommonState_2572_);
lean_inc(v_toBacktrackableState_2571_);
lean_dec(v_a_2566_);
v___x_2578_ = lean_box(0);
v_isShared_2579_ = v_isSharedCheck_2590_;
goto v_resetjp_2577_;
}
v_resetjp_2577_:
{
lean_object* v___x_2580_; lean_object* v___x_2581_; lean_object* v_fst_2582_; lean_object* v_snd_2583_; lean_object* v___x_2585_; 
v___x_2580_ = l_Lean_ShareCommon_objectFactory;
v___x_2581_ = lean_state_sharecommon(v___x_2580_, v_shareCommonState_2572_, v_a_2567_);
v_fst_2582_ = lean_ctor_get(v___x_2581_, 0);
lean_inc(v_fst_2582_);
v_snd_2583_ = lean_ctor_get(v___x_2581_, 1);
lean_inc(v_snd_2583_);
lean_dec_ref(v___x_2581_);
if (v_isShared_2579_ == 0)
{
lean_ctor_set(v___x_2578_, 1, v_snd_2583_);
v___x_2585_ = v___x_2578_;
goto v_reusejp_2584_;
}
else
{
lean_object* v_reuseFailAlloc_2589_; 
v_reuseFailAlloc_2589_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2589_, 0, v_toBacktrackableState_2571_);
lean_ctor_set(v_reuseFailAlloc_2589_, 1, v_snd_2583_);
lean_ctor_set(v_reuseFailAlloc_2589_, 2, v_freshTagId_2573_);
lean_ctor_set(v_reuseFailAlloc_2589_, 3, v_missingFormatters_2574_);
lean_ctor_set(v_reuseFailAlloc_2589_, 4, v_partialFormatters_2575_);
lean_ctor_set(v_reuseFailAlloc_2589_, 5, v_missingChoiceResolutions_2576_);
v___x_2585_ = v_reuseFailAlloc_2589_;
goto v_reusejp_2584_;
}
v_reusejp_2584_:
{
lean_object* v___x_2587_; 
if (v_isShared_2570_ == 0)
{
lean_ctor_set(v___x_2569_, 1, v___x_2585_);
lean_ctor_set(v___x_2569_, 0, v_fst_2582_);
v___x_2587_ = v___x_2569_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v_fst_2582_);
lean_ctor_set(v_reuseFailAlloc_2588_, 1, v___x_2585_);
v___x_2587_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
return v___x_2587_;
}
}
}
}
}
else
{
lean_object* v_a_2592_; lean_object* v_a_2593_; 
v_a_2592_ = lean_ctor_get(v___x_2565_, 0);
lean_inc(v_a_2592_);
v_a_2593_ = lean_ctor_get(v___x_2565_, 1);
lean_inc(v_a_2593_);
lean_dec_ref_known(v___x_2565_, 2);
v_a_2525_ = v_a_2592_;
v_a_2526_ = v_a_2593_;
goto v___jp_2524_;
}
}
else
{
lean_object* v_a_2594_; lean_object* v_a_2595_; 
v_a_2594_ = lean_ctor_get(v___x_2562_, 0);
lean_inc(v_a_2594_);
v_a_2595_ = lean_ctor_get(v___x_2562_, 1);
lean_inc(v_a_2595_);
lean_dec_ref_known(v___x_2562_, 2);
v_a_2525_ = v_a_2594_;
v_a_2526_ = v_a_2595_;
goto v___jp_2524_;
}
v___jp_2512_:
{
lean_object* v_a_2514_; lean_object* v_a_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2523_; 
v_a_2514_ = lean_ctor_get(v___y_2513_, 0);
v_a_2515_ = lean_ctor_get(v___y_2513_, 1);
v_isSharedCheck_2523_ = !lean_is_exclusive(v___y_2513_);
if (v_isSharedCheck_2523_ == 0)
{
v___x_2517_ = v___y_2513_;
v_isShared_2518_ = v_isSharedCheck_2523_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_a_2515_);
lean_inc(v_a_2514_);
lean_dec(v___y_2513_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2523_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
lean_object* v_a_2519_; lean_object* v___x_2521_; 
v_a_2519_ = lean_ctor_get(v_a_2514_, 0);
lean_inc(v_a_2519_);
lean_dec(v_a_2514_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 0, v_a_2519_);
v___x_2521_ = v___x_2517_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v_a_2519_);
lean_ctor_set(v_reuseFailAlloc_2522_, 1, v_a_2515_);
v___x_2521_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
return v___x_2521_;
}
}
}
v___jp_2524_:
{
if (lean_obj_tag(v_a_2525_) == 0)
{
uint8_t v_err_2527_; 
v_err_2527_ = lean_ctor_get_uint8(v_a_2525_, 0);
if (v_err_2527_ == 0)
{
uint8_t v___x_2528_; lean_object* v___x_2529_; 
lean_dec_ref_known(v_a_2525_, 0);
v___x_2528_ = 1;
lean_inc(v_stx_2509_);
v___x_2529_ = l_Lean_Fmt_fmtRaw(v___x_2528_, v_stx_2509_, v_a_2510_, v_a_2526_);
if (lean_obj_tag(v___x_2529_) == 0)
{
lean_object* v_a_2530_; lean_object* v_a_2531_; lean_object* v___x_2533_; uint8_t v_isShared_2534_; uint8_t v_isSharedCheck_2559_; 
v_a_2530_ = lean_ctor_get(v___x_2529_, 0);
v_a_2531_ = lean_ctor_get(v___x_2529_, 1);
v_isSharedCheck_2559_ = !lean_is_exclusive(v___x_2529_);
if (v_isSharedCheck_2559_ == 0)
{
v___x_2533_ = v___x_2529_;
v_isShared_2534_ = v_isSharedCheck_2559_;
goto v_resetjp_2532_;
}
else
{
lean_inc(v_a_2531_);
lean_inc(v_a_2530_);
lean_dec(v___x_2529_);
v___x_2533_ = lean_box(0);
v_isShared_2534_ = v_isSharedCheck_2559_;
goto v_resetjp_2532_;
}
v_resetjp_2532_:
{
uint8_t v___x_2535_; lean_object* v___x_2536_; 
v___x_2535_ = 0;
v___x_2536_ = l_Lean_Syntax_getRange_x3f(v_stx_2509_, v___x_2535_);
if (lean_obj_tag(v___x_2536_) == 1)
{
lean_object* v_val_2537_; lean_object* v_toBacktrackableState_2538_; lean_object* v_shareCommonState_2539_; lean_object* v_freshTagId_2540_; lean_object* v_missingFormatters_2541_; lean_object* v_partialFormatters_2542_; lean_object* v_missingChoiceResolutions_2543_; lean_object* v___x_2545_; uint8_t v_isShared_2546_; uint8_t v_isSharedCheck_2556_; 
v_val_2537_ = lean_ctor_get(v___x_2536_, 0);
lean_inc(v_val_2537_);
lean_dec_ref_known(v___x_2536_, 1);
v_toBacktrackableState_2538_ = lean_ctor_get(v_a_2531_, 0);
v_shareCommonState_2539_ = lean_ctor_get(v_a_2531_, 1);
v_freshTagId_2540_ = lean_ctor_get(v_a_2531_, 2);
v_missingFormatters_2541_ = lean_ctor_get(v_a_2531_, 3);
v_partialFormatters_2542_ = lean_ctor_get(v_a_2531_, 4);
v_missingChoiceResolutions_2543_ = lean_ctor_get(v_a_2531_, 5);
v_isSharedCheck_2556_ = !lean_is_exclusive(v_a_2531_);
if (v_isSharedCheck_2556_ == 0)
{
v___x_2545_ = v_a_2531_;
v_isShared_2546_ = v_isSharedCheck_2556_;
goto v_resetjp_2544_;
}
else
{
lean_inc(v_missingChoiceResolutions_2543_);
lean_inc(v_partialFormatters_2542_);
lean_inc(v_missingFormatters_2541_);
lean_inc(v_freshTagId_2540_);
lean_inc(v_shareCommonState_2539_);
lean_inc(v_toBacktrackableState_2538_);
lean_dec(v_a_2531_);
v___x_2545_ = lean_box(0);
v_isShared_2546_ = v_isSharedCheck_2556_;
goto v_resetjp_2544_;
}
v_resetjp_2544_:
{
lean_object* v___x_2547_; lean_object* v___x_2549_; 
v___x_2547_ = lean_box(0);
if (v_isShared_2534_ == 0)
{
lean_ctor_set(v___x_2533_, 1, v_formatterName_2508_);
lean_ctor_set(v___x_2533_, 0, v_stx_2509_);
v___x_2549_ = v___x_2533_;
goto v_reusejp_2548_;
}
else
{
lean_object* v_reuseFailAlloc_2555_; 
v_reuseFailAlloc_2555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2555_, 0, v_stx_2509_);
lean_ctor_set(v_reuseFailAlloc_2555_, 1, v_formatterName_2508_);
v___x_2549_ = v_reuseFailAlloc_2555_;
goto v_reusejp_2548_;
}
v_reusejp_2548_:
{
lean_object* v___x_2550_; lean_object* v___x_2552_; 
v___x_2550_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_partialFormatters_2542_, v_val_2537_, v___x_2549_);
if (v_isShared_2546_ == 0)
{
lean_ctor_set(v___x_2545_, 4, v___x_2550_);
v___x_2552_ = v___x_2545_;
goto v_reusejp_2551_;
}
else
{
lean_object* v_reuseFailAlloc_2554_; 
v_reuseFailAlloc_2554_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2554_, 0, v_toBacktrackableState_2538_);
lean_ctor_set(v_reuseFailAlloc_2554_, 1, v_shareCommonState_2539_);
lean_ctor_set(v_reuseFailAlloc_2554_, 2, v_freshTagId_2540_);
lean_ctor_set(v_reuseFailAlloc_2554_, 3, v_missingFormatters_2541_);
lean_ctor_set(v_reuseFailAlloc_2554_, 4, v___x_2550_);
lean_ctor_set(v_reuseFailAlloc_2554_, 5, v_missingChoiceResolutions_2543_);
v___x_2552_ = v_reuseFailAlloc_2554_;
goto v_reusejp_2551_;
}
v_reusejp_2551_:
{
lean_object* v___x_2553_; 
v___x_2553_ = l_Lean_Fmt_fmtWith___lam__0(v_a_2530_, v___x_2547_, v_a_2510_, v___x_2552_);
v___y_2513_ = v___x_2553_;
goto v___jp_2512_;
}
}
}
}
else
{
lean_object* v___x_2557_; lean_object* v___x_2558_; 
lean_dec(v___x_2536_);
lean_del_object(v___x_2533_);
lean_dec(v_stx_2509_);
lean_dec(v_formatterName_2508_);
v___x_2557_ = lean_box(0);
v___x_2558_ = l_Lean_Fmt_fmtWith___lam__0(v_a_2530_, v___x_2557_, v_a_2510_, v_a_2531_);
v___y_2513_ = v___x_2558_;
goto v___jp_2512_;
}
}
}
else
{
lean_dec(v_stx_2509_);
lean_dec(v_formatterName_2508_);
return v___x_2529_;
}
}
else
{
lean_object* v___x_2560_; 
lean_dec(v_stx_2509_);
lean_dec(v_formatterName_2508_);
v___x_2560_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2560_, 0, v_a_2525_);
lean_ctor_set(v___x_2560_, 1, v_a_2526_);
return v___x_2560_;
}
}
else
{
lean_object* v___x_2561_; 
lean_dec(v_stx_2509_);
lean_dec(v_formatterName_2508_);
v___x_2561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2561_, 0, v_a_2525_);
lean_ctor_set(v___x_2561_, 1, v_a_2526_);
return v___x_2561_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___boxed(lean_object* v_f_2596_, lean_object* v_formatterName_2597_, lean_object* v_stx_2598_, lean_object* v_a_2599_, lean_object* v_a_2600_){
_start:
{
lean_object* v_res_2601_; 
v_res_2601_ = l_Lean_Fmt_fmtWith(v_f_2596_, v_formatterName_2597_, v_stx_2598_, v_a_2599_, v_a_2600_);
lean_dec_ref(v_a_2599_);
return v_res_2601_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0(lean_object* v_00_u03b2_2602_, lean_object* v_m_2603_, lean_object* v_a_2604_, lean_object* v_b_2605_){
_start:
{
lean_object* v___x_2606_; 
v___x_2606_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_m_2603_, v_a_2604_, v_b_2605_);
return v___x_2606_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0(lean_object* v_00_u03b2_2607_, lean_object* v_a_2608_, lean_object* v_x_2609_){
_start:
{
uint8_t v___x_2610_; 
v___x_2610_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___redArg(v_a_2608_, v_x_2609_);
return v___x_2610_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2611_, lean_object* v_a_2612_, lean_object* v_x_2613_){
_start:
{
uint8_t v_res_2614_; lean_object* v_r_2615_; 
v_res_2614_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__0(v_00_u03b2_2611_, v_a_2612_, v_x_2613_);
lean_dec(v_x_2613_);
lean_dec_ref(v_a_2612_);
v_r_2615_ = lean_box(v_res_2614_);
return v_r_2615_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1(lean_object* v_00_u03b2_2616_, lean_object* v_data_2617_){
_start:
{
lean_object* v___x_2618_; 
v___x_2618_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1___redArg(v_data_2617_);
return v___x_2618_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2(lean_object* v_00_u03b2_2619_, lean_object* v_a_2620_, lean_object* v_b_2621_, lean_object* v_x_2622_){
_start:
{
lean_object* v___x_2623_; 
v___x_2623_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(v_a_2620_, v_b_2621_, v_x_2622_);
return v___x_2623_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2624_, lean_object* v_i_2625_, lean_object* v_source_2626_, lean_object* v_target_2627_){
_start:
{
lean_object* v___x_2628_; 
v___x_2628_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(v_i_2625_, v_source_2626_, v_target_2627_);
return v___x_2628_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_2629_, lean_object* v_x_2630_, lean_object* v_x_2631_){
_start:
{
lean_object* v___x_2632_; 
v___x_2632_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(v_x_2630_, v_x_2631_);
return v___x_2632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0(lean_object* v_a_2636_, lean_object* v_kind_2637_, lean_object* v_as_2638_, size_t v_sz_2639_, size_t v_i_2640_, lean_object* v_b_2641_){
_start:
{
uint8_t v___x_2642_; 
v___x_2642_ = lean_usize_dec_lt(v_i_2640_, v_sz_2639_);
if (v___x_2642_ == 0)
{
lean_dec(v_kind_2637_);
lean_inc_ref(v_b_2641_);
return v_b_2641_;
}
else
{
lean_object* v_a_2643_; lean_object* v_provider_2644_; lean_object* v___x_2646_; uint8_t v_isShared_2647_; uint8_t v_isSharedCheck_2660_; 
v_a_2643_ = lean_array_uget(v_as_2638_, v_i_2640_);
v_provider_2644_ = lean_ctor_get(v_a_2643_, 1);
v_isSharedCheck_2660_ = !lean_is_exclusive(v_a_2643_);
if (v_isSharedCheck_2660_ == 0)
{
lean_object* v_unused_2661_; 
v_unused_2661_ = lean_ctor_get(v_a_2643_, 0);
lean_dec(v_unused_2661_);
v___x_2646_ = v_a_2643_;
v_isShared_2647_ = v_isSharedCheck_2660_;
goto v_resetjp_2645_;
}
else
{
lean_inc(v_provider_2644_);
lean_dec(v_a_2643_);
v___x_2646_ = lean_box(0);
v_isShared_2647_ = v_isSharedCheck_2660_;
goto v_resetjp_2645_;
}
v_resetjp_2645_:
{
lean_object* v_env_2648_; lean_object* v_opts_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; 
v_env_2648_ = lean_ctor_get(v_a_2636_, 0);
v_opts_2649_ = lean_ctor_get(v_a_2636_, 3);
v___x_2650_ = lean_box(0);
lean_inc(v_kind_2637_);
lean_inc_ref(v_opts_2649_);
lean_inc_ref(v_env_2648_);
v___x_2651_ = lean_apply_3(v_provider_2644_, v_env_2648_, v_opts_2649_, v_kind_2637_);
if (lean_obj_tag(v___x_2651_) == 0)
{
lean_object* v___x_2652_; size_t v___x_2653_; size_t v___x_2654_; 
lean_del_object(v___x_2646_);
v___x_2652_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___closed__0));
v___x_2653_ = ((size_t)1ULL);
v___x_2654_ = lean_usize_add(v_i_2640_, v___x_2653_);
v_i_2640_ = v___x_2654_;
v_b_2641_ = v___x_2652_;
goto _start;
}
else
{
lean_object* v___x_2656_; lean_object* v___x_2658_; 
lean_dec(v_kind_2637_);
v___x_2656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2656_, 0, v___x_2651_);
if (v_isShared_2647_ == 0)
{
lean_ctor_set(v___x_2646_, 1, v___x_2650_);
lean_ctor_set(v___x_2646_, 0, v___x_2656_);
v___x_2658_ = v___x_2646_;
goto v_reusejp_2657_;
}
else
{
lean_object* v_reuseFailAlloc_2659_; 
v_reuseFailAlloc_2659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2659_, 0, v___x_2656_);
lean_ctor_set(v_reuseFailAlloc_2659_, 1, v___x_2650_);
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
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___boxed(lean_object* v_a_2662_, lean_object* v_kind_2663_, lean_object* v_as_2664_, lean_object* v_sz_2665_, lean_object* v_i_2666_, lean_object* v_b_2667_){
_start:
{
size_t v_sz_boxed_2668_; size_t v_i_boxed_2669_; lean_object* v_res_2670_; 
v_sz_boxed_2668_ = lean_unbox_usize(v_sz_2665_);
lean_dec(v_sz_2665_);
v_i_boxed_2669_ = lean_unbox_usize(v_i_2666_);
lean_dec(v_i_2666_);
v_res_2670_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0(v_a_2662_, v_kind_2663_, v_as_2664_, v_sz_boxed_2668_, v_i_boxed_2669_, v_b_2667_);
lean_dec_ref(v_b_2667_);
lean_dec_ref(v_as_2664_);
lean_dec_ref(v_a_2662_);
return v_res_2670_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getFormatterForKind_x3f(lean_object* v_kind_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_){
_start:
{
lean_object* v_env_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; size_t v_sz_2678_; size_t v___x_2679_; lean_object* v___x_2680_; lean_object* v_fst_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2692_; 
v_env_2674_ = lean_ctor_get(v_a_2672_, 0);
v___x_2675_ = l_Lean_Fmt_getFmtProviders(v_env_2674_);
v___x_2676_ = lean_box(0);
v___x_2677_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___closed__0));
v_sz_2678_ = lean_array_size(v___x_2675_);
v___x_2679_ = ((size_t)0ULL);
v___x_2680_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0(v_a_2672_, v_kind_2671_, v___x_2675_, v_sz_2678_, v___x_2679_, v___x_2677_);
lean_dec_ref(v___x_2675_);
v_fst_2681_ = lean_ctor_get(v___x_2680_, 0);
v_isSharedCheck_2692_ = !lean_is_exclusive(v___x_2680_);
if (v_isSharedCheck_2692_ == 0)
{
lean_object* v_unused_2693_; 
v_unused_2693_ = lean_ctor_get(v___x_2680_, 1);
lean_dec(v_unused_2693_);
v___x_2683_ = v___x_2680_;
v_isShared_2684_ = v_isSharedCheck_2692_;
goto v_resetjp_2682_;
}
else
{
lean_inc(v_fst_2681_);
lean_dec(v___x_2680_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2692_;
goto v_resetjp_2682_;
}
v_resetjp_2682_:
{
if (lean_obj_tag(v_fst_2681_) == 0)
{
lean_object* v___x_2686_; 
if (v_isShared_2684_ == 0)
{
lean_ctor_set(v___x_2683_, 1, v_a_2673_);
lean_ctor_set(v___x_2683_, 0, v___x_2676_);
v___x_2686_ = v___x_2683_;
goto v_reusejp_2685_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v___x_2676_);
lean_ctor_set(v_reuseFailAlloc_2687_, 1, v_a_2673_);
v___x_2686_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2685_;
}
v_reusejp_2685_:
{
return v___x_2686_;
}
}
else
{
lean_object* v_val_2688_; lean_object* v___x_2690_; 
v_val_2688_ = lean_ctor_get(v_fst_2681_, 0);
lean_inc(v_val_2688_);
lean_dec_ref_known(v_fst_2681_, 1);
if (v_isShared_2684_ == 0)
{
lean_ctor_set(v___x_2683_, 1, v_a_2673_);
lean_ctor_set(v___x_2683_, 0, v_val_2688_);
v___x_2690_ = v___x_2683_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v_val_2688_);
lean_ctor_set(v_reuseFailAlloc_2691_, 1, v_a_2673_);
v___x_2690_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
return v___x_2690_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getFormatterForKind_x3f___boxed(lean_object* v_kind_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_){
_start:
{
lean_object* v_res_2697_; 
v_res_2697_ = l_Lean_Fmt_getFormatterForKind_x3f(v_kind_2694_, v_a_2695_, v_a_2696_);
lean_dec_ref(v_a_2695_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt(lean_object* v_stx_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_){
_start:
{
switch(lean_obj_tag(v_stx_2698_))
{
case 0:
{
lean_object* v___x_2701_; lean_object* v___x_2702_; 
v___x_2701_ = l_Lean_Fmt_TaggedDoc_failure;
v___x_2702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2702_, 0, v___x_2701_);
lean_ctor_set(v___x_2702_, 1, v_a_2700_);
return v___x_2702_;
}
case 1:
{
lean_object* v_kind_2703_; lean_object* v___x_2704_; lean_object* v_a_2705_; 
lean_inc_ref(v_stx_2698_);
v_kind_2703_ = l_Lean_Syntax_getKind(v_stx_2698_);
lean_inc(v_kind_2703_);
v___x_2704_ = l_Lean_Fmt_getFormatterForKind_x3f(v_kind_2703_, v_a_2699_, v_a_2700_);
v_a_2705_ = lean_ctor_get(v___x_2704_, 0);
if (lean_obj_tag(v_a_2705_) == 1)
{
lean_object* v_val_2706_; lean_object* v_a_2707_; lean_object* v_fst_2708_; lean_object* v_snd_2709_; lean_object* v___x_2710_; 
lean_dec(v_kind_2703_);
v_val_2706_ = lean_ctor_get(v_a_2705_, 0);
lean_inc(v_val_2706_);
v_a_2707_ = lean_ctor_get(v___x_2704_, 1);
lean_inc(v_a_2707_);
lean_dec_ref(v___x_2704_);
v_fst_2708_ = lean_ctor_get(v_val_2706_, 0);
lean_inc(v_fst_2708_);
v_snd_2709_ = lean_ctor_get(v_val_2706_, 1);
lean_inc(v_snd_2709_);
lean_dec(v_val_2706_);
v___x_2710_ = l_Lean_Fmt_fmtWith(v_snd_2709_, v_fst_2708_, v_stx_2698_, v_a_2699_, v_a_2707_);
return v___x_2710_;
}
else
{
lean_object* v_a_2711_; uint8_t v___x_2712_; lean_object* v___x_2713_; 
v_a_2711_ = lean_ctor_get(v___x_2704_, 1);
lean_inc(v_a_2711_);
lean_dec_ref(v___x_2704_);
v___x_2712_ = 1;
lean_inc_ref(v_stx_2698_);
v___x_2713_ = l_Lean_Fmt_fmtRaw(v___x_2712_, v_stx_2698_, v_a_2699_, v_a_2711_);
if (lean_obj_tag(v___x_2713_) == 0)
{
lean_object* v_a_2714_; lean_object* v_a_2715_; uint8_t v___x_2716_; lean_object* v___x_2717_; 
v_a_2714_ = lean_ctor_get(v___x_2713_, 0);
v_a_2715_ = lean_ctor_get(v___x_2713_, 1);
lean_inc(v_a_2715_);
v___x_2716_ = 0;
v___x_2717_ = l_Lean_Syntax_getRange_x3f(v_stx_2698_, v___x_2716_);
lean_dec_ref_known(v_stx_2698_, 3);
if (lean_obj_tag(v___x_2717_) == 1)
{
lean_object* v___x_2719_; uint8_t v_isShared_2720_; uint8_t v_isSharedCheck_2739_; 
lean_inc(v_a_2714_);
v_isSharedCheck_2739_ = !lean_is_exclusive(v___x_2713_);
if (v_isSharedCheck_2739_ == 0)
{
lean_object* v_unused_2740_; lean_object* v_unused_2741_; 
v_unused_2740_ = lean_ctor_get(v___x_2713_, 1);
lean_dec(v_unused_2740_);
v_unused_2741_ = lean_ctor_get(v___x_2713_, 0);
lean_dec(v_unused_2741_);
v___x_2719_ = v___x_2713_;
v_isShared_2720_ = v_isSharedCheck_2739_;
goto v_resetjp_2718_;
}
else
{
lean_dec(v___x_2713_);
v___x_2719_ = lean_box(0);
v_isShared_2720_ = v_isSharedCheck_2739_;
goto v_resetjp_2718_;
}
v_resetjp_2718_:
{
lean_object* v_val_2721_; lean_object* v_toBacktrackableState_2722_; lean_object* v_shareCommonState_2723_; lean_object* v_freshTagId_2724_; lean_object* v_missingFormatters_2725_; lean_object* v_partialFormatters_2726_; lean_object* v_missingChoiceResolutions_2727_; lean_object* v___x_2729_; uint8_t v_isShared_2730_; uint8_t v_isSharedCheck_2738_; 
v_val_2721_ = lean_ctor_get(v___x_2717_, 0);
lean_inc(v_val_2721_);
lean_dec_ref_known(v___x_2717_, 1);
v_toBacktrackableState_2722_ = lean_ctor_get(v_a_2715_, 0);
v_shareCommonState_2723_ = lean_ctor_get(v_a_2715_, 1);
v_freshTagId_2724_ = lean_ctor_get(v_a_2715_, 2);
v_missingFormatters_2725_ = lean_ctor_get(v_a_2715_, 3);
v_partialFormatters_2726_ = lean_ctor_get(v_a_2715_, 4);
v_missingChoiceResolutions_2727_ = lean_ctor_get(v_a_2715_, 5);
v_isSharedCheck_2738_ = !lean_is_exclusive(v_a_2715_);
if (v_isSharedCheck_2738_ == 0)
{
v___x_2729_ = v_a_2715_;
v_isShared_2730_ = v_isSharedCheck_2738_;
goto v_resetjp_2728_;
}
else
{
lean_inc(v_missingChoiceResolutions_2727_);
lean_inc(v_partialFormatters_2726_);
lean_inc(v_missingFormatters_2725_);
lean_inc(v_freshTagId_2724_);
lean_inc(v_shareCommonState_2723_);
lean_inc(v_toBacktrackableState_2722_);
lean_dec(v_a_2715_);
v___x_2729_ = lean_box(0);
v_isShared_2730_ = v_isSharedCheck_2738_;
goto v_resetjp_2728_;
}
v_resetjp_2728_:
{
lean_object* v___x_2731_; lean_object* v___x_2733_; 
v___x_2731_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_missingFormatters_2725_, v_val_2721_, v_kind_2703_);
if (v_isShared_2730_ == 0)
{
lean_ctor_set(v___x_2729_, 3, v___x_2731_);
v___x_2733_ = v___x_2729_;
goto v_reusejp_2732_;
}
else
{
lean_object* v_reuseFailAlloc_2737_; 
v_reuseFailAlloc_2737_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2737_, 0, v_toBacktrackableState_2722_);
lean_ctor_set(v_reuseFailAlloc_2737_, 1, v_shareCommonState_2723_);
lean_ctor_set(v_reuseFailAlloc_2737_, 2, v_freshTagId_2724_);
lean_ctor_set(v_reuseFailAlloc_2737_, 3, v___x_2731_);
lean_ctor_set(v_reuseFailAlloc_2737_, 4, v_partialFormatters_2726_);
lean_ctor_set(v_reuseFailAlloc_2737_, 5, v_missingChoiceResolutions_2727_);
v___x_2733_ = v_reuseFailAlloc_2737_;
goto v_reusejp_2732_;
}
v_reusejp_2732_:
{
lean_object* v___x_2735_; 
if (v_isShared_2720_ == 0)
{
lean_ctor_set(v___x_2719_, 1, v___x_2733_);
v___x_2735_ = v___x_2719_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v_a_2714_);
lean_ctor_set(v_reuseFailAlloc_2736_, 1, v___x_2733_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
}
}
}
else
{
lean_dec(v___x_2717_);
lean_dec(v_a_2715_);
lean_dec(v_kind_2703_);
return v___x_2713_;
}
}
else
{
lean_dec(v_kind_2703_);
lean_dec_ref_known(v_stx_2698_, 3);
return v___x_2713_;
}
}
}
case 2:
{
lean_object* v_val_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; 
v_val_2742_ = lean_ctor_get(v_stx_2698_, 1);
lean_inc_ref(v_val_2742_);
v___x_2743_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(v_val_2742_);
v___x_2744_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_2743_, v_stx_2698_, v_a_2700_);
lean_dec_ref_known(v_stx_2698_, 2);
return v___x_2744_;
}
default: 
{
lean_object* v_rawVal_2745_; lean_object* v_str_2746_; lean_object* v_startPos_2747_; lean_object* v_stopPos_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; 
v_rawVal_2745_ = lean_ctor_get(v_stx_2698_, 1);
v_str_2746_ = lean_ctor_get(v_rawVal_2745_, 0);
v_startPos_2747_ = lean_ctor_get(v_rawVal_2745_, 1);
v_stopPos_2748_ = lean_ctor_get(v_rawVal_2745_, 2);
v___x_2749_ = lean_string_utf8_extract(v_str_2746_, v_startPos_2747_, v_stopPos_2748_);
v___x_2750_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(v___x_2749_);
v___x_2751_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_2750_, v_stx_2698_, v_a_2700_);
lean_dec_ref_known(v_stx_2698_, 4);
return v___x_2751_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt___boxed(lean_object* v_stx_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_){
_start:
{
lean_object* v_res_2755_; 
v_res_2755_ = l_Lean_Fmt_fmt(v_stx_2752_, v_a_2753_, v_a_2754_);
lean_dec_ref(v_a_2753_);
return v_res_2755_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(lean_object* v_x_2756_, lean_object* v_x_2757_){
_start:
{
lean_object* v_aPtr_2758_; lean_object* v_aPtr_2759_; lean_object* v_bPtr_2760_; lean_object* v_bPtr_2761_; size_t v_ptr_2762_; size_t v_ptr_2763_; uint8_t v___x_2764_; 
v_aPtr_2758_ = lean_ctor_get(v_x_2756_, 0);
v_aPtr_2759_ = lean_ctor_get(v_x_2757_, 0);
v_bPtr_2760_ = lean_ctor_get(v_x_2756_, 1);
v_bPtr_2761_ = lean_ctor_get(v_x_2757_, 1);
v_ptr_2762_ = lean_ctor_get_usize(v_aPtr_2758_, 1);
v_ptr_2763_ = lean_ctor_get_usize(v_aPtr_2759_, 1);
v___x_2764_ = lean_usize_dec_eq(v_ptr_2762_, v_ptr_2763_);
if (v___x_2764_ == 0)
{
return v___x_2764_;
}
else
{
size_t v_ptr_2765_; size_t v_ptr_2766_; uint8_t v___x_2767_; 
v_ptr_2765_ = lean_ctor_get_usize(v_bPtr_2760_, 1);
v_ptr_2766_ = lean_ctor_get_usize(v_bPtr_2761_, 1);
v___x_2767_ = lean_usize_dec_eq(v_ptr_2765_, v_ptr_2766_);
return v___x_2767_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9___boxed(lean_object* v_x_2768_, lean_object* v_x_2769_){
_start:
{
uint8_t v_res_2770_; lean_object* v_r_2771_; 
v_res_2770_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_x_2768_, v_x_2769_);
lean_dec_ref(v_x_2769_);
lean_dec_ref(v_x_2768_);
v_r_2771_ = lean_box(v_res_2770_);
return v_r_2771_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(lean_object* v_a_2772_, lean_object* v_b_2773_, lean_object* v_x_2774_){
_start:
{
if (lean_obj_tag(v_x_2774_) == 0)
{
lean_dec(v_b_2773_);
lean_dec_ref(v_a_2772_);
return v_x_2774_;
}
else
{
lean_object* v_key_2775_; lean_object* v_value_2776_; lean_object* v_tail_2777_; lean_object* v___x_2779_; uint8_t v_isShared_2780_; uint8_t v_isSharedCheck_2789_; 
v_key_2775_ = lean_ctor_get(v_x_2774_, 0);
v_value_2776_ = lean_ctor_get(v_x_2774_, 1);
v_tail_2777_ = lean_ctor_get(v_x_2774_, 2);
v_isSharedCheck_2789_ = !lean_is_exclusive(v_x_2774_);
if (v_isSharedCheck_2789_ == 0)
{
v___x_2779_ = v_x_2774_;
v_isShared_2780_ = v_isSharedCheck_2789_;
goto v_resetjp_2778_;
}
else
{
lean_inc(v_tail_2777_);
lean_inc(v_value_2776_);
lean_inc(v_key_2775_);
lean_dec(v_x_2774_);
v___x_2779_ = lean_box(0);
v_isShared_2780_ = v_isSharedCheck_2789_;
goto v_resetjp_2778_;
}
v_resetjp_2778_:
{
uint8_t v___x_2781_; 
v___x_2781_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2775_, v_a_2772_);
if (v___x_2781_ == 0)
{
lean_object* v___x_2782_; lean_object* v___x_2784_; 
v___x_2782_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_2772_, v_b_2773_, v_tail_2777_);
if (v_isShared_2780_ == 0)
{
lean_ctor_set(v___x_2779_, 2, v___x_2782_);
v___x_2784_ = v___x_2779_;
goto v_reusejp_2783_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v_key_2775_);
lean_ctor_set(v_reuseFailAlloc_2785_, 1, v_value_2776_);
lean_ctor_set(v_reuseFailAlloc_2785_, 2, v___x_2782_);
v___x_2784_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2783_;
}
v_reusejp_2783_:
{
return v___x_2784_;
}
}
else
{
lean_object* v___x_2787_; 
lean_dec(v_value_2776_);
lean_dec(v_key_2775_);
if (v_isShared_2780_ == 0)
{
lean_ctor_set(v___x_2779_, 1, v_b_2773_);
lean_ctor_set(v___x_2779_, 0, v_a_2772_);
v___x_2787_ = v___x_2779_;
goto v_reusejp_2786_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v_a_2772_);
lean_ctor_set(v_reuseFailAlloc_2788_, 1, v_b_2773_);
lean_ctor_set(v_reuseFailAlloc_2788_, 2, v_tail_2777_);
v___x_2787_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2786_;
}
v_reusejp_2786_:
{
return v___x_2787_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(lean_object* v_x_2790_, lean_object* v_x_2791_){
_start:
{
if (lean_obj_tag(v_x_2791_) == 0)
{
return v_x_2790_;
}
else
{
lean_object* v_key_2792_; lean_object* v_value_2793_; lean_object* v_tail_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2817_; 
v_key_2792_ = lean_ctor_get(v_x_2791_, 0);
v_value_2793_ = lean_ctor_get(v_x_2791_, 1);
v_tail_2794_ = lean_ctor_get(v_x_2791_, 2);
v_isSharedCheck_2817_ = !lean_is_exclusive(v_x_2791_);
if (v_isSharedCheck_2817_ == 0)
{
v___x_2796_ = v_x_2791_;
v_isShared_2797_ = v_isSharedCheck_2817_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_tail_2794_);
lean_inc(v_value_2793_);
lean_inc(v_key_2792_);
lean_dec(v_x_2791_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2817_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
lean_object* v___x_2798_; uint64_t v___x_2799_; uint64_t v___x_2800_; uint64_t v___x_2801_; uint64_t v_fold_2802_; uint64_t v___x_2803_; uint64_t v___x_2804_; uint64_t v___x_2805_; size_t v___x_2806_; size_t v___x_2807_; size_t v___x_2808_; size_t v___x_2809_; size_t v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2813_; 
v___x_2798_ = lean_array_get_size(v_x_2790_);
v___x_2799_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_key_2792_);
v___x_2800_ = 32ULL;
v___x_2801_ = lean_uint64_shift_right(v___x_2799_, v___x_2800_);
v_fold_2802_ = lean_uint64_xor(v___x_2799_, v___x_2801_);
v___x_2803_ = 16ULL;
v___x_2804_ = lean_uint64_shift_right(v_fold_2802_, v___x_2803_);
v___x_2805_ = lean_uint64_xor(v_fold_2802_, v___x_2804_);
v___x_2806_ = lean_uint64_to_usize(v___x_2805_);
v___x_2807_ = lean_usize_of_nat(v___x_2798_);
v___x_2808_ = ((size_t)1ULL);
v___x_2809_ = lean_usize_sub(v___x_2807_, v___x_2808_);
v___x_2810_ = lean_usize_land(v___x_2806_, v___x_2809_);
v___x_2811_ = lean_array_uget_borrowed(v_x_2790_, v___x_2810_);
lean_inc(v___x_2811_);
if (v_isShared_2797_ == 0)
{
lean_ctor_set(v___x_2796_, 2, v___x_2811_);
v___x_2813_ = v___x_2796_;
goto v_reusejp_2812_;
}
else
{
lean_object* v_reuseFailAlloc_2816_; 
v_reuseFailAlloc_2816_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2816_, 0, v_key_2792_);
lean_ctor_set(v_reuseFailAlloc_2816_, 1, v_value_2793_);
lean_ctor_set(v_reuseFailAlloc_2816_, 2, v___x_2811_);
v___x_2813_ = v_reuseFailAlloc_2816_;
goto v_reusejp_2812_;
}
v_reusejp_2812_:
{
lean_object* v___x_2814_; 
v___x_2814_ = lean_array_uset(v_x_2790_, v___x_2810_, v___x_2813_);
v_x_2790_ = v___x_2814_;
v_x_2791_ = v_tail_2794_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(lean_object* v_i_2818_, lean_object* v_source_2819_, lean_object* v_target_2820_){
_start:
{
lean_object* v___x_2821_; uint8_t v___x_2822_; 
v___x_2821_ = lean_array_get_size(v_source_2819_);
v___x_2822_ = lean_nat_dec_lt(v_i_2818_, v___x_2821_);
if (v___x_2822_ == 0)
{
lean_dec_ref(v_source_2819_);
lean_dec(v_i_2818_);
return v_target_2820_;
}
else
{
lean_object* v_es_2823_; lean_object* v___x_2824_; lean_object* v_source_2825_; lean_object* v_target_2826_; lean_object* v___x_2827_; lean_object* v___x_2828_; 
v_es_2823_ = lean_array_fget(v_source_2819_, v_i_2818_);
v___x_2824_ = lean_box(0);
v_source_2825_ = lean_array_fset(v_source_2819_, v_i_2818_, v___x_2824_);
v_target_2826_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(v_target_2820_, v_es_2823_);
v___x_2827_ = lean_unsigned_to_nat(1u);
v___x_2828_ = lean_nat_add(v_i_2818_, v___x_2827_);
lean_dec(v_i_2818_);
v_i_2818_ = v___x_2828_;
v_source_2819_ = v_source_2825_;
v_target_2820_ = v_target_2826_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(lean_object* v_data_2830_){
_start:
{
lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v_nbuckets_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; 
v___x_2831_ = lean_array_get_size(v_data_2830_);
v___x_2832_ = lean_unsigned_to_nat(2u);
v_nbuckets_2833_ = lean_nat_mul(v___x_2831_, v___x_2832_);
v___x_2834_ = lean_unsigned_to_nat(0u);
v___x_2835_ = lean_box(0);
v___x_2836_ = lean_mk_array(v_nbuckets_2833_, v___x_2835_);
v___x_2837_ = lean_array_propagate_mark(v_data_2830_, v___x_2836_);
v___x_2838_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(v___x_2834_, v_data_2830_, v___x_2837_);
return v___x_2838_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(lean_object* v_a_2839_, lean_object* v_x_2840_){
_start:
{
if (lean_obj_tag(v_x_2840_) == 0)
{
uint8_t v___x_2841_; 
v___x_2841_ = 0;
return v___x_2841_;
}
else
{
lean_object* v_key_2842_; lean_object* v_tail_2843_; uint8_t v___x_2844_; 
v_key_2842_ = lean_ctor_get(v_x_2840_, 0);
v_tail_2843_ = lean_ctor_get(v_x_2840_, 2);
v___x_2844_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2842_, v_a_2839_);
if (v___x_2844_ == 0)
{
v_x_2840_ = v_tail_2843_;
goto _start;
}
else
{
return v___x_2844_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg___boxed(lean_object* v_a_2846_, lean_object* v_x_2847_){
_start:
{
uint8_t v_res_2848_; lean_object* v_r_2849_; 
v_res_2848_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_2846_, v_x_2847_);
lean_dec(v_x_2847_);
lean_dec_ref(v_a_2846_);
v_r_2849_ = lean_box(v_res_2848_);
return v_r_2849_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(lean_object* v_m_2850_, lean_object* v_a_2851_, lean_object* v_b_2852_){
_start:
{
lean_object* v_size_2853_; lean_object* v_buckets_2854_; lean_object* v___x_2856_; uint8_t v_isShared_2857_; uint8_t v_isSharedCheck_2897_; 
v_size_2853_ = lean_ctor_get(v_m_2850_, 0);
v_buckets_2854_ = lean_ctor_get(v_m_2850_, 1);
v_isSharedCheck_2897_ = !lean_is_exclusive(v_m_2850_);
if (v_isSharedCheck_2897_ == 0)
{
v___x_2856_ = v_m_2850_;
v_isShared_2857_ = v_isSharedCheck_2897_;
goto v_resetjp_2855_;
}
else
{
lean_inc(v_buckets_2854_);
lean_inc(v_size_2853_);
lean_dec(v_m_2850_);
v___x_2856_ = lean_box(0);
v_isShared_2857_ = v_isSharedCheck_2897_;
goto v_resetjp_2855_;
}
v_resetjp_2855_:
{
lean_object* v___x_2858_; uint64_t v___x_2859_; uint64_t v___x_2860_; uint64_t v___x_2861_; uint64_t v_fold_2862_; uint64_t v___x_2863_; uint64_t v___x_2864_; uint64_t v___x_2865_; size_t v___x_2866_; size_t v___x_2867_; size_t v___x_2868_; size_t v___x_2869_; size_t v___x_2870_; lean_object* v_bkt_2871_; uint8_t v___x_2872_; 
v___x_2858_ = lean_array_get_size(v_buckets_2854_);
v___x_2859_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_a_2851_);
v___x_2860_ = 32ULL;
v___x_2861_ = lean_uint64_shift_right(v___x_2859_, v___x_2860_);
v_fold_2862_ = lean_uint64_xor(v___x_2859_, v___x_2861_);
v___x_2863_ = 16ULL;
v___x_2864_ = lean_uint64_shift_right(v_fold_2862_, v___x_2863_);
v___x_2865_ = lean_uint64_xor(v_fold_2862_, v___x_2864_);
v___x_2866_ = lean_uint64_to_usize(v___x_2865_);
v___x_2867_ = lean_usize_of_nat(v___x_2858_);
v___x_2868_ = ((size_t)1ULL);
v___x_2869_ = lean_usize_sub(v___x_2867_, v___x_2868_);
v___x_2870_ = lean_usize_land(v___x_2866_, v___x_2869_);
v_bkt_2871_ = lean_array_uget_borrowed(v_buckets_2854_, v___x_2870_);
v___x_2872_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_2851_, v_bkt_2871_);
if (v___x_2872_ == 0)
{
lean_object* v___x_2873_; lean_object* v_size_x27_2874_; lean_object* v___x_2875_; lean_object* v_buckets_x27_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v___x_2881_; uint8_t v___x_2882_; 
v___x_2873_ = lean_unsigned_to_nat(1u);
v_size_x27_2874_ = lean_nat_add(v_size_2853_, v___x_2873_);
lean_dec(v_size_2853_);
lean_inc(v_bkt_2871_);
v___x_2875_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2875_, 0, v_a_2851_);
lean_ctor_set(v___x_2875_, 1, v_b_2852_);
lean_ctor_set(v___x_2875_, 2, v_bkt_2871_);
v_buckets_x27_2876_ = lean_array_uset(v_buckets_2854_, v___x_2870_, v___x_2875_);
v___x_2877_ = lean_unsigned_to_nat(4u);
v___x_2878_ = lean_nat_mul(v_size_x27_2874_, v___x_2877_);
v___x_2879_ = lean_unsigned_to_nat(3u);
v___x_2880_ = lean_nat_div(v___x_2878_, v___x_2879_);
lean_dec(v___x_2878_);
v___x_2881_ = lean_array_get_size(v_buckets_x27_2876_);
v___x_2882_ = lean_nat_dec_le(v___x_2880_, v___x_2881_);
lean_dec(v___x_2880_);
if (v___x_2882_ == 0)
{
lean_object* v_val_2883_; lean_object* v___x_2885_; 
v_val_2883_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(v_buckets_x27_2876_);
if (v_isShared_2857_ == 0)
{
lean_ctor_set(v___x_2856_, 1, v_val_2883_);
lean_ctor_set(v___x_2856_, 0, v_size_x27_2874_);
v___x_2885_ = v___x_2856_;
goto v_reusejp_2884_;
}
else
{
lean_object* v_reuseFailAlloc_2886_; 
v_reuseFailAlloc_2886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2886_, 0, v_size_x27_2874_);
lean_ctor_set(v_reuseFailAlloc_2886_, 1, v_val_2883_);
v___x_2885_ = v_reuseFailAlloc_2886_;
goto v_reusejp_2884_;
}
v_reusejp_2884_:
{
return v___x_2885_;
}
}
else
{
lean_object* v___x_2888_; 
if (v_isShared_2857_ == 0)
{
lean_ctor_set(v___x_2856_, 1, v_buckets_x27_2876_);
lean_ctor_set(v___x_2856_, 0, v_size_x27_2874_);
v___x_2888_ = v___x_2856_;
goto v_reusejp_2887_;
}
else
{
lean_object* v_reuseFailAlloc_2889_; 
v_reuseFailAlloc_2889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2889_, 0, v_size_x27_2874_);
lean_ctor_set(v_reuseFailAlloc_2889_, 1, v_buckets_x27_2876_);
v___x_2888_ = v_reuseFailAlloc_2889_;
goto v_reusejp_2887_;
}
v_reusejp_2887_:
{
return v___x_2888_;
}
}
}
else
{
lean_object* v___x_2890_; lean_object* v_buckets_x27_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; lean_object* v___x_2895_; 
lean_inc(v_bkt_2871_);
v___x_2890_ = lean_box(0);
v_buckets_x27_2891_ = lean_array_uset(v_buckets_2854_, v___x_2870_, v___x_2890_);
v___x_2892_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_2851_, v_b_2852_, v_bkt_2871_);
v___x_2893_ = lean_array_uset(v_buckets_x27_2891_, v___x_2870_, v___x_2892_);
if (v_isShared_2857_ == 0)
{
lean_ctor_set(v___x_2856_, 1, v___x_2893_);
v___x_2895_ = v___x_2856_;
goto v_reusejp_2894_;
}
else
{
lean_object* v_reuseFailAlloc_2896_; 
v_reuseFailAlloc_2896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2896_, 0, v_size_2853_);
lean_ctor_set(v_reuseFailAlloc_2896_, 1, v___x_2893_);
v___x_2895_ = v_reuseFailAlloc_2896_;
goto v_reusejp_2894_;
}
v_reusejp_2894_:
{
return v___x_2895_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(lean_object* v_a_2898_, lean_object* v_x_2899_){
_start:
{
if (lean_obj_tag(v_x_2899_) == 0)
{
lean_object* v___x_2900_; 
v___x_2900_ = lean_box(0);
return v___x_2900_;
}
else
{
lean_object* v_key_2901_; lean_object* v_value_2902_; lean_object* v_tail_2903_; uint8_t v___x_2904_; 
v_key_2901_ = lean_ctor_get(v_x_2899_, 0);
v_value_2902_ = lean_ctor_get(v_x_2899_, 1);
v_tail_2903_ = lean_ctor_get(v_x_2899_, 2);
v___x_2904_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2901_, v_a_2898_);
if (v___x_2904_ == 0)
{
v_x_2899_ = v_tail_2903_;
goto _start;
}
else
{
lean_object* v___x_2906_; 
lean_inc(v_value_2902_);
v___x_2906_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2906_, 0, v_value_2902_);
return v___x_2906_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg___boxed(lean_object* v_a_2907_, lean_object* v_x_2908_){
_start:
{
lean_object* v_res_2909_; 
v_res_2909_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_2907_, v_x_2908_);
lean_dec(v_x_2908_);
lean_dec_ref(v_a_2907_);
return v_res_2909_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(lean_object* v_m_2910_, lean_object* v_a_2911_){
_start:
{
lean_object* v_buckets_2912_; lean_object* v___x_2913_; uint64_t v___x_2914_; uint64_t v___x_2915_; uint64_t v___x_2916_; uint64_t v_fold_2917_; uint64_t v___x_2918_; uint64_t v___x_2919_; uint64_t v___x_2920_; size_t v___x_2921_; size_t v___x_2922_; size_t v___x_2923_; size_t v___x_2924_; size_t v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; 
v_buckets_2912_ = lean_ctor_get(v_m_2910_, 1);
v___x_2913_ = lean_array_get_size(v_buckets_2912_);
v___x_2914_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_a_2911_);
v___x_2915_ = 32ULL;
v___x_2916_ = lean_uint64_shift_right(v___x_2914_, v___x_2915_);
v_fold_2917_ = lean_uint64_xor(v___x_2914_, v___x_2916_);
v___x_2918_ = 16ULL;
v___x_2919_ = lean_uint64_shift_right(v_fold_2917_, v___x_2918_);
v___x_2920_ = lean_uint64_xor(v_fold_2917_, v___x_2919_);
v___x_2921_ = lean_uint64_to_usize(v___x_2920_);
v___x_2922_ = lean_usize_of_nat(v___x_2913_);
v___x_2923_ = ((size_t)1ULL);
v___x_2924_ = lean_usize_sub(v___x_2922_, v___x_2923_);
v___x_2925_ = lean_usize_land(v___x_2921_, v___x_2924_);
v___x_2926_ = lean_array_uget_borrowed(v_buckets_2912_, v___x_2925_);
v___x_2927_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_2911_, v___x_2926_);
return v___x_2927_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_2928_, lean_object* v_a_2929_){
_start:
{
lean_object* v_res_2930_; 
v_res_2930_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_m_2928_, v_a_2929_);
lean_dec_ref(v_a_2929_);
lean_dec_ref(v_m_2928_);
return v_res_2930_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__2(lean_object* v_a_2931_, lean_object* v_b_2932_, lean_object* v_a_2933_){
_start:
{
lean_object* v___y_2935_; lean_object* v_da1_2940_; lean_object* v_da2_2941_; lean_object* v_db1_2942_; lean_object* v_db2_2943_; lean_object* v___y_2944_; lean_object* v_sa_2951_; lean_object* v_sb_2952_; lean_object* v___y_2953_; 
switch(lean_obj_tag(v_a_2931_))
{
case 0:
{
if (lean_obj_tag(v_b_2932_) == 0)
{
uint8_t v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; 
v___x_2961_ = 1;
v___x_2962_ = lean_box(v___x_2961_);
v___x_2963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2963_, 0, v___x_2962_);
lean_ctor_set(v___x_2963_, 1, v_a_2933_);
return v___x_2963_;
}
else
{
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 1:
{
if (lean_obj_tag(v_b_2932_) == 1)
{
lean_object* v_f_2964_; lean_object* v_f_2965_; 
v_f_2964_ = lean_ctor_get(v_a_2931_, 1);
lean_inc_ref(v_f_2964_);
lean_dec_ref_known(v_a_2931_, 2);
v_f_2965_ = lean_ctor_get(v_b_2932_, 1);
lean_inc_ref(v_f_2965_);
lean_dec_ref_known(v_b_2932_, 2);
v_sa_2951_ = v_f_2964_;
v_sb_2952_ = v_f_2965_;
v___y_2953_ = v_a_2933_;
goto v___jp_2950_;
}
else
{
lean_dec_ref_known(v_a_2931_, 2);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 2:
{
if (lean_obj_tag(v_b_2932_) == 2)
{
lean_object* v_s_2966_; lean_object* v_s_2967_; 
v_s_2966_ = lean_ctor_get(v_a_2931_, 1);
lean_inc_ref(v_s_2966_);
lean_dec_ref_known(v_a_2931_, 2);
v_s_2967_ = lean_ctor_get(v_b_2932_, 1);
lean_inc_ref(v_s_2967_);
lean_dec_ref_known(v_b_2932_, 2);
v_sa_2951_ = v_s_2966_;
v_sb_2952_ = v_s_2967_;
v___y_2953_ = v_a_2933_;
goto v___jp_2950_;
}
else
{
lean_dec_ref_known(v_a_2931_, 2);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 3:
{
if (lean_obj_tag(v_b_2932_) == 3)
{
lean_object* v_id_2968_; lean_object* v_d_2969_; lean_object* v_id_2970_; lean_object* v_d_2971_; uint8_t v___x_2972_; 
v_id_2968_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_id_2968_);
v_d_2969_ = lean_ctor_get(v_a_2931_, 2);
lean_inc(v_d_2969_);
lean_dec_ref_known(v_a_2931_, 3);
v_id_2970_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_id_2970_);
v_d_2971_ = lean_ctor_get(v_b_2932_, 2);
lean_inc(v_d_2971_);
lean_dec_ref_known(v_b_2932_, 3);
v___x_2972_ = lean_nat_dec_eq(v_id_2968_, v_id_2970_);
lean_dec(v_id_2970_);
lean_dec(v_id_2968_);
if (v___x_2972_ == 0)
{
lean_object* v___x_2973_; lean_object* v___x_2974_; 
lean_dec(v_d_2971_);
lean_dec(v_d_2969_);
v___x_2973_ = lean_box(v___x_2972_);
v___x_2974_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2974_, 0, v___x_2973_);
lean_ctor_set(v___x_2974_, 1, v_a_2933_);
return v___x_2974_;
}
else
{
lean_object* v___x_2975_; 
v___x_2975_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2969_, v_d_2971_, v_a_2933_);
return v___x_2975_;
}
}
else
{
lean_dec_ref_known(v_a_2931_, 3);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 4:
{
if (lean_obj_tag(v_b_2932_) == 4)
{
lean_object* v_d_2976_; lean_object* v_d_2977_; lean_object* v___x_2978_; 
v_d_2976_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_d_2976_);
lean_dec_ref_known(v_a_2931_, 2);
v_d_2977_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_d_2977_);
lean_dec_ref_known(v_b_2932_, 2);
v___x_2978_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2976_, v_d_2977_, v_a_2933_);
return v___x_2978_;
}
else
{
lean_dec_ref_known(v_a_2931_, 2);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 5:
{
if (lean_obj_tag(v_b_2932_) == 5)
{
lean_object* v_d_2979_; lean_object* v_d_2980_; lean_object* v___x_2981_; 
v_d_2979_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_d_2979_);
lean_dec_ref_known(v_a_2931_, 2);
v_d_2980_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_d_2980_);
lean_dec_ref_known(v_b_2932_, 2);
v___x_2981_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2979_, v_d_2980_, v_a_2933_);
return v___x_2981_;
}
else
{
lean_dec_ref_known(v_a_2931_, 2);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 6:
{
if (lean_obj_tag(v_b_2932_) == 6)
{
lean_object* v_n_2982_; uint8_t v_isCumulative_2983_; lean_object* v_d_2984_; lean_object* v_n_2985_; uint8_t v_isCumulative_2986_; lean_object* v_d_2987_; uint8_t v___x_2988_; 
v_n_2982_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_n_2982_);
v_isCumulative_2983_ = lean_ctor_get_uint8(v_a_2931_, sizeof(void*)*3 + 8);
v_d_2984_ = lean_ctor_get(v_a_2931_, 2);
lean_inc(v_d_2984_);
lean_dec_ref_known(v_a_2931_, 3);
v_n_2985_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_n_2985_);
v_isCumulative_2986_ = lean_ctor_get_uint8(v_b_2932_, sizeof(void*)*3 + 8);
v_d_2987_ = lean_ctor_get(v_b_2932_, 2);
lean_inc(v_d_2987_);
lean_dec_ref_known(v_b_2932_, 3);
v___x_2988_ = lean_nat_dec_eq(v_n_2982_, v_n_2985_);
lean_dec(v_n_2985_);
lean_dec(v_n_2982_);
if (v___x_2988_ == 0)
{
lean_dec(v_d_2987_);
lean_dec(v_d_2984_);
goto v___jp_2957_;
}
else
{
if (v_isCumulative_2986_ == 0)
{
if (v_isCumulative_2983_ == 0)
{
lean_object* v___x_2989_; 
v___x_2989_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2984_, v_d_2987_, v_a_2933_);
return v___x_2989_;
}
else
{
lean_dec(v_d_2987_);
lean_dec(v_d_2984_);
goto v___jp_2957_;
}
}
else
{
if (v_isCumulative_2983_ == 0)
{
lean_dec(v_d_2987_);
lean_dec(v_d_2984_);
goto v___jp_2957_;
}
else
{
lean_object* v___x_2990_; 
v___x_2990_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2984_, v_d_2987_, v_a_2933_);
return v___x_2990_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_2931_, 3);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 7:
{
if (lean_obj_tag(v_b_2932_) == 7)
{
lean_object* v_d_2991_; lean_object* v_d_2992_; lean_object* v___x_2993_; 
v_d_2991_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_d_2991_);
lean_dec_ref_known(v_a_2931_, 2);
v_d_2992_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_d_2992_);
lean_dec_ref_known(v_b_2932_, 2);
v___x_2993_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2991_, v_d_2992_, v_a_2933_);
return v___x_2993_;
}
else
{
lean_dec_ref_known(v_a_2931_, 2);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 8:
{
if (lean_obj_tag(v_b_2932_) == 8)
{
uint8_t v_onlyNonCumulative_2994_; 
v_onlyNonCumulative_2994_ = lean_ctor_get_uint8(v_b_2932_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2994_ == 0)
{
uint8_t v_onlyNonCumulative_2995_; 
v_onlyNonCumulative_2995_ = lean_ctor_get_uint8(v_a_2931_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2995_ == 0)
{
lean_object* v_d_2996_; lean_object* v_d_2997_; lean_object* v___x_2998_; 
v_d_2996_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_d_2996_);
lean_dec_ref_known(v_a_2931_, 2);
v_d_2997_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_d_2997_);
lean_dec_ref_known(v_b_2932_, 2);
v___x_2998_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2996_, v_d_2997_, v_a_2933_);
return v___x_2998_;
}
else
{
lean_object* v___x_2999_; lean_object* v___x_3000_; 
lean_dec_ref_known(v_b_2932_, 2);
lean_dec_ref_known(v_a_2931_, 2);
v___x_2999_ = lean_box(v_onlyNonCumulative_2994_);
v___x_3000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3000_, 0, v___x_2999_);
lean_ctor_set(v___x_3000_, 1, v_a_2933_);
return v___x_3000_;
}
}
else
{
uint8_t v_onlyNonCumulative_3001_; 
v_onlyNonCumulative_3001_ = lean_ctor_get_uint8(v_a_2931_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_3001_ == 0)
{
lean_object* v___x_3002_; lean_object* v___x_3003_; 
lean_dec_ref_known(v_b_2932_, 2);
lean_dec_ref_known(v_a_2931_, 2);
v___x_3002_ = lean_box(v_onlyNonCumulative_3001_);
v___x_3003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3003_, 0, v___x_3002_);
lean_ctor_set(v___x_3003_, 1, v_a_2933_);
return v___x_3003_;
}
else
{
lean_object* v_d_3004_; lean_object* v_d_3005_; lean_object* v___x_3006_; 
v_d_3004_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_d_3004_);
lean_dec_ref_known(v_a_2931_, 2);
v_d_3005_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_d_3005_);
lean_dec_ref_known(v_b_2932_, 2);
v___x_3006_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3004_, v_d_3005_, v_a_2933_);
return v___x_3006_;
}
}
}
else
{
lean_dec_ref_known(v_a_2931_, 2);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 9:
{
if (lean_obj_tag(v_b_2932_) == 9)
{
lean_object* v_d_3007_; lean_object* v_d_3008_; lean_object* v___x_3009_; 
v_d_3007_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_d_3007_);
lean_dec_ref_known(v_a_2931_, 2);
v_d_3008_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_d_3008_);
lean_dec_ref_known(v_b_2932_, 2);
v___x_3009_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3007_, v_d_3008_, v_a_2933_);
return v___x_3009_;
}
else
{
lean_dec_ref_known(v_a_2931_, 2);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 10:
{
if (lean_obj_tag(v_b_2932_) == 10)
{
lean_object* v_d_3010_; lean_object* v_d_3011_; lean_object* v___x_3012_; 
v_d_3010_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_d_3010_);
lean_dec_ref_known(v_a_2931_, 2);
v_d_3011_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_d_3011_);
lean_dec_ref_known(v_b_2932_, 2);
v___x_3012_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3010_, v_d_3011_, v_a_2933_);
return v___x_3012_;
}
else
{
lean_dec_ref_known(v_a_2931_, 2);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 11:
{
if (lean_obj_tag(v_b_2932_) == 11)
{
lean_object* v_d_3013_; lean_object* v_d_3014_; lean_object* v___x_3015_; 
v_d_3013_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_d_3013_);
lean_dec_ref_known(v_a_2931_, 2);
v_d_3014_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_d_3014_);
lean_dec_ref_known(v_b_2932_, 2);
v___x_3015_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3013_, v_d_3014_, v_a_2933_);
return v___x_3015_;
}
else
{
lean_dec_ref_known(v_a_2931_, 2);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 12:
{
if (lean_obj_tag(v_b_2932_) == 12)
{
lean_object* v_p_3016_; lean_object* v_p_3017_; lean_object* v_d_3018_; lean_object* v_d_3019_; lean_object* v_id_3020_; lean_object* v_id_3021_; lean_object* v___x_3023_; uint8_t v_isShared_3024_; uint8_t v_isSharedCheck_3031_; 
v_p_3016_ = lean_ctor_get(v_a_2931_, 1);
lean_inc_ref(v_p_3016_);
v_p_3017_ = lean_ctor_get(v_b_2932_, 1);
lean_inc_ref(v_p_3017_);
v_d_3018_ = lean_ctor_get(v_a_2931_, 2);
lean_inc(v_d_3018_);
lean_dec_ref_known(v_a_2931_, 3);
v_d_3019_ = lean_ctor_get(v_b_2932_, 2);
lean_inc(v_d_3019_);
lean_dec_ref_known(v_b_2932_, 3);
v_id_3020_ = lean_ctor_get(v_p_3016_, 1);
lean_inc(v_id_3020_);
lean_dec_ref(v_p_3016_);
v_id_3021_ = lean_ctor_get(v_p_3017_, 1);
v_isSharedCheck_3031_ = !lean_is_exclusive(v_p_3017_);
if (v_isSharedCheck_3031_ == 0)
{
lean_object* v_unused_3032_; 
v_unused_3032_ = lean_ctor_get(v_p_3017_, 0);
lean_dec(v_unused_3032_);
v___x_3023_ = v_p_3017_;
v_isShared_3024_ = v_isSharedCheck_3031_;
goto v_resetjp_3022_;
}
else
{
lean_inc(v_id_3021_);
lean_dec(v_p_3017_);
v___x_3023_ = lean_box(0);
v_isShared_3024_ = v_isSharedCheck_3031_;
goto v_resetjp_3022_;
}
v_resetjp_3022_:
{
uint8_t v___x_3025_; 
v___x_3025_ = lean_name_eq(v_id_3020_, v_id_3021_);
lean_dec(v_id_3021_);
lean_dec(v_id_3020_);
if (v___x_3025_ == 0)
{
lean_object* v___x_3026_; lean_object* v___x_3028_; 
lean_dec(v_d_3019_);
lean_dec(v_d_3018_);
v___x_3026_ = lean_box(v___x_3025_);
if (v_isShared_3024_ == 0)
{
lean_ctor_set(v___x_3023_, 1, v_a_2933_);
lean_ctor_set(v___x_3023_, 0, v___x_3026_);
v___x_3028_ = v___x_3023_;
goto v_reusejp_3027_;
}
else
{
lean_object* v_reuseFailAlloc_3029_; 
v_reuseFailAlloc_3029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3029_, 0, v___x_3026_);
lean_ctor_set(v_reuseFailAlloc_3029_, 1, v_a_2933_);
v___x_3028_ = v_reuseFailAlloc_3029_;
goto v_reusejp_3027_;
}
v_reusejp_3027_:
{
return v___x_3028_;
}
}
else
{
lean_object* v___x_3030_; 
lean_del_object(v___x_3023_);
v___x_3030_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3018_, v_d_3019_, v_a_2933_);
return v___x_3030_;
}
}
}
else
{
lean_dec_ref_known(v_a_2931_, 3);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 13:
{
if (lean_obj_tag(v_b_2932_) == 13)
{
lean_object* v_cost_3033_; lean_object* v_d_3034_; lean_object* v_cost_3035_; lean_object* v_d_3036_; uint8_t v___x_3037_; 
v_cost_3033_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_cost_3033_);
v_d_3034_ = lean_ctor_get(v_a_2931_, 2);
lean_inc(v_d_3034_);
lean_dec_ref_known(v_a_2931_, 3);
v_cost_3035_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_cost_3035_);
v_d_3036_ = lean_ctor_get(v_b_2932_, 2);
lean_inc(v_d_3036_);
lean_dec_ref_known(v_b_2932_, 3);
v___x_3037_ = l_Lean_Fmt_instBEqDefaultCost_beq___redArg(v_cost_3033_, v_cost_3035_);
lean_dec(v_cost_3035_);
lean_dec(v_cost_3033_);
if (v___x_3037_ == 0)
{
lean_object* v___x_3038_; lean_object* v___x_3039_; 
lean_dec(v_d_3036_);
lean_dec(v_d_3034_);
v___x_3038_ = lean_box(v___x_3037_);
v___x_3039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3039_, 0, v___x_3038_);
lean_ctor_set(v___x_3039_, 1, v_a_2933_);
return v___x_3039_;
}
else
{
lean_object* v___x_3040_; 
v___x_3040_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3034_, v_d_3036_, v_a_2933_);
return v___x_3040_;
}
}
else
{
lean_dec_ref_known(v_a_2931_, 3);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
case 14:
{
if (lean_obj_tag(v_b_2932_) == 14)
{
lean_object* v_a_3041_; lean_object* v_b_3042_; lean_object* v_a_3043_; lean_object* v_b_3044_; 
v_a_3041_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_a_3041_);
v_b_3042_ = lean_ctor_get(v_a_2931_, 2);
lean_inc(v_b_3042_);
lean_dec_ref_known(v_a_2931_, 3);
v_a_3043_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_a_3043_);
v_b_3044_ = lean_ctor_get(v_b_2932_, 2);
lean_inc(v_b_3044_);
lean_dec_ref_known(v_b_2932_, 3);
v_da1_2940_ = v_a_3041_;
v_da2_2941_ = v_b_3042_;
v_db1_2942_ = v_a_3043_;
v_db2_2943_ = v_b_3044_;
v___y_2944_ = v_a_2933_;
goto v___jp_2939_;
}
else
{
lean_dec_ref_known(v_a_2931_, 3);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
default: 
{
if (lean_obj_tag(v_b_2932_) == 15)
{
lean_object* v_a_3045_; lean_object* v_b_3046_; lean_object* v_a_3047_; lean_object* v_b_3048_; 
v_a_3045_ = lean_ctor_get(v_a_2931_, 1);
lean_inc(v_a_3045_);
v_b_3046_ = lean_ctor_get(v_a_2931_, 2);
lean_inc(v_b_3046_);
lean_dec_ref_known(v_a_2931_, 3);
v_a_3047_ = lean_ctor_get(v_b_2932_, 1);
lean_inc(v_a_3047_);
v_b_3048_ = lean_ctor_get(v_b_2932_, 2);
lean_inc(v_b_3048_);
lean_dec_ref_known(v_b_2932_, 3);
v_da1_2940_ = v_a_3045_;
v_da2_2941_ = v_b_3046_;
v_db1_2942_ = v_a_3047_;
v_db2_2943_ = v_b_3048_;
v___y_2944_ = v_a_2933_;
goto v___jp_2939_;
}
else
{
lean_dec_ref_known(v_a_2931_, 3);
lean_dec(v_b_2932_);
v___y_2935_ = v_a_2933_;
goto v___jp_2934_;
}
}
}
v___jp_2934_:
{
uint8_t v___x_2936_; lean_object* v___x_2937_; lean_object* v___x_2938_; 
v___x_2936_ = 0;
v___x_2937_ = lean_box(v___x_2936_);
v___x_2938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2938_, 0, v___x_2937_);
lean_ctor_set(v___x_2938_, 1, v___y_2935_);
return v___x_2938_;
}
v___jp_2939_:
{
lean_object* v___x_2945_; lean_object* v_fst_2946_; uint8_t v___x_2947_; 
v___x_2945_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_da1_2940_, v_db1_2942_, v___y_2944_);
v_fst_2946_ = lean_ctor_get(v___x_2945_, 0);
v___x_2947_ = lean_unbox(v_fst_2946_);
if (v___x_2947_ == 0)
{
lean_dec(v_db2_2943_);
lean_dec(v_da2_2941_);
return v___x_2945_;
}
else
{
lean_object* v_snd_2948_; lean_object* v___x_2949_; 
v_snd_2948_ = lean_ctor_get(v___x_2945_, 1);
lean_inc(v_snd_2948_);
lean_dec_ref(v___x_2945_);
v___x_2949_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_da2_2941_, v_db2_2943_, v_snd_2948_);
return v___x_2949_;
}
}
v___jp_2950_:
{
uint8_t v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; 
v___x_2954_ = lean_string_dec_eq(v_sa_2951_, v_sb_2952_);
lean_dec_ref(v_sb_2952_);
lean_dec_ref(v_sa_2951_);
v___x_2955_ = lean_box(v___x_2954_);
v___x_2956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2956_, 0, v___x_2955_);
lean_ctor_set(v___x_2956_, 1, v___y_2953_);
return v___x_2956_;
}
v___jp_2957_:
{
uint8_t v___x_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; 
v___x_2958_ = 0;
v___x_2959_ = lean_box(v___x_2958_);
v___x_2960_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2960_, 0, v___x_2959_);
lean_ctor_set(v___x_2960_, 1, v_a_2933_);
return v___x_2960_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(lean_object* v_a_3049_, lean_object* v_b_3050_, lean_object* v_a_3051_){
_start:
{
lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v_cacheKey_3054_; lean_object* v___x_3055_; 
lean_inc(v_a_3049_);
v___x_3052_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_3049_);
lean_inc(v_b_3050_);
v___x_3053_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_3050_);
v_cacheKey_3054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cacheKey_3054_, 0, v___x_3052_);
lean_ctor_set(v_cacheKey_3054_, 1, v___x_3053_);
v___x_3055_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_a_3051_, v_cacheKey_3054_);
if (lean_obj_tag(v___x_3055_) == 1)
{
lean_object* v_val_3056_; lean_object* v___x_3057_; 
lean_dec_ref_known(v_cacheKey_3054_, 2);
lean_dec(v_b_3050_);
lean_dec(v_a_3049_);
v_val_3056_ = lean_ctor_get(v___x_3055_, 0);
lean_inc(v_val_3056_);
lean_dec_ref_known(v___x_3055_, 1);
v___x_3057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3057_, 0, v_val_3056_);
lean_ctor_set(v___x_3057_, 1, v_a_3051_);
return v___x_3057_;
}
else
{
lean_object* v___x_3058_; lean_object* v_fst_3059_; lean_object* v_snd_3060_; lean_object* v___x_3062_; uint8_t v_isShared_3063_; uint8_t v_isSharedCheck_3068_; 
lean_dec(v___x_3055_);
v___x_3058_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__2(v_a_3049_, v_b_3050_, v_a_3051_);
v_fst_3059_ = lean_ctor_get(v___x_3058_, 0);
v_snd_3060_ = lean_ctor_get(v___x_3058_, 1);
v_isSharedCheck_3068_ = !lean_is_exclusive(v___x_3058_);
if (v_isSharedCheck_3068_ == 0)
{
v___x_3062_ = v___x_3058_;
v_isShared_3063_ = v_isSharedCheck_3068_;
goto v_resetjp_3061_;
}
else
{
lean_inc(v_snd_3060_);
lean_inc(v_fst_3059_);
lean_dec(v___x_3058_);
v___x_3062_ = lean_box(0);
v_isShared_3063_ = v_isSharedCheck_3068_;
goto v_resetjp_3061_;
}
v_resetjp_3061_:
{
lean_object* v___x_3064_; lean_object* v___x_3066_; 
lean_inc(v_fst_3059_);
v___x_3064_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(v_snd_3060_, v_cacheKey_3054_, v_fst_3059_);
if (v_isShared_3063_ == 0)
{
lean_ctor_set(v___x_3062_, 1, v___x_3064_);
v___x_3066_ = v___x_3062_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3067_; 
v_reuseFailAlloc_3067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3067_, 0, v_fst_3059_);
lean_ctor_set(v_reuseFailAlloc_3067_, 1, v___x_3064_);
v___x_3066_ = v_reuseFailAlloc_3067_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
return v___x_3066_;
}
}
}
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3069_; lean_object* v___x_3070_; lean_object* v___x_3071_; 
v___x_3069_ = lean_box(0);
v___x_3070_ = lean_unsigned_to_nat(16u);
v___x_3071_ = lean_mk_array(v___x_3070_, v___x_3069_);
return v___x_3071_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1(void){
_start:
{
lean_object* v___x_3072_; lean_object* v___x_3073_; lean_object* v___x_3074_; 
v___x_3072_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0, &l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0_once, _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0);
v___x_3073_ = lean_unsigned_to_nat(0u);
v___x_3074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3074_, 0, v___x_3073_);
lean_ctor_set(v___x_3074_, 1, v___x_3072_);
return v___x_3074_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(lean_object* v_a_3075_, lean_object* v_b_3076_){
_start:
{
lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v_fst_3079_; uint8_t v___x_3080_; 
v___x_3077_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1, &l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1_once, _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1);
v___x_3078_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_a_3075_, v_b_3076_, v___x_3077_);
v_fst_3079_ = lean_ctor_get(v___x_3078_, 0);
lean_inc(v_fst_3079_);
lean_dec_ref(v___x_3078_);
v___x_3080_ = lean_unbox(v_fst_3079_);
lean_dec(v_fst_3079_);
return v___x_3080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___boxed(lean_object* v_a_3081_, lean_object* v_b_3082_){
_start:
{
uint8_t v_res_3083_; lean_object* v_r_3084_; 
v_res_3083_ = l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(v_a_3081_, v_b_3082_);
v_r_3084_ = lean_box(v_res_3083_);
return v_r_3084_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__3(lean_object* v_x_3085_, lean_object* v_x_3086_){
_start:
{
if (lean_obj_tag(v_x_3086_) == 0)
{
return v_x_3085_;
}
else
{
lean_object* v_key_3087_; lean_object* v_value_3088_; lean_object* v_tail_3089_; lean_object* v___x_3090_; 
v_key_3087_ = lean_ctor_get(v_x_3086_, 0);
lean_inc(v_key_3087_);
v_value_3088_ = lean_ctor_get(v_x_3086_, 1);
lean_inc(v_value_3088_);
v_tail_3089_ = lean_ctor_get(v_x_3086_, 2);
lean_inc(v_tail_3089_);
lean_dec_ref_known(v_x_3086_, 3);
v___x_3090_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_x_3085_, v_key_3087_, v_value_3088_);
v_x_3085_ = v___x_3090_;
v_x_3086_ = v_tail_3089_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(lean_object* v_as_3092_, size_t v_i_3093_, size_t v_stop_3094_, lean_object* v_b_3095_){
_start:
{
uint8_t v___x_3096_; 
v___x_3096_ = lean_usize_dec_eq(v_i_3093_, v_stop_3094_);
if (v___x_3096_ == 0)
{
lean_object* v___x_3097_; lean_object* v___x_3098_; size_t v___x_3099_; size_t v___x_3100_; 
v___x_3097_ = lean_array_uget_borrowed(v_as_3092_, v_i_3093_);
lean_inc(v___x_3097_);
v___x_3098_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__3(v_b_3095_, v___x_3097_);
v___x_3099_ = ((size_t)1ULL);
v___x_3100_ = lean_usize_add(v_i_3093_, v___x_3099_);
v_i_3093_ = v___x_3100_;
v_b_3095_ = v___x_3098_;
goto _start;
}
else
{
return v_b_3095_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4___boxed(lean_object* v_as_3102_, lean_object* v_i_3103_, lean_object* v_stop_3104_, lean_object* v_b_3105_){
_start:
{
size_t v_i_boxed_3106_; size_t v_stop_boxed_3107_; lean_object* v_res_3108_; 
v_i_boxed_3106_ = lean_unbox_usize(v_i_3103_);
lean_dec(v_i_3103_);
v_stop_boxed_3107_ = lean_unbox_usize(v_stop_3104_);
lean_dec(v_stop_3104_);
v_res_3108_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(v_as_3102_, v_i_boxed_3106_, v_stop_boxed_3107_, v_b_3105_);
lean_dec_ref(v_as_3102_);
return v_res_3108_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__1(lean_object* v_x_3109_, lean_object* v_x_3110_){
_start:
{
if (lean_obj_tag(v_x_3110_) == 0)
{
return v_x_3109_;
}
else
{
lean_object* v_key_3111_; lean_object* v_value_3112_; lean_object* v_tail_3113_; lean_object* v___x_3114_; 
v_key_3111_ = lean_ctor_get(v_x_3110_, 0);
lean_inc(v_key_3111_);
v_value_3112_ = lean_ctor_get(v_x_3110_, 1);
lean_inc(v_value_3112_);
v_tail_3113_ = lean_ctor_get(v_x_3110_, 2);
lean_inc(v_tail_3113_);
lean_dec_ref_known(v_x_3110_, 3);
v___x_3114_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_x_3109_, v_key_3111_, v_value_3112_);
v_x_3109_ = v___x_3114_;
v_x_3110_ = v_tail_3113_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(lean_object* v_as_3116_, size_t v_i_3117_, size_t v_stop_3118_, lean_object* v_b_3119_){
_start:
{
uint8_t v___x_3120_; 
v___x_3120_ = lean_usize_dec_eq(v_i_3117_, v_stop_3118_);
if (v___x_3120_ == 0)
{
lean_object* v___x_3121_; lean_object* v___x_3122_; size_t v___x_3123_; size_t v___x_3124_; 
v___x_3121_ = lean_array_uget_borrowed(v_as_3116_, v_i_3117_);
lean_inc(v___x_3121_);
v___x_3122_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__1(v_b_3119_, v___x_3121_);
v___x_3123_ = ((size_t)1ULL);
v___x_3124_ = lean_usize_add(v_i_3117_, v___x_3123_);
v_i_3117_ = v___x_3124_;
v_b_3119_ = v___x_3122_;
goto _start;
}
else
{
return v_b_3119_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2___boxed(lean_object* v_as_3126_, lean_object* v_i_3127_, lean_object* v_stop_3128_, lean_object* v_b_3129_){
_start:
{
size_t v_i_boxed_3130_; size_t v_stop_boxed_3131_; lean_object* v_res_3132_; 
v_i_boxed_3130_ = lean_unbox_usize(v_i_3127_);
lean_dec(v_i_3127_);
v_stop_boxed_3131_ = lean_unbox_usize(v_stop_3128_);
lean_dec(v_stop_3128_);
v_res_3132_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(v_as_3126_, v_i_boxed_3130_, v_stop_boxed_3131_, v_b_3129_);
lean_dec_ref(v_as_3126_);
return v_res_3132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(lean_object* v_a_3133_, lean_object* v___x_3134_, lean_object* v_as_3135_, size_t v_sz_3136_, size_t v_i_3137_, lean_object* v_b_3138_, lean_object* v___y_3139_, lean_object* v___y_3140_){
_start:
{
lean_object* v_a_3142_; lean_object* v_a_3143_; uint8_t v___x_3147_; 
v___x_3147_ = lean_usize_dec_lt(v_i_3137_, v_sz_3136_);
if (v___x_3147_ == 0)
{
lean_object* v___x_3148_; 
lean_dec_ref(v_a_3133_);
v___x_3148_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3148_, 0, v_b_3138_);
lean_ctor_set(v___x_3148_, 1, v___y_3140_);
return v___x_3148_;
}
else
{
lean_object* v_a_3149_; lean_object* v___x_3150_; 
lean_dec_ref(v___y_3140_);
v_a_3149_ = lean_array_uget_borrowed(v_as_3135_, v_i_3137_);
lean_inc_ref(v_a_3133_);
lean_inc(v_a_3149_);
v___x_3150_ = l_Lean_Fmt_fmt(v_a_3149_, v___y_3139_, v_a_3133_);
if (lean_obj_tag(v___x_3150_) == 0)
{
lean_object* v_snd_3151_; lean_object* v_snd_3152_; lean_object* v_a_3153_; lean_object* v_missingFormatters_3154_; lean_object* v_a_3155_; lean_object* v_fst_3156_; lean_object* v___x_3158_; uint8_t v_isShared_3159_; uint8_t v_isSharedCheck_3250_; 
v_snd_3151_ = lean_ctor_get(v_b_3138_, 1);
lean_inc(v_snd_3151_);
v_snd_3152_ = lean_ctor_get(v_snd_3151_, 1);
lean_inc(v_snd_3152_);
v_a_3153_ = lean_ctor_get(v___x_3150_, 1);
lean_inc(v_a_3153_);
v_missingFormatters_3154_ = lean_ctor_get(v_a_3153_, 3);
lean_inc_ref(v_missingFormatters_3154_);
v_a_3155_ = lean_ctor_get(v___x_3150_, 0);
lean_inc(v_a_3155_);
lean_dec_ref_known(v___x_3150_, 2);
v_fst_3156_ = lean_ctor_get(v_b_3138_, 0);
v_isSharedCheck_3250_ = !lean_is_exclusive(v_b_3138_);
if (v_isSharedCheck_3250_ == 0)
{
lean_object* v_unused_3251_; 
v_unused_3251_ = lean_ctor_get(v_b_3138_, 1);
lean_dec(v_unused_3251_);
v___x_3158_ = v_b_3138_;
v_isShared_3159_ = v_isSharedCheck_3250_;
goto v_resetjp_3157_;
}
else
{
lean_inc(v_fst_3156_);
lean_dec(v_b_3138_);
v___x_3158_ = lean_box(0);
v_isShared_3159_ = v_isSharedCheck_3250_;
goto v_resetjp_3157_;
}
v_resetjp_3157_:
{
lean_object* v_fst_3160_; lean_object* v___x_3162_; uint8_t v_isShared_3163_; uint8_t v_isSharedCheck_3248_; 
v_fst_3160_ = lean_ctor_get(v_snd_3151_, 0);
v_isSharedCheck_3248_ = !lean_is_exclusive(v_snd_3151_);
if (v_isSharedCheck_3248_ == 0)
{
lean_object* v_unused_3249_; 
v_unused_3249_ = lean_ctor_get(v_snd_3151_, 1);
lean_dec(v_unused_3249_);
v___x_3162_ = v_snd_3151_;
v_isShared_3163_ = v_isSharedCheck_3248_;
goto v_resetjp_3161_;
}
else
{
lean_inc(v_fst_3160_);
lean_dec(v_snd_3151_);
v___x_3162_ = lean_box(0);
v_isShared_3163_ = v_isSharedCheck_3248_;
goto v_resetjp_3161_;
}
v_resetjp_3161_:
{
lean_object* v_fst_3164_; lean_object* v_snd_3165_; lean_object* v___x_3167_; uint8_t v_isShared_3168_; uint8_t v_isSharedCheck_3247_; 
v_fst_3164_ = lean_ctor_get(v_snd_3152_, 0);
v_snd_3165_ = lean_ctor_get(v_snd_3152_, 1);
v_isSharedCheck_3247_ = !lean_is_exclusive(v_snd_3152_);
if (v_isSharedCheck_3247_ == 0)
{
v___x_3167_ = v_snd_3152_;
v_isShared_3168_ = v_isSharedCheck_3247_;
goto v_resetjp_3166_;
}
else
{
lean_inc(v_snd_3165_);
lean_inc(v_fst_3164_);
lean_dec(v_snd_3152_);
v___x_3167_ = lean_box(0);
v_isShared_3168_ = v_isSharedCheck_3247_;
goto v_resetjp_3166_;
}
v_resetjp_3166_:
{
lean_object* v_partialFormatters_3169_; lean_object* v_buckets_3170_; lean_object* v___x_3172_; uint8_t v_isShared_3173_; uint8_t v_isSharedCheck_3245_; 
v_partialFormatters_3169_ = lean_ctor_get(v_a_3153_, 4);
v_buckets_3170_ = lean_ctor_get(v_missingFormatters_3154_, 1);
v_isSharedCheck_3245_ = !lean_is_exclusive(v_missingFormatters_3154_);
if (v_isSharedCheck_3245_ == 0)
{
lean_object* v_unused_3246_; 
v_unused_3246_ = lean_ctor_get(v_missingFormatters_3154_, 0);
lean_dec(v_unused_3246_);
v___x_3172_ = v_missingFormatters_3154_;
v_isShared_3173_ = v_isSharedCheck_3245_;
goto v_resetjp_3171_;
}
else
{
lean_inc(v_buckets_3170_);
lean_dec(v_missingFormatters_3154_);
v___x_3172_ = lean_box(0);
v_isShared_3173_ = v_isSharedCheck_3245_;
goto v_resetjp_3171_;
}
v_resetjp_3171_:
{
lean_object* v___x_3174_; uint8_t v_areFormattedAlike_3175_; lean_object* v___y_3177_; lean_object* v___y_3178_; lean_object* v___y_3233_; lean_object* v___x_3240_; uint8_t v___x_3241_; 
v___x_3174_ = lean_unsigned_to_nat(0u);
v_areFormattedAlike_3175_ = lean_nat_dec_eq(v___x_3134_, v___x_3174_);
v___x_3240_ = lean_array_get_size(v_buckets_3170_);
v___x_3241_ = lean_nat_dec_lt(v___x_3174_, v___x_3240_);
if (v___x_3241_ == 0)
{
lean_dec_ref(v_buckets_3170_);
v___y_3233_ = v_fst_3164_;
goto v___jp_3232_;
}
else
{
size_t v___x_3242_; size_t v___x_3243_; lean_object* v___x_3244_; 
v___x_3242_ = ((size_t)0ULL);
v___x_3243_ = lean_usize_of_nat(v___x_3240_);
v___x_3244_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(v_buckets_3170_, v___x_3242_, v___x_3243_, v_fst_3164_);
lean_dec_ref(v_buckets_3170_);
v___y_3233_ = v___x_3244_;
goto v___jp_3232_;
}
v___jp_3176_:
{
uint8_t v___x_3179_; 
lean_inc(v_a_3155_);
v___x_3179_ = l_Lean_Fmt_TaggedDoc_isRawFallback(v_a_3155_);
if (v___x_3179_ == 0)
{
if (lean_obj_tag(v_fst_3156_) == 1)
{
lean_object* v_val_3180_; lean_object* v_fst_3181_; lean_object* v___x_3183_; uint8_t v_isShared_3184_; uint8_t v_isSharedCheck_3207_; 
lean_del_object(v___x_3172_);
lean_del_object(v___x_3158_);
v_val_3180_ = lean_ctor_get(v_fst_3156_, 0);
lean_inc(v_val_3180_);
v_fst_3181_ = lean_ctor_get(v_val_3180_, 0);
v_isSharedCheck_3207_ = !lean_is_exclusive(v_val_3180_);
if (v_isSharedCheck_3207_ == 0)
{
lean_object* v_unused_3208_; 
v_unused_3208_ = lean_ctor_get(v_val_3180_, 1);
lean_dec(v_unused_3208_);
v___x_3183_ = v_val_3180_;
v_isShared_3184_ = v_isSharedCheck_3207_;
goto v_resetjp_3182_;
}
else
{
lean_inc(v_fst_3181_);
lean_dec(v_val_3180_);
v___x_3183_ = lean_box(0);
v_isShared_3184_ = v_isSharedCheck_3207_;
goto v_resetjp_3182_;
}
v_resetjp_3182_:
{
lean_object* v_doc_3185_; lean_object* v_doc_3186_; uint8_t v___x_3187_; 
v_doc_3185_ = lean_ctor_get(v_a_3155_, 0);
lean_inc(v_doc_3185_);
lean_dec(v_a_3155_);
v_doc_3186_ = lean_ctor_get(v_fst_3181_, 0);
lean_inc(v_doc_3186_);
lean_dec(v_fst_3181_);
v___x_3187_ = l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(v_doc_3185_, v_doc_3186_);
if (v___x_3187_ == 0)
{
lean_object* v___x_3189_; 
lean_dec(v_fst_3160_);
if (v_isShared_3184_ == 0)
{
lean_ctor_set(v___x_3183_, 1, v___y_3178_);
lean_ctor_set(v___x_3183_, 0, v___y_3177_);
v___x_3189_ = v___x_3183_;
goto v_reusejp_3188_;
}
else
{
lean_object* v_reuseFailAlloc_3197_; 
v_reuseFailAlloc_3197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3197_, 0, v___y_3177_);
lean_ctor_set(v_reuseFailAlloc_3197_, 1, v___y_3178_);
v___x_3189_ = v_reuseFailAlloc_3197_;
goto v_reusejp_3188_;
}
v_reusejp_3188_:
{
lean_object* v___x_3190_; lean_object* v___x_3192_; 
v___x_3190_ = lean_box(v___x_3179_);
if (v_isShared_3168_ == 0)
{
lean_ctor_set(v___x_3167_, 1, v___x_3189_);
lean_ctor_set(v___x_3167_, 0, v___x_3190_);
v___x_3192_ = v___x_3167_;
goto v_reusejp_3191_;
}
else
{
lean_object* v_reuseFailAlloc_3196_; 
v_reuseFailAlloc_3196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3196_, 0, v___x_3190_);
lean_ctor_set(v_reuseFailAlloc_3196_, 1, v___x_3189_);
v___x_3192_ = v_reuseFailAlloc_3196_;
goto v_reusejp_3191_;
}
v_reusejp_3191_:
{
lean_object* v___x_3194_; 
if (v_isShared_3163_ == 0)
{
lean_ctor_set(v___x_3162_, 1, v___x_3192_);
lean_ctor_set(v___x_3162_, 0, v_fst_3156_);
v___x_3194_ = v___x_3162_;
goto v_reusejp_3193_;
}
else
{
lean_object* v_reuseFailAlloc_3195_; 
v_reuseFailAlloc_3195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3195_, 0, v_fst_3156_);
lean_ctor_set(v_reuseFailAlloc_3195_, 1, v___x_3192_);
v___x_3194_ = v_reuseFailAlloc_3195_;
goto v_reusejp_3193_;
}
v_reusejp_3193_:
{
v_a_3142_ = v___x_3194_;
v_a_3143_ = v_a_3153_;
goto v___jp_3141_;
}
}
}
}
else
{
lean_object* v___x_3199_; 
if (v_isShared_3184_ == 0)
{
lean_ctor_set(v___x_3183_, 1, v___y_3178_);
lean_ctor_set(v___x_3183_, 0, v___y_3177_);
v___x_3199_ = v___x_3183_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v___y_3177_);
lean_ctor_set(v_reuseFailAlloc_3206_, 1, v___y_3178_);
v___x_3199_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
lean_object* v___x_3201_; 
if (v_isShared_3168_ == 0)
{
lean_ctor_set(v___x_3167_, 1, v___x_3199_);
lean_ctor_set(v___x_3167_, 0, v_fst_3160_);
v___x_3201_ = v___x_3167_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3205_; 
v_reuseFailAlloc_3205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3205_, 0, v_fst_3160_);
lean_ctor_set(v_reuseFailAlloc_3205_, 1, v___x_3199_);
v___x_3201_ = v_reuseFailAlloc_3205_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
lean_object* v___x_3203_; 
if (v_isShared_3163_ == 0)
{
lean_ctor_set(v___x_3162_, 1, v___x_3201_);
lean_ctor_set(v___x_3162_, 0, v_fst_3156_);
v___x_3203_ = v___x_3162_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v_fst_3156_);
lean_ctor_set(v_reuseFailAlloc_3204_, 1, v___x_3201_);
v___x_3203_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
v_a_3142_ = v___x_3203_;
v_a_3143_ = v_a_3153_;
goto v___jp_3141_;
}
}
}
}
}
}
else
{
lean_object* v___x_3210_; 
lean_dec(v_fst_3156_);
lean_inc(v_a_3153_);
if (v_isShared_3168_ == 0)
{
lean_ctor_set(v___x_3167_, 1, v_a_3153_);
lean_ctor_set(v___x_3167_, 0, v_a_3155_);
v___x_3210_ = v___x_3167_;
goto v_reusejp_3209_;
}
else
{
lean_object* v_reuseFailAlloc_3221_; 
v_reuseFailAlloc_3221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3221_, 0, v_a_3155_);
lean_ctor_set(v_reuseFailAlloc_3221_, 1, v_a_3153_);
v___x_3210_ = v_reuseFailAlloc_3221_;
goto v_reusejp_3209_;
}
v_reusejp_3209_:
{
lean_object* v___x_3211_; lean_object* v___x_3213_; 
v___x_3211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3211_, 0, v___x_3210_);
if (v_isShared_3163_ == 0)
{
lean_ctor_set(v___x_3162_, 1, v___y_3178_);
lean_ctor_set(v___x_3162_, 0, v___y_3177_);
v___x_3213_ = v___x_3162_;
goto v_reusejp_3212_;
}
else
{
lean_object* v_reuseFailAlloc_3220_; 
v_reuseFailAlloc_3220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3220_, 0, v___y_3177_);
lean_ctor_set(v_reuseFailAlloc_3220_, 1, v___y_3178_);
v___x_3213_ = v_reuseFailAlloc_3220_;
goto v_reusejp_3212_;
}
v_reusejp_3212_:
{
lean_object* v___x_3215_; 
if (v_isShared_3159_ == 0)
{
lean_ctor_set(v___x_3158_, 1, v___x_3213_);
lean_ctor_set(v___x_3158_, 0, v_fst_3160_);
v___x_3215_ = v___x_3158_;
goto v_reusejp_3214_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v_fst_3160_);
lean_ctor_set(v_reuseFailAlloc_3219_, 1, v___x_3213_);
v___x_3215_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3214_;
}
v_reusejp_3214_:
{
lean_object* v___x_3217_; 
if (v_isShared_3173_ == 0)
{
lean_ctor_set(v___x_3172_, 1, v___x_3215_);
lean_ctor_set(v___x_3172_, 0, v___x_3211_);
v___x_3217_ = v___x_3172_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v___x_3211_);
lean_ctor_set(v_reuseFailAlloc_3218_, 1, v___x_3215_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
v_a_3142_ = v___x_3217_;
v_a_3143_ = v_a_3153_;
goto v___jp_3141_;
}
}
}
}
}
}
else
{
lean_object* v___x_3223_; 
lean_del_object(v___x_3172_);
lean_dec(v_fst_3160_);
lean_dec(v_a_3155_);
if (v_isShared_3168_ == 0)
{
lean_ctor_set(v___x_3167_, 1, v___y_3178_);
lean_ctor_set(v___x_3167_, 0, v___y_3177_);
v___x_3223_ = v___x_3167_;
goto v_reusejp_3222_;
}
else
{
lean_object* v_reuseFailAlloc_3231_; 
v_reuseFailAlloc_3231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3231_, 0, v___y_3177_);
lean_ctor_set(v_reuseFailAlloc_3231_, 1, v___y_3178_);
v___x_3223_ = v_reuseFailAlloc_3231_;
goto v_reusejp_3222_;
}
v_reusejp_3222_:
{
lean_object* v___x_3224_; lean_object* v___x_3226_; 
v___x_3224_ = lean_box(v_areFormattedAlike_3175_);
if (v_isShared_3163_ == 0)
{
lean_ctor_set(v___x_3162_, 1, v___x_3223_);
lean_ctor_set(v___x_3162_, 0, v___x_3224_);
v___x_3226_ = v___x_3162_;
goto v_reusejp_3225_;
}
else
{
lean_object* v_reuseFailAlloc_3230_; 
v_reuseFailAlloc_3230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3230_, 0, v___x_3224_);
lean_ctor_set(v_reuseFailAlloc_3230_, 1, v___x_3223_);
v___x_3226_ = v_reuseFailAlloc_3230_;
goto v_reusejp_3225_;
}
v_reusejp_3225_:
{
lean_object* v___x_3228_; 
if (v_isShared_3159_ == 0)
{
lean_ctor_set(v___x_3158_, 1, v___x_3226_);
v___x_3228_ = v___x_3158_;
goto v_reusejp_3227_;
}
else
{
lean_object* v_reuseFailAlloc_3229_; 
v_reuseFailAlloc_3229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3229_, 0, v_fst_3156_);
lean_ctor_set(v_reuseFailAlloc_3229_, 1, v___x_3226_);
v___x_3228_ = v_reuseFailAlloc_3229_;
goto v_reusejp_3227_;
}
v_reusejp_3227_:
{
v_a_3142_ = v___x_3228_;
v_a_3143_ = v_a_3153_;
goto v___jp_3141_;
}
}
}
}
}
v___jp_3232_:
{
lean_object* v_buckets_3234_; lean_object* v___x_3235_; uint8_t v___x_3236_; 
v_buckets_3234_ = lean_ctor_get(v_partialFormatters_3169_, 1);
v___x_3235_ = lean_array_get_size(v_buckets_3234_);
v___x_3236_ = lean_nat_dec_lt(v___x_3174_, v___x_3235_);
if (v___x_3236_ == 0)
{
v___y_3177_ = v___y_3233_;
v___y_3178_ = v_snd_3165_;
goto v___jp_3176_;
}
else
{
size_t v___x_3237_; size_t v___x_3238_; lean_object* v___x_3239_; 
v___x_3237_ = ((size_t)0ULL);
v___x_3238_ = lean_usize_of_nat(v___x_3235_);
v___x_3239_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(v_buckets_3234_, v___x_3237_, v___x_3238_, v_snd_3165_);
v___y_3177_ = v___y_3233_;
v___y_3178_ = v___x_3239_;
goto v___jp_3176_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3252_; lean_object* v_a_3253_; lean_object* v___x_3255_; uint8_t v_isShared_3256_; uint8_t v_isSharedCheck_3260_; 
lean_dec_ref(v_b_3138_);
lean_dec_ref(v_a_3133_);
v_a_3252_ = lean_ctor_get(v___x_3150_, 0);
v_a_3253_ = lean_ctor_get(v___x_3150_, 1);
v_isSharedCheck_3260_ = !lean_is_exclusive(v___x_3150_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3255_ = v___x_3150_;
v_isShared_3256_ = v_isSharedCheck_3260_;
goto v_resetjp_3254_;
}
else
{
lean_inc(v_a_3253_);
lean_inc(v_a_3252_);
lean_dec(v___x_3150_);
v___x_3255_ = lean_box(0);
v_isShared_3256_ = v_isSharedCheck_3260_;
goto v_resetjp_3254_;
}
v_resetjp_3254_:
{
lean_object* v___x_3258_; 
if (v_isShared_3256_ == 0)
{
v___x_3258_ = v___x_3255_;
goto v_reusejp_3257_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v_a_3252_);
lean_ctor_set(v_reuseFailAlloc_3259_, 1, v_a_3253_);
v___x_3258_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3257_;
}
v_reusejp_3257_:
{
return v___x_3258_;
}
}
}
}
v___jp_3141_:
{
size_t v___x_3144_; size_t v___x_3145_; 
v___x_3144_ = ((size_t)1ULL);
v___x_3145_ = lean_usize_add(v_i_3137_, v___x_3144_);
v_i_3137_ = v___x_3145_;
v_b_3138_ = v_a_3142_;
v___y_3140_ = v_a_3143_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5___boxed(lean_object* v_a_3261_, lean_object* v___x_3262_, lean_object* v_as_3263_, lean_object* v_sz_3264_, lean_object* v_i_3265_, lean_object* v_b_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_){
_start:
{
size_t v_sz_boxed_3269_; size_t v_i_boxed_3270_; lean_object* v_res_3271_; 
v_sz_boxed_3269_ = lean_unbox_usize(v_sz_3264_);
lean_dec(v_sz_3264_);
v_i_boxed_3270_ = lean_unbox_usize(v_i_3265_);
lean_dec(v_i_3265_);
v_res_3271_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(v_a_3261_, v___x_3262_, v_as_3263_, v_sz_boxed_3269_, v_i_boxed_3270_, v_b_3266_, v___y_3267_, v___y_3268_);
lean_dec_ref(v___y_3267_);
lean_dec_ref(v_as_3263_);
lean_dec(v___x_3262_);
return v_res_3271_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(size_t v_sz_3272_, size_t v_i_3273_, lean_object* v_bs_3274_){
_start:
{
uint8_t v___x_3275_; 
v___x_3275_ = lean_usize_dec_lt(v_i_3273_, v_sz_3272_);
if (v___x_3275_ == 0)
{
return v_bs_3274_;
}
else
{
lean_object* v_v_3276_; lean_object* v___x_3277_; lean_object* v_bs_x27_3278_; lean_object* v___x_3279_; size_t v___x_3280_; size_t v___x_3281_; lean_object* v___x_3282_; 
v_v_3276_ = lean_array_uget(v_bs_3274_, v_i_3273_);
v___x_3277_ = lean_unsigned_to_nat(0u);
v_bs_x27_3278_ = lean_array_uset(v_bs_3274_, v_i_3273_, v___x_3277_);
v___x_3279_ = l_Lean_Syntax_getKind(v_v_3276_);
v___x_3280_ = ((size_t)1ULL);
v___x_3281_ = lean_usize_add(v_i_3273_, v___x_3280_);
v___x_3282_ = lean_array_uset(v_bs_x27_3278_, v_i_3273_, v___x_3279_);
v_i_3273_ = v___x_3281_;
v_bs_3274_ = v___x_3282_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6___boxed(lean_object* v_sz_3284_, lean_object* v_i_3285_, lean_object* v_bs_3286_){
_start:
{
size_t v_sz_boxed_3287_; size_t v_i_boxed_3288_; lean_object* v_res_3289_; 
v_sz_boxed_3287_ = lean_unbox_usize(v_sz_3284_);
lean_dec(v_sz_3284_);
v_i_boxed_3288_ = lean_unbox_usize(v_i_3285_);
lean_dec(v_i_3285_);
v_res_3289_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(v_sz_boxed_3287_, v_i_boxed_3288_, v_bs_3286_);
return v_res_3289_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode(lean_object* v_choiceStx_3290_, lean_object* v_a_3291_, lean_object* v_a_3292_){
_start:
{
lean_object* v___x_3293_; lean_object* v___x_3294_; uint8_t v_areFormattedAlike_3295_; 
v___x_3293_ = l_Lean_Syntax_getNumArgs(v_choiceStx_3290_);
v___x_3294_ = lean_unsigned_to_nat(0u);
v_areFormattedAlike_3295_ = lean_nat_dec_eq(v___x_3293_, v___x_3294_);
if (v_areFormattedAlike_3295_ == 0)
{
lean_object* v_toBacktrackableState_3296_; lean_object* v_shareCommonState_3297_; lean_object* v_freshTagId_3298_; lean_object* v_missingFormatters_3299_; lean_object* v_partialFormatters_3300_; lean_object* v_missingChoiceResolutions_3301_; uint8_t v_areFormattedAlike_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; size_t v_sz_3309_; size_t v___x_3310_; lean_object* v___x_3311_; 
v_toBacktrackableState_3296_ = lean_ctor_get(v_a_3292_, 0);
lean_inc_ref(v_toBacktrackableState_3296_);
v_shareCommonState_3297_ = lean_ctor_get(v_a_3292_, 1);
lean_inc(v_shareCommonState_3297_);
v_freshTagId_3298_ = lean_ctor_get(v_a_3292_, 2);
lean_inc(v_freshTagId_3298_);
v_missingFormatters_3299_ = lean_ctor_get(v_a_3292_, 3);
v_partialFormatters_3300_ = lean_ctor_get(v_a_3292_, 4);
v_missingChoiceResolutions_3301_ = lean_ctor_get(v_a_3292_, 5);
lean_inc_ref(v_missingChoiceResolutions_3301_);
v_areFormattedAlike_3302_ = 1;
v___x_3303_ = lean_box(0);
v___x_3304_ = l_Lean_Syntax_getArgs(v_choiceStx_3290_);
lean_inc_ref(v_partialFormatters_3300_);
lean_inc_ref(v_missingFormatters_3299_);
v___x_3305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3305_, 0, v_missingFormatters_3299_);
lean_ctor_set(v___x_3305_, 1, v_partialFormatters_3300_);
v___x_3306_ = lean_box(v_areFormattedAlike_3302_);
v___x_3307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3307_, 0, v___x_3306_);
lean_ctor_set(v___x_3307_, 1, v___x_3305_);
v___x_3308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3308_, 0, v___x_3303_);
lean_ctor_set(v___x_3308_, 1, v___x_3307_);
v_sz_3309_ = lean_array_size(v___x_3304_);
v___x_3310_ = ((size_t)0ULL);
lean_inc_ref(v_a_3292_);
v___x_3311_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(v_a_3292_, v___x_3293_, v___x_3304_, v_sz_3309_, v___x_3310_, v___x_3308_, v_a_3291_, v_a_3292_);
lean_dec(v___x_3293_);
if (lean_obj_tag(v___x_3311_) == 0)
{
lean_object* v_a_3312_; lean_object* v___x_3314_; uint8_t v_isShared_3315_; uint8_t v_isSharedCheck_3361_; 
v_a_3312_ = lean_ctor_get(v___x_3311_, 0);
v_isSharedCheck_3361_ = !lean_is_exclusive(v___x_3311_);
if (v_isSharedCheck_3361_ == 0)
{
lean_object* v_unused_3362_; 
v_unused_3362_ = lean_ctor_get(v___x_3311_, 1);
lean_dec(v_unused_3362_);
v___x_3314_ = v___x_3311_;
v_isShared_3315_ = v_isSharedCheck_3361_;
goto v_resetjp_3313_;
}
else
{
lean_inc(v_a_3312_);
lean_dec(v___x_3311_);
v___x_3314_ = lean_box(0);
v_isShared_3315_ = v_isSharedCheck_3361_;
goto v_resetjp_3313_;
}
v_resetjp_3313_:
{
lean_object* v_snd_3316_; lean_object* v_snd_3317_; lean_object* v_fst_3318_; lean_object* v_fst_3319_; lean_object* v_fst_3320_; lean_object* v_snd_3321_; lean_object* v___y_3323_; uint8_t v___x_3354_; 
v_snd_3316_ = lean_ctor_get(v_a_3312_, 1);
lean_inc(v_snd_3316_);
v_snd_3317_ = lean_ctor_get(v_snd_3316_, 1);
lean_inc(v_snd_3317_);
v_fst_3318_ = lean_ctor_get(v_a_3312_, 0);
lean_inc(v_fst_3318_);
lean_dec(v_a_3312_);
v_fst_3319_ = lean_ctor_get(v_snd_3316_, 0);
lean_inc(v_fst_3319_);
lean_dec(v_snd_3316_);
v_fst_3320_ = lean_ctor_get(v_snd_3317_, 0);
lean_inc(v_fst_3320_);
v_snd_3321_ = lean_ctor_get(v_snd_3317_, 1);
lean_inc(v_snd_3321_);
lean_dec(v_snd_3317_);
v___x_3354_ = lean_unbox(v_fst_3319_);
lean_dec(v_fst_3319_);
if (v___x_3354_ == 0)
{
lean_dec(v_fst_3318_);
lean_del_object(v___x_3314_);
v___y_3323_ = v_a_3291_;
goto v___jp_3322_;
}
else
{
if (lean_obj_tag(v_fst_3318_) == 1)
{
lean_object* v_val_3355_; lean_object* v_fst_3356_; lean_object* v_snd_3357_; lean_object* v___x_3359_; 
lean_dec(v_snd_3321_);
lean_dec(v_fst_3320_);
lean_dec_ref(v___x_3304_);
lean_dec_ref(v_missingChoiceResolutions_3301_);
lean_dec(v_freshTagId_3298_);
lean_dec(v_shareCommonState_3297_);
lean_dec_ref(v_toBacktrackableState_3296_);
lean_dec(v_choiceStx_3290_);
v_val_3355_ = lean_ctor_get(v_fst_3318_, 0);
lean_inc(v_val_3355_);
lean_dec_ref_known(v_fst_3318_, 1);
v_fst_3356_ = lean_ctor_get(v_val_3355_, 0);
lean_inc(v_fst_3356_);
v_snd_3357_ = lean_ctor_get(v_val_3355_, 1);
lean_inc(v_snd_3357_);
lean_dec(v_val_3355_);
if (v_isShared_3315_ == 0)
{
lean_ctor_set(v___x_3314_, 1, v_snd_3357_);
lean_ctor_set(v___x_3314_, 0, v_fst_3356_);
v___x_3359_ = v___x_3314_;
goto v_reusejp_3358_;
}
else
{
lean_object* v_reuseFailAlloc_3360_; 
v_reuseFailAlloc_3360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3360_, 0, v_fst_3356_);
lean_ctor_set(v_reuseFailAlloc_3360_, 1, v_snd_3357_);
v___x_3359_ = v_reuseFailAlloc_3360_;
goto v_reusejp_3358_;
}
v_reusejp_3358_:
{
return v___x_3359_;
}
}
else
{
lean_dec(v_fst_3318_);
lean_del_object(v___x_3314_);
v___y_3323_ = v_a_3291_;
goto v___jp_3322_;
}
}
v___jp_3322_:
{
lean_object* v___x_3324_; lean_object* v___x_3325_; 
v___x_3324_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3324_, 0, v_toBacktrackableState_3296_);
lean_ctor_set(v___x_3324_, 1, v_shareCommonState_3297_);
lean_ctor_set(v___x_3324_, 2, v_freshTagId_3298_);
lean_ctor_set(v___x_3324_, 3, v_fst_3320_);
lean_ctor_set(v___x_3324_, 4, v_snd_3321_);
lean_ctor_set(v___x_3324_, 5, v_missingChoiceResolutions_3301_);
lean_inc(v_choiceStx_3290_);
v___x_3325_ = l_Lean_Fmt_fmtRaw(v_areFormattedAlike_3302_, v_choiceStx_3290_, v___y_3323_, v___x_3324_);
if (lean_obj_tag(v___x_3325_) == 0)
{
lean_object* v_a_3326_; lean_object* v_a_3327_; lean_object* v___x_3328_; 
v_a_3326_ = lean_ctor_get(v___x_3325_, 0);
v_a_3327_ = lean_ctor_get(v___x_3325_, 1);
lean_inc(v_a_3327_);
v___x_3328_ = l_Lean_Syntax_getRange_x3f(v_choiceStx_3290_, v_areFormattedAlike_3295_);
lean_dec(v_choiceStx_3290_);
if (lean_obj_tag(v___x_3328_) == 1)
{
lean_object* v___x_3330_; uint8_t v_isShared_3331_; uint8_t v_isSharedCheck_3351_; 
lean_inc(v_a_3326_);
v_isSharedCheck_3351_ = !lean_is_exclusive(v___x_3325_);
if (v_isSharedCheck_3351_ == 0)
{
lean_object* v_unused_3352_; lean_object* v_unused_3353_; 
v_unused_3352_ = lean_ctor_get(v___x_3325_, 1);
lean_dec(v_unused_3352_);
v_unused_3353_ = lean_ctor_get(v___x_3325_, 0);
lean_dec(v_unused_3353_);
v___x_3330_ = v___x_3325_;
v_isShared_3331_ = v_isSharedCheck_3351_;
goto v_resetjp_3329_;
}
else
{
lean_dec(v___x_3325_);
v___x_3330_ = lean_box(0);
v_isShared_3331_ = v_isSharedCheck_3351_;
goto v_resetjp_3329_;
}
v_resetjp_3329_:
{
lean_object* v_val_3332_; lean_object* v_toBacktrackableState_3333_; lean_object* v_shareCommonState_3334_; lean_object* v_freshTagId_3335_; lean_object* v_missingFormatters_3336_; lean_object* v_partialFormatters_3337_; lean_object* v_missingChoiceResolutions_3338_; lean_object* v___x_3340_; uint8_t v_isShared_3341_; uint8_t v_isSharedCheck_3350_; 
v_val_3332_ = lean_ctor_get(v___x_3328_, 0);
lean_inc(v_val_3332_);
lean_dec_ref_known(v___x_3328_, 1);
v_toBacktrackableState_3333_ = lean_ctor_get(v_a_3327_, 0);
v_shareCommonState_3334_ = lean_ctor_get(v_a_3327_, 1);
v_freshTagId_3335_ = lean_ctor_get(v_a_3327_, 2);
v_missingFormatters_3336_ = lean_ctor_get(v_a_3327_, 3);
v_partialFormatters_3337_ = lean_ctor_get(v_a_3327_, 4);
v_missingChoiceResolutions_3338_ = lean_ctor_get(v_a_3327_, 5);
v_isSharedCheck_3350_ = !lean_is_exclusive(v_a_3327_);
if (v_isSharedCheck_3350_ == 0)
{
v___x_3340_ = v_a_3327_;
v_isShared_3341_ = v_isSharedCheck_3350_;
goto v_resetjp_3339_;
}
else
{
lean_inc(v_missingChoiceResolutions_3338_);
lean_inc(v_partialFormatters_3337_);
lean_inc(v_missingFormatters_3336_);
lean_inc(v_freshTagId_3335_);
lean_inc(v_shareCommonState_3334_);
lean_inc(v_toBacktrackableState_3333_);
lean_dec(v_a_3327_);
v___x_3340_ = lean_box(0);
v_isShared_3341_ = v_isSharedCheck_3350_;
goto v_resetjp_3339_;
}
v_resetjp_3339_:
{
lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3345_; 
v___x_3342_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(v_sz_3309_, v___x_3310_, v___x_3304_);
v___x_3343_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_missingChoiceResolutions_3338_, v_val_3332_, v___x_3342_);
if (v_isShared_3341_ == 0)
{
lean_ctor_set(v___x_3340_, 5, v___x_3343_);
v___x_3345_ = v___x_3340_;
goto v_reusejp_3344_;
}
else
{
lean_object* v_reuseFailAlloc_3349_; 
v_reuseFailAlloc_3349_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3349_, 0, v_toBacktrackableState_3333_);
lean_ctor_set(v_reuseFailAlloc_3349_, 1, v_shareCommonState_3334_);
lean_ctor_set(v_reuseFailAlloc_3349_, 2, v_freshTagId_3335_);
lean_ctor_set(v_reuseFailAlloc_3349_, 3, v_missingFormatters_3336_);
lean_ctor_set(v_reuseFailAlloc_3349_, 4, v_partialFormatters_3337_);
lean_ctor_set(v_reuseFailAlloc_3349_, 5, v___x_3343_);
v___x_3345_ = v_reuseFailAlloc_3349_;
goto v_reusejp_3344_;
}
v_reusejp_3344_:
{
lean_object* v___x_3347_; 
if (v_isShared_3331_ == 0)
{
lean_ctor_set(v___x_3330_, 1, v___x_3345_);
v___x_3347_ = v___x_3330_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3348_; 
v_reuseFailAlloc_3348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3348_, 0, v_a_3326_);
lean_ctor_set(v_reuseFailAlloc_3348_, 1, v___x_3345_);
v___x_3347_ = v_reuseFailAlloc_3348_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
return v___x_3347_;
}
}
}
}
}
else
{
lean_dec(v___x_3328_);
lean_dec(v_a_3327_);
lean_dec_ref(v___x_3304_);
return v___x_3325_;
}
}
else
{
lean_dec_ref(v___x_3304_);
lean_dec(v_choiceStx_3290_);
return v___x_3325_;
}
}
}
}
else
{
lean_object* v_a_3363_; lean_object* v_a_3364_; lean_object* v___x_3366_; uint8_t v_isShared_3367_; uint8_t v_isSharedCheck_3371_; 
lean_dec_ref(v___x_3304_);
lean_dec_ref(v_missingChoiceResolutions_3301_);
lean_dec(v_freshTagId_3298_);
lean_dec(v_shareCommonState_3297_);
lean_dec_ref(v_toBacktrackableState_3296_);
lean_dec(v_choiceStx_3290_);
v_a_3363_ = lean_ctor_get(v___x_3311_, 0);
v_a_3364_ = lean_ctor_get(v___x_3311_, 1);
v_isSharedCheck_3371_ = !lean_is_exclusive(v___x_3311_);
if (v_isSharedCheck_3371_ == 0)
{
v___x_3366_ = v___x_3311_;
v_isShared_3367_ = v_isSharedCheck_3371_;
goto v_resetjp_3365_;
}
else
{
lean_inc(v_a_3364_);
lean_inc(v_a_3363_);
lean_dec(v___x_3311_);
v___x_3366_ = lean_box(0);
v_isShared_3367_ = v_isSharedCheck_3371_;
goto v_resetjp_3365_;
}
v_resetjp_3365_:
{
lean_object* v___x_3369_; 
if (v_isShared_3367_ == 0)
{
v___x_3369_ = v___x_3366_;
goto v_reusejp_3368_;
}
else
{
lean_object* v_reuseFailAlloc_3370_; 
v_reuseFailAlloc_3370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3370_, 0, v_a_3363_);
lean_ctor_set(v_reuseFailAlloc_3370_, 1, v_a_3364_);
v___x_3369_ = v_reuseFailAlloc_3370_;
goto v_reusejp_3368_;
}
v_reusejp_3368_:
{
return v___x_3369_;
}
}
}
}
else
{
lean_object* v___x_3372_; lean_object* v___x_3373_; 
lean_dec(v___x_3293_);
v___x_3372_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_3373_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_3372_, v_choiceStx_3290_, v_a_3292_);
lean_dec(v_choiceStx_3290_);
return v___x_3373_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode___boxed(lean_object* v_choiceStx_3374_, lean_object* v_a_3375_, lean_object* v_a_3376_){
_start:
{
lean_object* v_res_3377_; 
v_res_3377_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode(v_choiceStx_3374_, v_a_3375_, v_a_3376_);
lean_dec_ref(v_a_3375_);
return v_res_3377_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3378_, lean_object* v_m_3379_, lean_object* v_a_3380_){
_start:
{
lean_object* v___x_3381_; 
v___x_3381_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_m_3379_, v_a_3380_);
return v___x_3381_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3382_, lean_object* v_m_3383_, lean_object* v_a_3384_){
_start:
{
lean_object* v_res_3385_; 
v_res_3385_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1(v_00_u03b2_3382_, v_m_3383_, v_a_3384_);
lean_dec_ref(v_a_3384_);
lean_dec_ref(v_m_3383_);
return v_res_3385_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_3386_, lean_object* v_m_3387_, lean_object* v_a_3388_, lean_object* v_b_3389_){
_start:
{
lean_object* v___x_3390_; 
v___x_3390_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(v_m_3387_, v_a_3388_, v_b_3389_);
return v___x_3390_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8(lean_object* v_00_u03b2_3391_, lean_object* v_a_3392_, lean_object* v_x_3393_){
_start:
{
lean_object* v___x_3394_; 
v___x_3394_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_3392_, v_x_3393_);
return v___x_3394_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___boxed(lean_object* v_00_u03b2_3395_, lean_object* v_a_3396_, lean_object* v_x_3397_){
_start:
{
lean_object* v_res_3398_; 
v_res_3398_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8(v_00_u03b2_3395_, v_a_3396_, v_x_3397_);
lean_dec(v_x_3397_);
lean_dec_ref(v_a_3396_);
return v_res_3398_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11(lean_object* v_00_u03b2_3399_, lean_object* v_a_3400_, lean_object* v_x_3401_){
_start:
{
uint8_t v___x_3402_; 
v___x_3402_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_3400_, v_x_3401_);
return v___x_3402_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___boxed(lean_object* v_00_u03b2_3403_, lean_object* v_a_3404_, lean_object* v_x_3405_){
_start:
{
uint8_t v_res_3406_; lean_object* v_r_3407_; 
v_res_3406_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11(v_00_u03b2_3403_, v_a_3404_, v_x_3405_);
lean_dec(v_x_3405_);
lean_dec_ref(v_a_3404_);
v_r_3407_ = lean_box(v_res_3406_);
return v_r_3407_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12(lean_object* v_00_u03b2_3408_, lean_object* v_data_3409_){
_start:
{
lean_object* v___x_3410_; 
v___x_3410_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(v_data_3409_);
return v___x_3410_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13(lean_object* v_00_u03b2_3411_, lean_object* v_a_3412_, lean_object* v_b_3413_, lean_object* v_x_3414_){
_start:
{
lean_object* v___x_3415_; 
v___x_3415_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_3412_, v_b_3413_, v_x_3414_);
return v___x_3415_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14(lean_object* v_00_u03b2_3416_, lean_object* v_i_3417_, lean_object* v_source_3418_, lean_object* v_target_3419_){
_start:
{
lean_object* v___x_3420_; 
v___x_3420_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(v_i_3417_, v_source_3418_, v_target_3419_);
return v___x_3420_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15(lean_object* v_00_u03b2_3421_, lean_object* v_x_3422_, lean_object* v_x_3423_){
_start:
{
lean_object* v___x_3424_; 
v___x_3424_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(v_x_3422_, v_x_3423_);
return v___x_3424_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(size_t v_sz_3425_, size_t v_i_3426_, lean_object* v_bs_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_){
_start:
{
uint8_t v___x_3430_; 
v___x_3430_ = lean_usize_dec_lt(v_i_3426_, v_sz_3425_);
if (v___x_3430_ == 0)
{
lean_object* v___x_3431_; 
v___x_3431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3431_, 0, v_bs_3427_);
lean_ctor_set(v___x_3431_, 1, v___y_3429_);
return v___x_3431_;
}
else
{
lean_object* v_v_3432_; lean_object* v___x_3433_; 
v_v_3432_ = lean_array_uget_borrowed(v_bs_3427_, v_i_3426_);
lean_inc(v_v_3432_);
v___x_3433_ = l_Lean_Fmt_fmt(v_v_3432_, v___y_3428_, v___y_3429_);
if (lean_obj_tag(v___x_3433_) == 0)
{
lean_object* v_a_3434_; lean_object* v_a_3435_; lean_object* v___x_3436_; lean_object* v_bs_x27_3437_; size_t v___x_3438_; size_t v___x_3439_; lean_object* v___x_3440_; 
v_a_3434_ = lean_ctor_get(v___x_3433_, 0);
lean_inc(v_a_3434_);
v_a_3435_ = lean_ctor_get(v___x_3433_, 1);
lean_inc(v_a_3435_);
lean_dec_ref_known(v___x_3433_, 2);
v___x_3436_ = lean_unsigned_to_nat(0u);
v_bs_x27_3437_ = lean_array_uset(v_bs_3427_, v_i_3426_, v___x_3436_);
v___x_3438_ = ((size_t)1ULL);
v___x_3439_ = lean_usize_add(v_i_3426_, v___x_3438_);
v___x_3440_ = lean_array_uset(v_bs_x27_3437_, v_i_3426_, v_a_3434_);
v_i_3426_ = v___x_3439_;
v_bs_3427_ = v___x_3440_;
v___y_3429_ = v_a_3435_;
goto _start;
}
else
{
lean_object* v_a_3442_; lean_object* v_a_3443_; lean_object* v___x_3445_; uint8_t v_isShared_3446_; uint8_t v_isSharedCheck_3450_; 
lean_dec_ref(v_bs_3427_);
v_a_3442_ = lean_ctor_get(v___x_3433_, 0);
v_a_3443_ = lean_ctor_get(v___x_3433_, 1);
v_isSharedCheck_3450_ = !lean_is_exclusive(v___x_3433_);
if (v_isSharedCheck_3450_ == 0)
{
v___x_3445_ = v___x_3433_;
v_isShared_3446_ = v_isSharedCheck_3450_;
goto v_resetjp_3444_;
}
else
{
lean_inc(v_a_3443_);
lean_inc(v_a_3442_);
lean_dec(v___x_3433_);
v___x_3445_ = lean_box(0);
v_isShared_3446_ = v_isSharedCheck_3450_;
goto v_resetjp_3444_;
}
v_resetjp_3444_:
{
lean_object* v___x_3448_; 
if (v_isShared_3446_ == 0)
{
v___x_3448_ = v___x_3445_;
goto v_reusejp_3447_;
}
else
{
lean_object* v_reuseFailAlloc_3449_; 
v_reuseFailAlloc_3449_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3449_, 0, v_a_3442_);
lean_ctor_set(v_reuseFailAlloc_3449_, 1, v_a_3443_);
v___x_3448_ = v_reuseFailAlloc_3449_;
goto v_reusejp_3447_;
}
v_reusejp_3447_:
{
return v___x_3448_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1___boxed(lean_object* v_sz_3451_, lean_object* v_i_3452_, lean_object* v_bs_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_){
_start:
{
size_t v_sz_boxed_3456_; size_t v_i_boxed_3457_; lean_object* v_res_3458_; 
v_sz_boxed_3456_ = lean_unbox_usize(v_sz_3451_);
lean_dec(v_sz_3451_);
v_i_boxed_3457_ = lean_unbox_usize(v_i_3452_);
lean_dec(v_i_3452_);
v_res_3458_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_boxed_3456_, v_i_boxed_3457_, v_bs_3453_, v___y_3454_, v___y_3455_);
lean_dec_ref(v___y_3454_);
return v_res_3458_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_3459_, lean_object* v_x_3460_){
_start:
{
if (lean_obj_tag(v_x_3460_) == 0)
{
return v_x_3459_;
}
else
{
lean_object* v_key_3461_; lean_object* v_value_3462_; lean_object* v_tail_3463_; lean_object* v___x_3465_; uint8_t v_isShared_3466_; uint8_t v_isSharedCheck_3489_; 
v_key_3461_ = lean_ctor_get(v_x_3460_, 0);
v_value_3462_ = lean_ctor_get(v_x_3460_, 1);
v_tail_3463_ = lean_ctor_get(v_x_3460_, 2);
v_isSharedCheck_3489_ = !lean_is_exclusive(v_x_3460_);
if (v_isSharedCheck_3489_ == 0)
{
v___x_3465_ = v_x_3460_;
v_isShared_3466_ = v_isSharedCheck_3489_;
goto v_resetjp_3464_;
}
else
{
lean_inc(v_tail_3463_);
lean_inc(v_value_3462_);
lean_inc(v_key_3461_);
lean_dec(v_x_3460_);
v___x_3465_ = lean_box(0);
v_isShared_3466_ = v_isSharedCheck_3489_;
goto v_resetjp_3464_;
}
v_resetjp_3464_:
{
lean_object* v___x_3467_; uint64_t v___y_3469_; 
v___x_3467_ = lean_array_get_size(v_x_3459_);
if (lean_obj_tag(v_key_3461_) == 0)
{
uint64_t v___x_3487_; 
v___x_3487_ = 1723ULL;
v___y_3469_ = v___x_3487_;
goto v___jp_3468_;
}
else
{
uint64_t v_hash_3488_; 
v_hash_3488_ = lean_ctor_get_uint64(v_key_3461_, sizeof(void*)*2);
v___y_3469_ = v_hash_3488_;
goto v___jp_3468_;
}
v___jp_3468_:
{
uint64_t v___x_3470_; uint64_t v___x_3471_; uint64_t v_fold_3472_; uint64_t v___x_3473_; uint64_t v___x_3474_; uint64_t v___x_3475_; size_t v___x_3476_; size_t v___x_3477_; size_t v___x_3478_; size_t v___x_3479_; size_t v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3483_; 
v___x_3470_ = 32ULL;
v___x_3471_ = lean_uint64_shift_right(v___y_3469_, v___x_3470_);
v_fold_3472_ = lean_uint64_xor(v___y_3469_, v___x_3471_);
v___x_3473_ = 16ULL;
v___x_3474_ = lean_uint64_shift_right(v_fold_3472_, v___x_3473_);
v___x_3475_ = lean_uint64_xor(v_fold_3472_, v___x_3474_);
v___x_3476_ = lean_uint64_to_usize(v___x_3475_);
v___x_3477_ = lean_usize_of_nat(v___x_3467_);
v___x_3478_ = ((size_t)1ULL);
v___x_3479_ = lean_usize_sub(v___x_3477_, v___x_3478_);
v___x_3480_ = lean_usize_land(v___x_3476_, v___x_3479_);
v___x_3481_ = lean_array_uget_borrowed(v_x_3459_, v___x_3480_);
lean_inc(v___x_3481_);
if (v_isShared_3466_ == 0)
{
lean_ctor_set(v___x_3465_, 2, v___x_3481_);
v___x_3483_ = v___x_3465_;
goto v_reusejp_3482_;
}
else
{
lean_object* v_reuseFailAlloc_3486_; 
v_reuseFailAlloc_3486_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3486_, 0, v_key_3461_);
lean_ctor_set(v_reuseFailAlloc_3486_, 1, v_value_3462_);
lean_ctor_set(v_reuseFailAlloc_3486_, 2, v___x_3481_);
v___x_3483_ = v_reuseFailAlloc_3486_;
goto v_reusejp_3482_;
}
v_reusejp_3482_:
{
lean_object* v___x_3484_; 
v___x_3484_ = lean_array_uset(v_x_3459_, v___x_3480_, v___x_3483_);
v_x_3459_ = v___x_3484_;
v_x_3460_ = v_tail_3463_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(lean_object* v_i_3490_, lean_object* v_source_3491_, lean_object* v_target_3492_){
_start:
{
lean_object* v___x_3493_; uint8_t v___x_3494_; 
v___x_3493_ = lean_array_get_size(v_source_3491_);
v___x_3494_ = lean_nat_dec_lt(v_i_3490_, v___x_3493_);
if (v___x_3494_ == 0)
{
lean_dec_ref(v_source_3491_);
lean_dec(v_i_3490_);
return v_target_3492_;
}
else
{
lean_object* v_es_3495_; lean_object* v___x_3496_; lean_object* v_source_3497_; lean_object* v_target_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; 
v_es_3495_ = lean_array_fget(v_source_3491_, v_i_3490_);
v___x_3496_ = lean_box(0);
v_source_3497_ = lean_array_fset(v_source_3491_, v_i_3490_, v___x_3496_);
v_target_3498_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(v_target_3492_, v_es_3495_);
v___x_3499_ = lean_unsigned_to_nat(1u);
v___x_3500_ = lean_nat_add(v_i_3490_, v___x_3499_);
lean_dec(v_i_3490_);
v_i_3490_ = v___x_3500_;
v_source_3491_ = v_source_3497_;
v_target_3492_ = v_target_3498_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(lean_object* v_data_3502_){
_start:
{
lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v_nbuckets_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; 
v___x_3503_ = lean_array_get_size(v_data_3502_);
v___x_3504_ = lean_unsigned_to_nat(2u);
v_nbuckets_3505_ = lean_nat_mul(v___x_3503_, v___x_3504_);
v___x_3506_ = lean_unsigned_to_nat(0u);
v___x_3507_ = lean_box(0);
v___x_3508_ = lean_mk_array(v_nbuckets_3505_, v___x_3507_);
v___x_3509_ = lean_array_propagate_mark(v_data_3502_, v___x_3508_);
v___x_3510_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(v___x_3506_, v_data_3502_, v___x_3509_);
return v___x_3510_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(lean_object* v_m_3511_, lean_object* v_a_3512_, lean_object* v_b_3513_){
_start:
{
lean_object* v_size_3514_; lean_object* v_buckets_3515_; lean_object* v___x_3516_; uint64_t v___y_3518_; 
v_size_3514_ = lean_ctor_get(v_m_3511_, 0);
v_buckets_3515_ = lean_ctor_get(v_m_3511_, 1);
v___x_3516_ = lean_array_get_size(v_buckets_3515_);
if (lean_obj_tag(v_a_3512_) == 0)
{
uint64_t v___x_3555_; 
v___x_3555_ = 1723ULL;
v___y_3518_ = v___x_3555_;
goto v___jp_3517_;
}
else
{
uint64_t v_hash_3556_; 
v_hash_3556_ = lean_ctor_get_uint64(v_a_3512_, sizeof(void*)*2);
v___y_3518_ = v_hash_3556_;
goto v___jp_3517_;
}
v___jp_3517_:
{
uint64_t v___x_3519_; uint64_t v___x_3520_; uint64_t v_fold_3521_; uint64_t v___x_3522_; uint64_t v___x_3523_; uint64_t v___x_3524_; size_t v___x_3525_; size_t v___x_3526_; size_t v___x_3527_; size_t v___x_3528_; size_t v___x_3529_; lean_object* v_bkt_3530_; uint8_t v___x_3531_; 
v___x_3519_ = 32ULL;
v___x_3520_ = lean_uint64_shift_right(v___y_3518_, v___x_3519_);
v_fold_3521_ = lean_uint64_xor(v___y_3518_, v___x_3520_);
v___x_3522_ = 16ULL;
v___x_3523_ = lean_uint64_shift_right(v_fold_3521_, v___x_3522_);
v___x_3524_ = lean_uint64_xor(v_fold_3521_, v___x_3523_);
v___x_3525_ = lean_uint64_to_usize(v___x_3524_);
v___x_3526_ = lean_usize_of_nat(v___x_3516_);
v___x_3527_ = ((size_t)1ULL);
v___x_3528_ = lean_usize_sub(v___x_3526_, v___x_3527_);
v___x_3529_ = lean_usize_land(v___x_3525_, v___x_3528_);
v_bkt_3530_ = lean_array_uget_borrowed(v_buckets_3515_, v___x_3529_);
v___x_3531_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_3512_, v_bkt_3530_);
if (v___x_3531_ == 0)
{
lean_object* v___x_3533_; uint8_t v_isShared_3534_; uint8_t v_isSharedCheck_3552_; 
lean_inc_ref(v_buckets_3515_);
lean_inc(v_size_3514_);
v_isSharedCheck_3552_ = !lean_is_exclusive(v_m_3511_);
if (v_isSharedCheck_3552_ == 0)
{
lean_object* v_unused_3553_; lean_object* v_unused_3554_; 
v_unused_3553_ = lean_ctor_get(v_m_3511_, 1);
lean_dec(v_unused_3553_);
v_unused_3554_ = lean_ctor_get(v_m_3511_, 0);
lean_dec(v_unused_3554_);
v___x_3533_ = v_m_3511_;
v_isShared_3534_ = v_isSharedCheck_3552_;
goto v_resetjp_3532_;
}
else
{
lean_dec(v_m_3511_);
v___x_3533_ = lean_box(0);
v_isShared_3534_ = v_isSharedCheck_3552_;
goto v_resetjp_3532_;
}
v_resetjp_3532_:
{
lean_object* v___x_3535_; lean_object* v_size_x27_3536_; lean_object* v___x_3537_; lean_object* v_buckets_x27_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; uint8_t v___x_3544_; 
v___x_3535_ = lean_unsigned_to_nat(1u);
v_size_x27_3536_ = lean_nat_add(v_size_3514_, v___x_3535_);
lean_dec(v_size_3514_);
lean_inc(v_bkt_3530_);
v___x_3537_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3537_, 0, v_a_3512_);
lean_ctor_set(v___x_3537_, 1, v_b_3513_);
lean_ctor_set(v___x_3537_, 2, v_bkt_3530_);
v_buckets_x27_3538_ = lean_array_uset(v_buckets_3515_, v___x_3529_, v___x_3537_);
v___x_3539_ = lean_unsigned_to_nat(4u);
v___x_3540_ = lean_nat_mul(v_size_x27_3536_, v___x_3539_);
v___x_3541_ = lean_unsigned_to_nat(3u);
v___x_3542_ = lean_nat_div(v___x_3540_, v___x_3541_);
lean_dec(v___x_3540_);
v___x_3543_ = lean_array_get_size(v_buckets_x27_3538_);
v___x_3544_ = lean_nat_dec_le(v___x_3542_, v___x_3543_);
lean_dec(v___x_3542_);
if (v___x_3544_ == 0)
{
lean_object* v_val_3545_; lean_object* v___x_3547_; 
v_val_3545_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(v_buckets_x27_3538_);
if (v_isShared_3534_ == 0)
{
lean_ctor_set(v___x_3533_, 1, v_val_3545_);
lean_ctor_set(v___x_3533_, 0, v_size_x27_3536_);
v___x_3547_ = v___x_3533_;
goto v_reusejp_3546_;
}
else
{
lean_object* v_reuseFailAlloc_3548_; 
v_reuseFailAlloc_3548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3548_, 0, v_size_x27_3536_);
lean_ctor_set(v_reuseFailAlloc_3548_, 1, v_val_3545_);
v___x_3547_ = v_reuseFailAlloc_3548_;
goto v_reusejp_3546_;
}
v_reusejp_3546_:
{
return v___x_3547_;
}
}
else
{
lean_object* v___x_3550_; 
if (v_isShared_3534_ == 0)
{
lean_ctor_set(v___x_3533_, 1, v_buckets_x27_3538_);
lean_ctor_set(v___x_3533_, 0, v_size_x27_3536_);
v___x_3550_ = v___x_3533_;
goto v_reusejp_3549_;
}
else
{
lean_object* v_reuseFailAlloc_3551_; 
v_reuseFailAlloc_3551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3551_, 0, v_size_x27_3536_);
lean_ctor_set(v_reuseFailAlloc_3551_, 1, v_buckets_x27_3538_);
v___x_3550_ = v_reuseFailAlloc_3551_;
goto v_reusejp_3549_;
}
v_reusejp_3549_:
{
return v___x_3550_;
}
}
}
}
else
{
lean_dec(v_b_3513_);
lean_dec(v_a_3512_);
return v_m_3511_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixOperator(lean_object* v_op_3557_, lean_object* v_stx_3558_, lean_object* v_a_3559_, lean_object* v_a_3560_){
_start:
{
uint8_t v_sparse_3561_; uint8_t v_separateFinalOperand_3562_; lean_object* v_precs_x3f_3563_; lean_object* v_extendedChainKinds_3564_; lean_object* v___x_3566_; uint8_t v_isShared_3567_; uint8_t v_isSharedCheck_3605_; 
v_sparse_3561_ = lean_ctor_get_uint8(v_op_3557_, sizeof(void*)*2);
v_separateFinalOperand_3562_ = lean_ctor_get_uint8(v_op_3557_, sizeof(void*)*2 + 1);
v_precs_x3f_3563_ = lean_ctor_get(v_op_3557_, 0);
v_extendedChainKinds_3564_ = lean_ctor_get(v_op_3557_, 1);
v_isSharedCheck_3605_ = !lean_is_exclusive(v_op_3557_);
if (v_isSharedCheck_3605_ == 0)
{
v___x_3566_ = v_op_3557_;
v_isShared_3567_ = v_isSharedCheck_3605_;
goto v_resetjp_3565_;
}
else
{
lean_inc(v_extendedChainKinds_3564_);
lean_inc(v_precs_x3f_3563_);
lean_dec(v_op_3557_);
v___x_3566_ = lean_box(0);
v_isShared_3567_ = v_isSharedCheck_3605_;
goto v_resetjp_3565_;
}
v_resetjp_3565_:
{
lean_object* v_env_3568_; lean_object* v_opts_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3574_; 
v_env_3568_ = lean_ctor_get(v_a_3559_, 0);
v_opts_3569_ = lean_ctor_get(v_a_3559_, 3);
lean_inc(v_stx_3558_);
v___x_3570_ = l_Lean_Syntax_getKind(v_stx_3558_);
v___x_3571_ = lean_box(0);
v___x_3572_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(v_extendedChainKinds_3564_, v___x_3570_, v___x_3571_);
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 1, v___x_3572_);
v___x_3574_ = v___x_3566_;
goto v_reusejp_3573_;
}
else
{
lean_object* v_reuseFailAlloc_3604_; 
v_reuseFailAlloc_3604_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3604_, 0, v_precs_x3f_3563_);
lean_ctor_set(v_reuseFailAlloc_3604_, 1, v___x_3572_);
lean_ctor_set_uint8(v_reuseFailAlloc_3604_, sizeof(void*)*2, v_sparse_3561_);
lean_ctor_set_uint8(v_reuseFailAlloc_3604_, sizeof(void*)*2 + 1, v_separateFinalOperand_3562_);
v___x_3574_ = v_reuseFailAlloc_3604_;
goto v_reusejp_3573_;
}
v_reusejp_3573_:
{
lean_object* v___x_3575_; size_t v_sz_3576_; size_t v___x_3577_; lean_object* v___x_3578_; 
v___x_3575_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_3568_, v_opts_3569_, v___x_3574_, v_stx_3558_);
lean_dec_ref(v___x_3574_);
v_sz_3576_ = lean_array_size(v___x_3575_);
v___x_3577_ = ((size_t)0ULL);
v___x_3578_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_3576_, v___x_3577_, v___x_3575_, v_a_3559_, v_a_3560_);
if (lean_obj_tag(v___x_3578_) == 0)
{
lean_object* v_a_3579_; lean_object* v_a_3580_; lean_object* v___x_3582_; uint8_t v_isShared_3583_; uint8_t v_isSharedCheck_3594_; 
v_a_3579_ = lean_ctor_get(v___x_3578_, 0);
v_a_3580_ = lean_ctor_get(v___x_3578_, 1);
v_isSharedCheck_3594_ = !lean_is_exclusive(v___x_3578_);
if (v_isSharedCheck_3594_ == 0)
{
v___x_3582_ = v___x_3578_;
v_isShared_3583_ = v_isSharedCheck_3594_;
goto v_resetjp_3581_;
}
else
{
lean_inc(v_a_3580_);
lean_inc(v_a_3579_);
lean_dec(v___x_3578_);
v___x_3582_ = lean_box(0);
v_isShared_3583_ = v_isSharedCheck_3594_;
goto v_resetjp_3581_;
}
v_resetjp_3581_:
{
lean_object* v___y_3585_; uint8_t v___x_3590_; 
v___x_3590_ = 1;
if (v_sparse_3561_ == 0)
{
lean_object* v___x_3591_; 
v___x_3591_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3591_, 0, v___x_3590_);
lean_ctor_set_uint8(v___x_3591_, 1, v_sparse_3561_);
lean_ctor_set_uint8(v___x_3591_, 2, v___x_3590_);
lean_ctor_set_uint8(v___x_3591_, 3, v___x_3590_);
v___y_3585_ = v___x_3591_;
goto v___jp_3584_;
}
else
{
uint8_t v___x_3592_; lean_object* v___x_3593_; 
v___x_3592_ = 0;
v___x_3593_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_3593_, 0, v___x_3590_);
lean_ctor_set_uint8(v___x_3593_, 1, v___x_3592_);
lean_ctor_set_uint8(v___x_3593_, 2, v___x_3590_);
lean_ctor_set_uint8(v___x_3593_, 3, v___x_3592_);
lean_ctor_set_uint8(v___x_3593_, 4, v_separateFinalOperand_3562_);
v___y_3585_ = v___x_3593_;
goto v___jp_3584_;
}
v___jp_3584_:
{
lean_object* v___x_3586_; lean_object* v___x_3588_; 
v___x_3586_ = l_Lean_Fmt_Layouts_infixOperator(v_a_3579_, v___y_3585_);
lean_dec_ref(v___y_3585_);
if (v_isShared_3583_ == 0)
{
lean_ctor_set(v___x_3582_, 0, v___x_3586_);
v___x_3588_ = v___x_3582_;
goto v_reusejp_3587_;
}
else
{
lean_object* v_reuseFailAlloc_3589_; 
v_reuseFailAlloc_3589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3589_, 0, v___x_3586_);
lean_ctor_set(v_reuseFailAlloc_3589_, 1, v_a_3580_);
v___x_3588_ = v_reuseFailAlloc_3589_;
goto v_reusejp_3587_;
}
v_reusejp_3587_:
{
return v___x_3588_;
}
}
}
}
else
{
lean_object* v_a_3595_; lean_object* v_a_3596_; lean_object* v___x_3598_; uint8_t v_isShared_3599_; uint8_t v_isSharedCheck_3603_; 
v_a_3595_ = lean_ctor_get(v___x_3578_, 0);
v_a_3596_ = lean_ctor_get(v___x_3578_, 1);
v_isSharedCheck_3603_ = !lean_is_exclusive(v___x_3578_);
if (v_isSharedCheck_3603_ == 0)
{
v___x_3598_ = v___x_3578_;
v_isShared_3599_ = v_isSharedCheck_3603_;
goto v_resetjp_3597_;
}
else
{
lean_inc(v_a_3596_);
lean_inc(v_a_3595_);
lean_dec(v___x_3578_);
v___x_3598_ = lean_box(0);
v_isShared_3599_ = v_isSharedCheck_3603_;
goto v_resetjp_3597_;
}
v_resetjp_3597_:
{
lean_object* v___x_3601_; 
if (v_isShared_3599_ == 0)
{
v___x_3601_ = v___x_3598_;
goto v_reusejp_3600_;
}
else
{
lean_object* v_reuseFailAlloc_3602_; 
v_reuseFailAlloc_3602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3602_, 0, v_a_3595_);
lean_ctor_set(v_reuseFailAlloc_3602_, 1, v_a_3596_);
v___x_3601_ = v_reuseFailAlloc_3602_;
goto v_reusejp_3600_;
}
v_reusejp_3600_:
{
return v___x_3601_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixOperator___boxed(lean_object* v_op_3606_, lean_object* v_stx_3607_, lean_object* v_a_3608_, lean_object* v_a_3609_){
_start:
{
lean_object* v_res_3610_; 
v_res_3610_ = l_Lean_Fmt_fmtInfixOperator(v_op_3606_, v_stx_3607_, v_a_3608_, v_a_3609_);
lean_dec_ref(v_a_3608_);
return v_res_3610_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0(lean_object* v_00_u03b2_3611_, lean_object* v_m_3612_, lean_object* v_a_3613_, lean_object* v_b_3614_){
_start:
{
lean_object* v___x_3615_; 
v___x_3615_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(v_m_3612_, v_a_3613_, v_b_3614_);
return v___x_3615_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0(lean_object* v_00_u03b2_3616_, lean_object* v_data_3617_){
_start:
{
lean_object* v___x_3618_; 
v___x_3618_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(v_data_3617_);
return v___x_3618_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3619_, lean_object* v_i_3620_, lean_object* v_source_3621_, lean_object* v_target_3622_){
_start:
{
lean_object* v___x_3623_; 
v___x_3623_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(v_i_3620_, v_source_3621_, v_target_3622_);
return v___x_3623_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_3624_, lean_object* v_x_3625_, lean_object* v_x_3626_){
_start:
{
lean_object* v___x_3627_; 
v___x_3627_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(v_x_3625_, v_x_3626_);
return v___x_3627_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(lean_object* v_x_3628_, lean_object* v_x_3629_){
_start:
{
if (lean_obj_tag(v_x_3628_) == 0)
{
if (lean_obj_tag(v_x_3629_) == 0)
{
uint8_t v___x_3630_; 
v___x_3630_ = 1;
return v___x_3630_;
}
else
{
uint8_t v___x_3631_; 
v___x_3631_ = 0;
return v___x_3631_;
}
}
else
{
if (lean_obj_tag(v_x_3629_) == 0)
{
uint8_t v___x_3632_; 
v___x_3632_ = 0;
return v___x_3632_;
}
else
{
lean_object* v_val_3633_; lean_object* v_val_3634_; uint8_t v___x_3635_; 
v_val_3633_ = lean_ctor_get(v_x_3628_, 0);
v_val_3634_ = lean_ctor_get(v_x_3629_, 0);
v___x_3635_ = lean_string_dec_eq(v_val_3633_, v_val_3634_);
return v___x_3635_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0___boxed(lean_object* v_x_3636_, lean_object* v_x_3637_){
_start:
{
uint8_t v_res_3638_; lean_object* v_r_3639_; 
v_res_3638_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v_x_3636_, v_x_3637_);
lean_dec(v_x_3637_);
lean_dec(v_x_3636_);
v_r_3639_ = lean_box(v_res_3638_);
return v_r_3639_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(lean_object* v_msg_3640_){
_start:
{
lean_object* v___x_3641_; lean_object* v___x_3642_; 
v___x_3641_ = l_String_instInhabitedSlice;
v___x_3642_ = lean_panic_fn_borrowed(v___x_3641_, v_msg_3640_);
return v___x_3642_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(lean_object* v_s_3643_, lean_object* v_a_3644_, uint8_t v_b_3645_){
_start:
{
lean_object* v_str_3646_; lean_object* v_startInclusive_3647_; lean_object* v_endExclusive_3648_; lean_object* v___x_3649_; uint8_t v_decide_3650_; 
v_str_3646_ = lean_ctor_get(v_s_3643_, 0);
v_startInclusive_3647_ = lean_ctor_get(v_s_3643_, 1);
v_endExclusive_3648_ = lean_ctor_get(v_s_3643_, 2);
v___x_3649_ = lean_nat_sub(v_endExclusive_3648_, v_startInclusive_3647_);
v_decide_3650_ = lean_nat_dec_eq(v_a_3644_, v___x_3649_);
lean_dec(v___x_3649_);
if (v_decide_3650_ == 0)
{
lean_object* v___x_3651_; uint32_t v___x_3652_; uint32_t v___x_3653_; uint8_t v___x_3654_; 
v___x_3651_ = lean_nat_add(v_startInclusive_3647_, v_a_3644_);
lean_dec(v_a_3644_);
v___x_3652_ = lean_string_utf8_get_fast(v_str_3646_, v___x_3651_);
v___x_3653_ = l_Lean_idEndEscape;
v___x_3654_ = lean_uint32_dec_eq(v___x_3652_, v___x_3653_);
if (v___x_3654_ == 0)
{
lean_object* v___x_3655_; lean_object* v___x_3656_; 
v___x_3655_ = lean_string_utf8_next_fast(v_str_3646_, v___x_3651_);
lean_dec(v___x_3651_);
v___x_3656_ = lean_nat_sub(v___x_3655_, v_startInclusive_3647_);
v_a_3644_ = v___x_3656_;
v_b_3645_ = v___x_3654_;
goto _start;
}
else
{
lean_dec(v___x_3651_);
return v___x_3654_;
}
}
else
{
lean_dec(v_a_3644_);
return v_b_3645_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg___boxed(lean_object* v_s_3658_, lean_object* v_a_3659_, lean_object* v_b_3660_){
_start:
{
uint8_t v_b_boxed_3661_; uint8_t v_res_3662_; lean_object* v_r_3663_; 
v_b_boxed_3661_ = lean_unbox(v_b_3660_);
v_res_3662_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3658_, v_a_3659_, v_b_boxed_3661_);
lean_dec_ref(v_s_3658_);
v_r_3663_ = lean_box(v_res_3662_);
return v_r_3663_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(lean_object* v_s_3664_){
_start:
{
lean_object* v_searcher_3665_; uint8_t v___x_3666_; uint8_t v___x_3667_; 
v_searcher_3665_ = lean_unsigned_to_nat(0u);
v___x_3666_ = 0;
v___x_3667_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3664_, v_searcher_3665_, v___x_3666_);
return v___x_3667_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1___boxed(lean_object* v_s_3668_){
_start:
{
uint8_t v_res_3669_; lean_object* v_r_3670_; 
v_res_3669_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v_s_3668_);
lean_dec_ref(v_s_3668_);
v_r_3670_ = lean_box(v_res_3669_);
return v_r_3670_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(lean_object* v_s_3671_, lean_object* v_pos_3672_){
_start:
{
lean_object* v_str_3673_; lean_object* v_startInclusive_3674_; lean_object* v_endExclusive_3675_; lean_object* v___x_3676_; lean_object* v___x_3685_; lean_object* v___x_3686_; uint8_t v_decide_3687_; 
v_str_3673_ = lean_ctor_get(v_s_3671_, 0);
v_startInclusive_3674_ = lean_ctor_get(v_s_3671_, 1);
v_endExclusive_3675_ = lean_ctor_get(v_s_3671_, 2);
v___x_3676_ = lean_nat_add(v_startInclusive_3674_, v_pos_3672_);
v___x_3685_ = lean_unsigned_to_nat(0u);
v___x_3686_ = lean_nat_sub(v_endExclusive_3675_, v___x_3676_);
v_decide_3687_ = lean_nat_dec_eq(v___x_3685_, v___x_3686_);
lean_dec(v___x_3686_);
if (v_decide_3687_ == 0)
{
uint32_t v___x_3688_; uint32_t v___x_3710_; uint8_t v___x_3711_; 
v___x_3688_ = lean_string_utf8_get_fast(v_str_3673_, v___x_3676_);
v___x_3710_ = 65;
v___x_3711_ = lean_uint32_dec_le(v___x_3710_, v___x_3688_);
if (v___x_3711_ == 0)
{
goto v___jp_3705_;
}
else
{
uint32_t v___x_3712_; uint8_t v___x_3713_; 
v___x_3712_ = 90;
v___x_3713_ = lean_uint32_dec_le(v___x_3688_, v___x_3712_);
if (v___x_3713_ == 0)
{
goto v___jp_3705_;
}
else
{
goto v___jp_3677_;
}
}
v___jp_3689_:
{
uint32_t v___x_3690_; uint8_t v___x_3691_; 
v___x_3690_ = 95;
v___x_3691_ = lean_uint32_dec_eq(v___x_3688_, v___x_3690_);
if (v___x_3691_ == 0)
{
uint32_t v___x_3692_; uint8_t v___x_3693_; 
v___x_3692_ = 39;
v___x_3693_ = lean_uint32_dec_eq(v___x_3688_, v___x_3692_);
if (v___x_3693_ == 0)
{
uint32_t v___x_3694_; uint8_t v___x_3695_; 
v___x_3694_ = 33;
v___x_3695_ = lean_uint32_dec_eq(v___x_3688_, v___x_3694_);
if (v___x_3695_ == 0)
{
uint32_t v___x_3696_; uint8_t v___x_3697_; 
v___x_3696_ = 63;
v___x_3697_ = lean_uint32_dec_eq(v___x_3688_, v___x_3696_);
if (v___x_3697_ == 0)
{
uint8_t v___x_3698_; 
v___x_3698_ = l_Lean_isLetterLike(v___x_3688_);
if (v___x_3698_ == 0)
{
uint8_t v___x_3699_; 
v___x_3699_ = l_Lean_isSubScriptAlnum(v___x_3688_);
if (v___x_3699_ == 0)
{
lean_dec(v___x_3676_);
return v_pos_3672_;
}
else
{
goto v___jp_3677_;
}
}
else
{
goto v___jp_3677_;
}
}
else
{
goto v___jp_3677_;
}
}
else
{
goto v___jp_3677_;
}
}
else
{
goto v___jp_3677_;
}
}
else
{
goto v___jp_3677_;
}
}
v___jp_3700_:
{
uint32_t v___x_3701_; uint8_t v___x_3702_; 
v___x_3701_ = 48;
v___x_3702_ = lean_uint32_dec_le(v___x_3701_, v___x_3688_);
if (v___x_3702_ == 0)
{
goto v___jp_3689_;
}
else
{
uint32_t v___x_3703_; uint8_t v___x_3704_; 
v___x_3703_ = 57;
v___x_3704_ = lean_uint32_dec_le(v___x_3688_, v___x_3703_);
if (v___x_3704_ == 0)
{
goto v___jp_3689_;
}
else
{
goto v___jp_3677_;
}
}
}
v___jp_3705_:
{
uint32_t v___x_3706_; uint8_t v___x_3707_; 
v___x_3706_ = 97;
v___x_3707_ = lean_uint32_dec_le(v___x_3706_, v___x_3688_);
if (v___x_3707_ == 0)
{
goto v___jp_3700_;
}
else
{
uint32_t v___x_3708_; uint8_t v___x_3709_; 
v___x_3708_ = 122;
v___x_3709_ = lean_uint32_dec_le(v___x_3688_, v___x_3708_);
if (v___x_3709_ == 0)
{
goto v___jp_3700_;
}
else
{
goto v___jp_3677_;
}
}
}
}
else
{
lean_dec(v___x_3676_);
return v_pos_3672_;
}
v___jp_3677_:
{
lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; uint8_t v___x_3683_; 
v___x_3678_ = lean_string_utf8_next_fast(v_str_3673_, v___x_3676_);
v___x_3679_ = lean_nat_sub(v___x_3678_, v___x_3676_);
lean_dec(v___x_3676_);
v___x_3680_ = lean_nat_add(v_pos_3672_, v___x_3679_);
lean_dec(v___x_3679_);
v___x_3681_ = lean_unsigned_to_nat(1u);
v___x_3682_ = lean_nat_add(v_pos_3672_, v___x_3681_);
v___x_3683_ = lean_nat_dec_le(v___x_3682_, v___x_3680_);
lean_dec(v___x_3682_);
if (v___x_3683_ == 0)
{
lean_dec(v___x_3680_);
return v_pos_3672_;
}
else
{
lean_dec(v_pos_3672_);
v_pos_3672_ = v___x_3680_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2___boxed(lean_object* v_s_3714_, lean_object* v_pos_3715_){
_start:
{
lean_object* v_res_3716_; 
v_res_3716_ = l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(v_s_3714_, v_pos_3715_);
lean_dec_ref(v_s_3714_);
return v_res_3716_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPrefixOperator___closed__0(void){
_start:
{
uint32_t v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; 
v___x_3717_ = l_Lean_idBeginEscape;
v___x_3718_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_3719_ = lean_string_push(v___x_3718_, v___x_3717_);
return v___x_3719_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtPrefixOperator___closed__1(void){
_start:
{
uint32_t v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; 
v___x_3720_ = l_Lean_idEndEscape;
v___x_3721_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_3722_ = lean_string_push(v___x_3721_, v___x_3720_);
return v___x_3722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixOperator(lean_object* v_stx_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_){
_start:
{
lean_object* v___y_3727_; lean_object* v___y_3728_; lean_object* v___y_3729_; uint8_t v___y_3730_; lean_object* v___x_3733_; lean_object* v___x_3734_; uint8_t v___x_3735_; 
v___x_3733_ = l_Lean_Syntax_getNumArgs(v_stx_3723_);
v___x_3734_ = lean_unsigned_to_nat(2u);
v___x_3735_ = lean_nat_dec_eq(v___x_3733_, v___x_3734_);
lean_dec(v___x_3733_);
if (v___x_3735_ == 0)
{
lean_object* v___x_3736_; lean_object* v___x_3737_; 
v___x_3736_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3737_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3737_, 0, v___x_3736_);
lean_ctor_set(v___x_3737_, 1, v_a_3725_);
return v___x_3737_;
}
else
{
lean_object* v___x_3738_; lean_object* v___x_3739_; 
v___x_3738_ = lean_unsigned_to_nat(0u);
v___x_3739_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3723_, v___x_3738_, v_a_3725_);
if (lean_obj_tag(v___x_3739_) == 0)
{
lean_object* v_a_3740_; lean_object* v_a_3741_; lean_object* v___x_3742_; lean_object* v___y_3744_; lean_object* v___y_3779_; lean_object* v_startInclusive_3780_; lean_object* v_endExclusive_3781_; uint32_t v___y_3801_; uint32_t v___y_3806_; uint32_t v___y_3812_; lean_object* v___x_3826_; uint8_t v___x_3827_; 
v_a_3740_ = lean_ctor_get(v___x_3739_, 0);
lean_inc(v_a_3740_);
v_a_3741_ = lean_ctor_get(v___x_3739_, 1);
lean_inc(v_a_3741_);
lean_dec_ref_known(v___x_3739_, 2);
v___x_3742_ = l_Lean_Syntax_getAtomVal(v_a_3740_);
v___x_3826_ = lean_string_utf8_byte_size(v___x_3742_);
v___x_3827_ = lean_nat_dec_lt(v___x_3738_, v___x_3826_);
if (v___x_3827_ == 0)
{
lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; 
v___x_3828_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3829_ = lean_string_append(v___x_3828_, v___x_3742_);
v___x_3830_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3831_ = lean_string_append(v___x_3829_, v___x_3830_);
v___x_3832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3831_);
v___y_3744_ = v___x_3832_;
goto v___jp_3743_;
}
else
{
uint8_t v_c_3833_; uint8_t v___x_3842_; uint8_t v___x_3843_; 
v_c_3833_ = lean_string_get_byte_fast(v___x_3742_, v___x_3738_);
v___x_3842_ = 97;
v___x_3843_ = lean_uint8_dec_le(v___x_3842_, v_c_3833_);
if (v___x_3843_ == 0)
{
goto v___jp_3837_;
}
else
{
uint8_t v___x_3844_; uint8_t v___x_3845_; 
v___x_3844_ = 122;
v___x_3845_ = lean_uint8_dec_le(v_c_3833_, v___x_3844_);
if (v___x_3845_ == 0)
{
goto v___jp_3837_;
}
else
{
goto v___jp_3822_;
}
}
v___jp_3834_:
{
uint8_t v___x_3835_; uint8_t v___x_3836_; 
v___x_3835_ = 95;
v___x_3836_ = lean_uint8_dec_eq(v_c_3833_, v___x_3835_);
if (v___x_3836_ == 0)
{
goto v___jp_3817_;
}
else
{
goto v___jp_3822_;
}
}
v___jp_3837_:
{
uint8_t v___x_3838_; uint8_t v___x_3839_; 
v___x_3838_ = 65;
v___x_3839_ = lean_uint8_dec_le(v___x_3838_, v_c_3833_);
if (v___x_3839_ == 0)
{
goto v___jp_3834_;
}
else
{
uint8_t v___x_3840_; uint8_t v___x_3841_; 
v___x_3840_ = 90;
v___x_3841_ = lean_uint8_dec_le(v_c_3833_, v___x_3840_);
if (v___x_3841_ == 0)
{
goto v___jp_3834_;
}
else
{
goto v___jp_3822_;
}
}
}
}
v___jp_3743_:
{
lean_object* v___x_3745_; 
v___x_3745_ = l_Lean_Fmt_fmt(v_a_3740_, v_a_3724_, v_a_3741_);
if (lean_obj_tag(v___x_3745_) == 0)
{
lean_object* v_a_3746_; lean_object* v_a_3747_; lean_object* v___x_3748_; lean_object* v___x_3749_; 
v_a_3746_ = lean_ctor_get(v___x_3745_, 0);
lean_inc(v_a_3746_);
v_a_3747_ = lean_ctor_get(v___x_3745_, 1);
lean_inc(v_a_3747_);
lean_dec_ref_known(v___x_3745_, 2);
v___x_3748_ = lean_unsigned_to_nat(1u);
v___x_3749_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3723_, v___x_3748_, v_a_3747_);
if (lean_obj_tag(v___x_3749_) == 0)
{
lean_object* v_a_3750_; lean_object* v_a_3751_; lean_object* v___x_3752_; 
v_a_3750_ = lean_ctor_get(v___x_3749_, 0);
lean_inc(v_a_3750_);
v_a_3751_ = lean_ctor_get(v___x_3749_, 1);
lean_inc(v_a_3751_);
lean_dec_ref_known(v___x_3749_, 2);
v___x_3752_ = l_Lean_Fmt_fmt(v_a_3750_, v_a_3724_, v_a_3751_);
if (lean_obj_tag(v___x_3752_) == 0)
{
lean_object* v_a_3753_; lean_object* v_a_3754_; lean_object* v___x_3755_; uint8_t v___x_3756_; 
v_a_3753_ = lean_ctor_get(v___x_3752_, 0);
lean_inc(v_a_3753_);
v_a_3754_ = lean_ctor_get(v___x_3752_, 1);
lean_inc(v_a_3754_);
lean_dec_ref_known(v___x_3752_, 2);
v___x_3755_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3755_, 0, v___x_3742_);
v___x_3756_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v___y_3744_, v___x_3755_);
lean_dec_ref_known(v___x_3755_, 1);
lean_dec(v___y_3744_);
if (v___x_3756_ == 0)
{
uint8_t v___x_3757_; 
v___x_3757_ = 1;
v___y_3727_ = v_a_3746_;
v___y_3728_ = v_a_3753_;
v___y_3729_ = v_a_3754_;
v___y_3730_ = v___x_3757_;
goto v___jp_3726_;
}
else
{
uint8_t v___x_3758_; 
v___x_3758_ = 2;
v___y_3727_ = v_a_3746_;
v___y_3728_ = v_a_3753_;
v___y_3729_ = v_a_3754_;
v___y_3730_ = v___x_3758_;
goto v___jp_3726_;
}
}
else
{
lean_dec(v_a_3746_);
lean_dec(v___y_3744_);
lean_dec_ref(v___x_3742_);
return v___x_3752_;
}
}
else
{
lean_object* v_a_3759_; lean_object* v_a_3760_; lean_object* v___x_3762_; uint8_t v_isShared_3763_; uint8_t v_isSharedCheck_3767_; 
lean_dec(v_a_3746_);
lean_dec(v___y_3744_);
lean_dec_ref(v___x_3742_);
v_a_3759_ = lean_ctor_get(v___x_3749_, 0);
v_a_3760_ = lean_ctor_get(v___x_3749_, 1);
v_isSharedCheck_3767_ = !lean_is_exclusive(v___x_3749_);
if (v_isSharedCheck_3767_ == 0)
{
v___x_3762_ = v___x_3749_;
v_isShared_3763_ = v_isSharedCheck_3767_;
goto v_resetjp_3761_;
}
else
{
lean_inc(v_a_3760_);
lean_inc(v_a_3759_);
lean_dec(v___x_3749_);
v___x_3762_ = lean_box(0);
v_isShared_3763_ = v_isSharedCheck_3767_;
goto v_resetjp_3761_;
}
v_resetjp_3761_:
{
lean_object* v___x_3765_; 
if (v_isShared_3763_ == 0)
{
v___x_3765_ = v___x_3762_;
goto v_reusejp_3764_;
}
else
{
lean_object* v_reuseFailAlloc_3766_; 
v_reuseFailAlloc_3766_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3766_, 0, v_a_3759_);
lean_ctor_set(v_reuseFailAlloc_3766_, 1, v_a_3760_);
v___x_3765_ = v_reuseFailAlloc_3766_;
goto v_reusejp_3764_;
}
v_reusejp_3764_:
{
return v___x_3765_;
}
}
}
}
else
{
lean_dec(v___y_3744_);
lean_dec_ref(v___x_3742_);
return v___x_3745_;
}
}
v___jp_3768_:
{
lean_object* v___x_3769_; lean_object* v___x_3770_; uint8_t v___x_3771_; 
v___x_3769_ = lean_string_utf8_byte_size(v___x_3742_);
lean_inc_ref(v___x_3742_);
v___x_3770_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3770_, 0, v___x_3742_);
lean_ctor_set(v___x_3770_, 1, v___x_3738_);
lean_ctor_set(v___x_3770_, 2, v___x_3769_);
v___x_3771_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v___x_3770_);
lean_dec_ref_known(v___x_3770_, 3);
if (v___x_3771_ == 0)
{
lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; 
v___x_3772_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3773_ = lean_string_append(v___x_3772_, v___x_3742_);
v___x_3774_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3775_ = lean_string_append(v___x_3773_, v___x_3774_);
v___x_3776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3776_, 0, v___x_3775_);
v___y_3744_ = v___x_3776_;
goto v___jp_3743_;
}
else
{
lean_object* v___x_3777_; 
v___x_3777_ = lean_box(0);
v___y_3744_ = v___x_3777_;
goto v___jp_3743_;
}
}
v___jp_3778_:
{
lean_object* v___x_3782_; lean_object* v___x_3783_; uint8_t v_decide_3784_; 
v___x_3782_ = l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(v___y_3779_, v___x_3738_);
lean_dec_ref(v___y_3779_);
v___x_3783_ = lean_nat_sub(v_endExclusive_3781_, v_startInclusive_3780_);
lean_dec(v_startInclusive_3780_);
lean_dec(v_endExclusive_3781_);
v_decide_3784_ = lean_nat_dec_eq(v___x_3782_, v___x_3783_);
lean_dec(v___x_3783_);
lean_dec(v___x_3782_);
if (v_decide_3784_ == 0)
{
goto v___jp_3768_;
}
else
{
lean_object* v___x_3785_; 
lean_inc_ref(v___x_3742_);
v___x_3785_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3785_, 0, v___x_3742_);
v___y_3744_ = v___x_3785_;
goto v___jp_3743_;
}
}
v___jp_3786_:
{
lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v_startInclusive_3789_; lean_object* v_endExclusive_3790_; 
v___x_3787_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_3788_ = l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(v___x_3787_);
v_startInclusive_3789_ = lean_ctor_get(v___x_3788_, 1);
lean_inc(v_startInclusive_3789_);
v_endExclusive_3790_ = lean_ctor_get(v___x_3788_, 2);
lean_inc(v_endExclusive_3790_);
v___y_3779_ = v___x_3788_;
v_startInclusive_3780_ = v_startInclusive_3789_;
v_endExclusive_3781_ = v_endExclusive_3790_;
goto v___jp_3778_;
}
v___jp_3791_:
{
lean_object* v___x_3792_; lean_object* v___x_3793_; lean_object* v___x_3794_; lean_object* v___x_3795_; uint8_t v___x_3796_; 
v___x_3792_ = lean_string_utf8_byte_size(v___x_3742_);
lean_inc_ref(v___x_3742_);
v___x_3793_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3793_, 0, v___x_3742_);
lean_ctor_set(v___x_3793_, 1, v___x_3738_);
lean_ctor_set(v___x_3793_, 2, v___x_3792_);
v___x_3794_ = lean_unsigned_to_nat(1u);
v___x_3795_ = l_Substring_Raw_nextn(v___x_3793_, v___x_3794_, v___x_3738_);
lean_dec_ref_known(v___x_3793_, 3);
v___x_3796_ = lean_string_is_valid_pos(v___x_3742_, v___x_3795_);
if (v___x_3796_ == 0)
{
lean_dec(v___x_3795_);
goto v___jp_3786_;
}
else
{
uint8_t v___x_3797_; 
v___x_3797_ = lean_string_is_valid_pos(v___x_3742_, v___x_3792_);
if (v___x_3797_ == 0)
{
lean_dec(v___x_3795_);
goto v___jp_3786_;
}
else
{
uint8_t v___x_3798_; 
v___x_3798_ = lean_nat_dec_le(v___x_3795_, v___x_3792_);
if (v___x_3798_ == 0)
{
lean_dec(v___x_3795_);
goto v___jp_3786_;
}
else
{
lean_object* v___x_3799_; 
lean_inc(v___x_3795_);
lean_inc_ref(v___x_3742_);
v___x_3799_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3799_, 0, v___x_3742_);
lean_ctor_set(v___x_3799_, 1, v___x_3795_);
lean_ctor_set(v___x_3799_, 2, v___x_3792_);
v___y_3779_ = v___x_3799_;
v_startInclusive_3780_ = v___x_3795_;
v_endExclusive_3781_ = v___x_3792_;
goto v___jp_3778_;
}
}
}
}
v___jp_3800_:
{
uint32_t v___x_3802_; uint8_t v___x_3803_; 
v___x_3802_ = 95;
v___x_3803_ = lean_uint32_dec_eq(v___y_3801_, v___x_3802_);
if (v___x_3803_ == 0)
{
uint8_t v___x_3804_; 
v___x_3804_ = l_Lean_isLetterLike(v___y_3801_);
if (v___x_3804_ == 0)
{
goto v___jp_3768_;
}
else
{
goto v___jp_3791_;
}
}
else
{
goto v___jp_3791_;
}
}
v___jp_3805_:
{
uint32_t v___x_3807_; uint8_t v___x_3808_; 
v___x_3807_ = 97;
v___x_3808_ = lean_uint32_dec_le(v___x_3807_, v___y_3806_);
if (v___x_3808_ == 0)
{
v___y_3801_ = v___y_3806_;
goto v___jp_3800_;
}
else
{
uint32_t v___x_3809_; uint8_t v___x_3810_; 
v___x_3809_ = 122;
v___x_3810_ = lean_uint32_dec_le(v___y_3806_, v___x_3809_);
if (v___x_3810_ == 0)
{
v___y_3801_ = v___y_3806_;
goto v___jp_3800_;
}
else
{
goto v___jp_3791_;
}
}
}
v___jp_3811_:
{
uint32_t v___x_3813_; uint8_t v___x_3814_; 
v___x_3813_ = 65;
v___x_3814_ = lean_uint32_dec_le(v___x_3813_, v___y_3812_);
if (v___x_3814_ == 0)
{
v___y_3806_ = v___y_3812_;
goto v___jp_3805_;
}
else
{
uint32_t v___x_3815_; uint8_t v___x_3816_; 
v___x_3815_ = 90;
v___x_3816_ = lean_uint32_dec_le(v___y_3812_, v___x_3815_);
if (v___x_3816_ == 0)
{
v___y_3806_ = v___y_3812_;
goto v___jp_3805_;
}
else
{
goto v___jp_3791_;
}
}
}
v___jp_3817_:
{
lean_object* v___x_3818_; uint8_t v_decide_3819_; 
v___x_3818_ = lean_string_utf8_byte_size(v___x_3742_);
v_decide_3819_ = lean_nat_dec_eq(v___x_3738_, v___x_3818_);
if (v_decide_3819_ == 0)
{
uint32_t v___x_3820_; 
v___x_3820_ = lean_string_utf8_get_fast(v___x_3742_, v___x_3738_);
v___y_3812_ = v___x_3820_;
goto v___jp_3811_;
}
else
{
uint32_t v___x_3821_; 
v___x_3821_ = 65;
v___y_3812_ = v___x_3821_;
goto v___jp_3811_;
}
}
v___jp_3822_:
{
lean_object* v___x_3823_; uint8_t v___x_3824_; 
v___x_3823_ = lean_unsigned_to_nat(1u);
v___x_3824_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v___x_3742_, v___x_3823_);
if (v___x_3824_ == 0)
{
goto v___jp_3817_;
}
else
{
lean_object* v___x_3825_; 
lean_inc_ref(v___x_3742_);
v___x_3825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3825_, 0, v___x_3742_);
v___y_3744_ = v___x_3825_;
goto v___jp_3743_;
}
}
}
else
{
lean_object* v_a_3846_; lean_object* v_a_3847_; lean_object* v___x_3849_; uint8_t v_isShared_3850_; uint8_t v_isSharedCheck_3854_; 
v_a_3846_ = lean_ctor_get(v___x_3739_, 0);
v_a_3847_ = lean_ctor_get(v___x_3739_, 1);
v_isSharedCheck_3854_ = !lean_is_exclusive(v___x_3739_);
if (v_isSharedCheck_3854_ == 0)
{
v___x_3849_ = v___x_3739_;
v_isShared_3850_ = v_isSharedCheck_3854_;
goto v_resetjp_3848_;
}
else
{
lean_inc(v_a_3847_);
lean_inc(v_a_3846_);
lean_dec(v___x_3739_);
v___x_3849_ = lean_box(0);
v_isShared_3850_ = v_isSharedCheck_3854_;
goto v_resetjp_3848_;
}
v_resetjp_3848_:
{
lean_object* v___x_3852_; 
if (v_isShared_3850_ == 0)
{
v___x_3852_ = v___x_3849_;
goto v_reusejp_3851_;
}
else
{
lean_object* v_reuseFailAlloc_3853_; 
v_reuseFailAlloc_3853_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3853_, 0, v_a_3846_);
lean_ctor_set(v_reuseFailAlloc_3853_, 1, v_a_3847_);
v___x_3852_ = v_reuseFailAlloc_3853_;
goto v_reusejp_3851_;
}
v_reusejp_3851_:
{
return v___x_3852_;
}
}
}
}
v___jp_3726_:
{
lean_object* v___x_3731_; lean_object* v___x_3732_; 
v___x_3731_ = l_Lean_Fmt_Layouts_prefixOperator(v___y_3727_, v___y_3728_, v___y_3730_);
v___x_3732_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3732_, 0, v___x_3731_);
lean_ctor_set(v___x_3732_, 1, v___y_3729_);
return v___x_3732_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixOperator___boxed(lean_object* v_stx_3855_, lean_object* v_a_3856_, lean_object* v_a_3857_){
_start:
{
lean_object* v_res_3858_; 
v_res_3858_ = l_Lean_Fmt_fmtPrefixOperator(v_stx_3855_, v_a_3856_, v_a_3857_);
lean_dec_ref(v_a_3856_);
lean_dec(v_stx_3855_);
return v_res_3858_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1(lean_object* v_s_3859_, lean_object* v_inst_3860_, lean_object* v_R_3861_, lean_object* v_a_3862_, uint8_t v_b_3863_, lean_object* v_c_3864_){
_start:
{
uint8_t v___x_3865_; 
v___x_3865_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3859_, v_a_3862_, v_b_3863_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___boxed(lean_object* v_s_3866_, lean_object* v_inst_3867_, lean_object* v_R_3868_, lean_object* v_a_3869_, lean_object* v_b_3870_, lean_object* v_c_3871_){
_start:
{
uint8_t v_b_boxed_3872_; uint8_t v_res_3873_; lean_object* v_r_3874_; 
v_b_boxed_3872_ = lean_unbox(v_b_3870_);
v_res_3873_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1(v_s_3866_, v_inst_3867_, v_R_3868_, v_a_3869_, v_b_boxed_3872_, v_c_3871_);
lean_dec_ref(v_s_3866_);
v_r_3874_ = lean_box(v_res_3873_);
return v_r_3874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixOperator(lean_object* v_stx_3875_, lean_object* v_a_3876_, lean_object* v_a_3877_){
_start:
{
lean_object* v___x_3878_; lean_object* v___x_3879_; uint8_t v___x_3880_; 
v___x_3878_ = l_Lean_Syntax_getNumArgs(v_stx_3875_);
v___x_3879_ = lean_unsigned_to_nat(2u);
v___x_3880_ = lean_nat_dec_eq(v___x_3878_, v___x_3879_);
lean_dec(v___x_3878_);
if (v___x_3880_ == 0)
{
lean_object* v___x_3881_; lean_object* v___x_3882_; 
v___x_3881_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3882_, 0, v___x_3881_);
lean_ctor_set(v___x_3882_, 1, v_a_3877_);
return v___x_3882_;
}
else
{
lean_object* v___x_3883_; lean_object* v___x_3884_; 
v___x_3883_ = lean_unsigned_to_nat(0u);
v___x_3884_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3875_, v___x_3883_, v_a_3877_);
if (lean_obj_tag(v___x_3884_) == 0)
{
lean_object* v_a_3885_; lean_object* v_a_3886_; lean_object* v___x_3887_; 
v_a_3885_ = lean_ctor_get(v___x_3884_, 0);
lean_inc(v_a_3885_);
v_a_3886_ = lean_ctor_get(v___x_3884_, 1);
lean_inc(v_a_3886_);
lean_dec_ref_known(v___x_3884_, 2);
v___x_3887_ = l_Lean_Fmt_fmt(v_a_3885_, v_a_3876_, v_a_3886_);
if (lean_obj_tag(v___x_3887_) == 0)
{
lean_object* v_a_3888_; lean_object* v_a_3889_; lean_object* v___x_3891_; uint8_t v_isShared_3892_; uint8_t v_isSharedCheck_4000_; 
v_a_3888_ = lean_ctor_get(v___x_3887_, 0);
v_a_3889_ = lean_ctor_get(v___x_3887_, 1);
v_isSharedCheck_4000_ = !lean_is_exclusive(v___x_3887_);
if (v_isSharedCheck_4000_ == 0)
{
v___x_3891_ = v___x_3887_;
v_isShared_3892_ = v_isSharedCheck_4000_;
goto v_resetjp_3890_;
}
else
{
lean_inc(v_a_3889_);
lean_inc(v_a_3888_);
lean_dec(v___x_3887_);
v___x_3891_ = lean_box(0);
v_isShared_3892_ = v_isSharedCheck_4000_;
goto v_resetjp_3890_;
}
v_resetjp_3890_:
{
lean_object* v___y_3894_; lean_object* v___y_3895_; uint8_t v___y_3896_; lean_object* v___x_3901_; lean_object* v___x_3902_; 
v___x_3901_ = lean_unsigned_to_nat(1u);
v___x_3902_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3875_, v___x_3901_, v_a_3889_);
if (lean_obj_tag(v___x_3902_) == 0)
{
lean_object* v_a_3903_; lean_object* v_a_3904_; lean_object* v___x_3905_; lean_object* v___y_3907_; lean_object* v___y_3926_; lean_object* v_startInclusive_3927_; lean_object* v_endExclusive_3928_; uint32_t v___y_3947_; uint32_t v___y_3952_; uint32_t v___y_3958_; lean_object* v___x_3971_; uint8_t v___x_3972_; 
v_a_3903_ = lean_ctor_get(v___x_3902_, 0);
lean_inc(v_a_3903_);
v_a_3904_ = lean_ctor_get(v___x_3902_, 1);
lean_inc(v_a_3904_);
lean_dec_ref_known(v___x_3902_, 2);
v___x_3905_ = l_Lean_Syntax_getAtomVal(v_a_3903_);
v___x_3971_ = lean_string_utf8_byte_size(v___x_3905_);
v___x_3972_ = lean_nat_dec_lt(v___x_3883_, v___x_3971_);
if (v___x_3972_ == 0)
{
lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; 
v___x_3973_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3974_ = lean_string_append(v___x_3973_, v___x_3905_);
v___x_3975_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3976_ = lean_string_append(v___x_3974_, v___x_3975_);
v___x_3977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3977_, 0, v___x_3976_);
v___y_3907_ = v___x_3977_;
goto v___jp_3906_;
}
else
{
uint8_t v_c_3978_; uint8_t v___x_3987_; uint8_t v___x_3988_; 
v_c_3978_ = lean_string_get_byte_fast(v___x_3905_, v___x_3883_);
v___x_3987_ = 97;
v___x_3988_ = lean_uint8_dec_le(v___x_3987_, v_c_3978_);
if (v___x_3988_ == 0)
{
goto v___jp_3982_;
}
else
{
uint8_t v___x_3989_; uint8_t v___x_3990_; 
v___x_3989_ = 122;
v___x_3990_ = lean_uint8_dec_le(v_c_3978_, v___x_3989_);
if (v___x_3990_ == 0)
{
goto v___jp_3982_;
}
else
{
goto v___jp_3968_;
}
}
v___jp_3979_:
{
uint8_t v___x_3980_; uint8_t v___x_3981_; 
v___x_3980_ = 95;
v___x_3981_ = lean_uint8_dec_eq(v_c_3978_, v___x_3980_);
if (v___x_3981_ == 0)
{
goto v___jp_3963_;
}
else
{
goto v___jp_3968_;
}
}
v___jp_3982_:
{
uint8_t v___x_3983_; uint8_t v___x_3984_; 
v___x_3983_ = 65;
v___x_3984_ = lean_uint8_dec_le(v___x_3983_, v_c_3978_);
if (v___x_3984_ == 0)
{
goto v___jp_3979_;
}
else
{
uint8_t v___x_3985_; uint8_t v___x_3986_; 
v___x_3985_ = 90;
v___x_3986_ = lean_uint8_dec_le(v_c_3978_, v___x_3985_);
if (v___x_3986_ == 0)
{
goto v___jp_3979_;
}
else
{
goto v___jp_3968_;
}
}
}
}
v___jp_3906_:
{
lean_object* v___x_3908_; 
v___x_3908_ = l_Lean_Fmt_fmt(v_a_3903_, v_a_3876_, v_a_3904_);
if (lean_obj_tag(v___x_3908_) == 0)
{
lean_object* v_a_3909_; lean_object* v_a_3910_; lean_object* v___x_3911_; uint8_t v___x_3912_; 
v_a_3909_ = lean_ctor_get(v___x_3908_, 0);
lean_inc(v_a_3909_);
v_a_3910_ = lean_ctor_get(v___x_3908_, 1);
lean_inc(v_a_3910_);
lean_dec_ref_known(v___x_3908_, 2);
v___x_3911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3911_, 0, v___x_3905_);
v___x_3912_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v___y_3907_, v___x_3911_);
lean_dec_ref_known(v___x_3911_, 1);
lean_dec(v___y_3907_);
if (v___x_3912_ == 0)
{
uint8_t v___x_3913_; 
v___x_3913_ = 0;
v___y_3894_ = v_a_3909_;
v___y_3895_ = v_a_3910_;
v___y_3896_ = v___x_3913_;
goto v___jp_3893_;
}
else
{
uint8_t v___x_3914_; 
v___x_3914_ = 1;
v___y_3894_ = v_a_3909_;
v___y_3895_ = v_a_3910_;
v___y_3896_ = v___x_3914_;
goto v___jp_3893_;
}
}
else
{
lean_dec(v___y_3907_);
lean_dec_ref(v___x_3905_);
lean_del_object(v___x_3891_);
lean_dec(v_a_3888_);
return v___x_3908_;
}
}
v___jp_3915_:
{
lean_object* v___x_3916_; lean_object* v___x_3917_; uint8_t v___x_3918_; 
v___x_3916_ = lean_string_utf8_byte_size(v___x_3905_);
lean_inc_ref(v___x_3905_);
v___x_3917_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3917_, 0, v___x_3905_);
lean_ctor_set(v___x_3917_, 1, v___x_3883_);
lean_ctor_set(v___x_3917_, 2, v___x_3916_);
v___x_3918_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v___x_3917_);
lean_dec_ref_known(v___x_3917_, 3);
if (v___x_3918_ == 0)
{
lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___x_3922_; lean_object* v___x_3923_; 
v___x_3919_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3920_ = lean_string_append(v___x_3919_, v___x_3905_);
v___x_3921_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3922_ = lean_string_append(v___x_3920_, v___x_3921_);
v___x_3923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3923_, 0, v___x_3922_);
v___y_3907_ = v___x_3923_;
goto v___jp_3906_;
}
else
{
lean_object* v___x_3924_; 
v___x_3924_ = lean_box(0);
v___y_3907_ = v___x_3924_;
goto v___jp_3906_;
}
}
v___jp_3925_:
{
lean_object* v___x_3929_; lean_object* v___x_3930_; uint8_t v_decide_3931_; 
v___x_3929_ = l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(v___y_3926_, v___x_3883_);
lean_dec_ref(v___y_3926_);
v___x_3930_ = lean_nat_sub(v_endExclusive_3928_, v_startInclusive_3927_);
lean_dec(v_startInclusive_3927_);
lean_dec(v_endExclusive_3928_);
v_decide_3931_ = lean_nat_dec_eq(v___x_3929_, v___x_3930_);
lean_dec(v___x_3930_);
lean_dec(v___x_3929_);
if (v_decide_3931_ == 0)
{
goto v___jp_3915_;
}
else
{
lean_object* v___x_3932_; 
lean_inc_ref(v___x_3905_);
v___x_3932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3932_, 0, v___x_3905_);
v___y_3907_ = v___x_3932_;
goto v___jp_3906_;
}
}
v___jp_3933_:
{
lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v_startInclusive_3936_; lean_object* v_endExclusive_3937_; 
v___x_3934_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_3935_ = l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(v___x_3934_);
v_startInclusive_3936_ = lean_ctor_get(v___x_3935_, 1);
lean_inc(v_startInclusive_3936_);
v_endExclusive_3937_ = lean_ctor_get(v___x_3935_, 2);
lean_inc(v_endExclusive_3937_);
v___y_3926_ = v___x_3935_;
v_startInclusive_3927_ = v_startInclusive_3936_;
v_endExclusive_3928_ = v_endExclusive_3937_;
goto v___jp_3925_;
}
v___jp_3938_:
{
lean_object* v___x_3939_; lean_object* v___x_3940_; lean_object* v___x_3941_; uint8_t v___x_3942_; 
v___x_3939_ = lean_string_utf8_byte_size(v___x_3905_);
lean_inc_ref(v___x_3905_);
v___x_3940_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3940_, 0, v___x_3905_);
lean_ctor_set(v___x_3940_, 1, v___x_3883_);
lean_ctor_set(v___x_3940_, 2, v___x_3939_);
v___x_3941_ = l_Substring_Raw_nextn(v___x_3940_, v___x_3901_, v___x_3883_);
lean_dec_ref_known(v___x_3940_, 3);
v___x_3942_ = lean_string_is_valid_pos(v___x_3905_, v___x_3941_);
if (v___x_3942_ == 0)
{
lean_dec(v___x_3941_);
goto v___jp_3933_;
}
else
{
uint8_t v___x_3943_; 
v___x_3943_ = lean_string_is_valid_pos(v___x_3905_, v___x_3939_);
if (v___x_3943_ == 0)
{
lean_dec(v___x_3941_);
goto v___jp_3933_;
}
else
{
uint8_t v___x_3944_; 
v___x_3944_ = lean_nat_dec_le(v___x_3941_, v___x_3939_);
if (v___x_3944_ == 0)
{
lean_dec(v___x_3941_);
goto v___jp_3933_;
}
else
{
lean_object* v___x_3945_; 
lean_inc(v___x_3941_);
lean_inc_ref(v___x_3905_);
v___x_3945_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3945_, 0, v___x_3905_);
lean_ctor_set(v___x_3945_, 1, v___x_3941_);
lean_ctor_set(v___x_3945_, 2, v___x_3939_);
v___y_3926_ = v___x_3945_;
v_startInclusive_3927_ = v___x_3941_;
v_endExclusive_3928_ = v___x_3939_;
goto v___jp_3925_;
}
}
}
}
v___jp_3946_:
{
uint32_t v___x_3948_; uint8_t v___x_3949_; 
v___x_3948_ = 95;
v___x_3949_ = lean_uint32_dec_eq(v___y_3947_, v___x_3948_);
if (v___x_3949_ == 0)
{
uint8_t v___x_3950_; 
v___x_3950_ = l_Lean_isLetterLike(v___y_3947_);
if (v___x_3950_ == 0)
{
goto v___jp_3915_;
}
else
{
goto v___jp_3938_;
}
}
else
{
goto v___jp_3938_;
}
}
v___jp_3951_:
{
uint32_t v___x_3953_; uint8_t v___x_3954_; 
v___x_3953_ = 97;
v___x_3954_ = lean_uint32_dec_le(v___x_3953_, v___y_3952_);
if (v___x_3954_ == 0)
{
v___y_3947_ = v___y_3952_;
goto v___jp_3946_;
}
else
{
uint32_t v___x_3955_; uint8_t v___x_3956_; 
v___x_3955_ = 122;
v___x_3956_ = lean_uint32_dec_le(v___y_3952_, v___x_3955_);
if (v___x_3956_ == 0)
{
v___y_3947_ = v___y_3952_;
goto v___jp_3946_;
}
else
{
goto v___jp_3938_;
}
}
}
v___jp_3957_:
{
uint32_t v___x_3959_; uint8_t v___x_3960_; 
v___x_3959_ = 65;
v___x_3960_ = lean_uint32_dec_le(v___x_3959_, v___y_3958_);
if (v___x_3960_ == 0)
{
v___y_3952_ = v___y_3958_;
goto v___jp_3951_;
}
else
{
uint32_t v___x_3961_; uint8_t v___x_3962_; 
v___x_3961_ = 90;
v___x_3962_ = lean_uint32_dec_le(v___y_3958_, v___x_3961_);
if (v___x_3962_ == 0)
{
v___y_3952_ = v___y_3958_;
goto v___jp_3951_;
}
else
{
goto v___jp_3938_;
}
}
}
v___jp_3963_:
{
lean_object* v___x_3964_; uint8_t v_decide_3965_; 
v___x_3964_ = lean_string_utf8_byte_size(v___x_3905_);
v_decide_3965_ = lean_nat_dec_eq(v___x_3883_, v___x_3964_);
if (v_decide_3965_ == 0)
{
uint32_t v___x_3966_; 
v___x_3966_ = lean_string_utf8_get_fast(v___x_3905_, v___x_3883_);
v___y_3958_ = v___x_3966_;
goto v___jp_3957_;
}
else
{
uint32_t v___x_3967_; 
v___x_3967_ = 65;
v___y_3958_ = v___x_3967_;
goto v___jp_3957_;
}
}
v___jp_3968_:
{
uint8_t v___x_3969_; 
v___x_3969_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v___x_3905_, v___x_3901_);
if (v___x_3969_ == 0)
{
goto v___jp_3963_;
}
else
{
lean_object* v___x_3970_; 
lean_inc_ref(v___x_3905_);
v___x_3970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3970_, 0, v___x_3905_);
v___y_3907_ = v___x_3970_;
goto v___jp_3906_;
}
}
}
else
{
lean_object* v_a_3991_; lean_object* v_a_3992_; lean_object* v___x_3994_; uint8_t v_isShared_3995_; uint8_t v_isSharedCheck_3999_; 
lean_del_object(v___x_3891_);
lean_dec(v_a_3888_);
v_a_3991_ = lean_ctor_get(v___x_3902_, 0);
v_a_3992_ = lean_ctor_get(v___x_3902_, 1);
v_isSharedCheck_3999_ = !lean_is_exclusive(v___x_3902_);
if (v_isSharedCheck_3999_ == 0)
{
v___x_3994_ = v___x_3902_;
v_isShared_3995_ = v_isSharedCheck_3999_;
goto v_resetjp_3993_;
}
else
{
lean_inc(v_a_3992_);
lean_inc(v_a_3991_);
lean_dec(v___x_3902_);
v___x_3994_ = lean_box(0);
v_isShared_3995_ = v_isSharedCheck_3999_;
goto v_resetjp_3993_;
}
v_resetjp_3993_:
{
lean_object* v___x_3997_; 
if (v_isShared_3995_ == 0)
{
v___x_3997_ = v___x_3994_;
goto v_reusejp_3996_;
}
else
{
lean_object* v_reuseFailAlloc_3998_; 
v_reuseFailAlloc_3998_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3998_, 0, v_a_3991_);
lean_ctor_set(v_reuseFailAlloc_3998_, 1, v_a_3992_);
v___x_3997_ = v_reuseFailAlloc_3998_;
goto v_reusejp_3996_;
}
v_reusejp_3996_:
{
return v___x_3997_;
}
}
}
v___jp_3893_:
{
lean_object* v___x_3897_; lean_object* v___x_3899_; 
v___x_3897_ = l_Lean_Fmt_Layouts_postfixOperator(v_a_3888_, v___y_3894_, v___y_3896_);
if (v_isShared_3892_ == 0)
{
lean_ctor_set(v___x_3891_, 1, v___y_3895_);
lean_ctor_set(v___x_3891_, 0, v___x_3897_);
v___x_3899_ = v___x_3891_;
goto v_reusejp_3898_;
}
else
{
lean_object* v_reuseFailAlloc_3900_; 
v_reuseFailAlloc_3900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3900_, 0, v___x_3897_);
lean_ctor_set(v_reuseFailAlloc_3900_, 1, v___y_3895_);
v___x_3899_ = v_reuseFailAlloc_3900_;
goto v_reusejp_3898_;
}
v_reusejp_3898_:
{
return v___x_3899_;
}
}
}
}
else
{
return v___x_3887_;
}
}
else
{
lean_object* v_a_4001_; lean_object* v_a_4002_; lean_object* v___x_4004_; uint8_t v_isShared_4005_; uint8_t v_isSharedCheck_4009_; 
v_a_4001_ = lean_ctor_get(v___x_3884_, 0);
v_a_4002_ = lean_ctor_get(v___x_3884_, 1);
v_isSharedCheck_4009_ = !lean_is_exclusive(v___x_3884_);
if (v_isSharedCheck_4009_ == 0)
{
v___x_4004_ = v___x_3884_;
v_isShared_4005_ = v_isSharedCheck_4009_;
goto v_resetjp_4003_;
}
else
{
lean_inc(v_a_4002_);
lean_inc(v_a_4001_);
lean_dec(v___x_3884_);
v___x_4004_ = lean_box(0);
v_isShared_4005_ = v_isSharedCheck_4009_;
goto v_resetjp_4003_;
}
v_resetjp_4003_:
{
lean_object* v___x_4007_; 
if (v_isShared_4005_ == 0)
{
v___x_4007_ = v___x_4004_;
goto v_reusejp_4006_;
}
else
{
lean_object* v_reuseFailAlloc_4008_; 
v_reuseFailAlloc_4008_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4008_, 0, v_a_4001_);
lean_ctor_set(v_reuseFailAlloc_4008_, 1, v_a_4002_);
v___x_4007_ = v_reuseFailAlloc_4008_;
goto v_reusejp_4006_;
}
v_reusejp_4006_:
{
return v___x_4007_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixOperator___boxed(lean_object* v_stx_4010_, lean_object* v_a_4011_, lean_object* v_a_4012_){
_start:
{
lean_object* v_res_4013_; 
v_res_4013_ = l_Lean_Fmt_fmtPostfixOperator(v_stx_4010_, v_a_4011_, v_a_4012_);
lean_dec_ref(v_a_4011_);
lean_dec(v_stx_4010_);
return v_res_4013_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(size_t v_sz_4014_, size_t v_i_4015_, lean_object* v_bs_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_){
_start:
{
uint8_t v___x_4019_; 
v___x_4019_ = lean_usize_dec_lt(v_i_4015_, v_sz_4014_);
if (v___x_4019_ == 0)
{
lean_object* v___x_4020_; 
v___x_4020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4020_, 0, v_bs_4016_);
lean_ctor_set(v___x_4020_, 1, v___y_4018_);
return v___x_4020_;
}
else
{
lean_object* v_v_4021_; lean_object* v_elseTk_4022_; lean_object* v_ifTk_4023_; lean_object* v_cond_4024_; lean_object* v_thenTk_4025_; lean_object* v_body_4026_; lean_object* v___x_4028_; uint8_t v_isShared_4029_; uint8_t v_isSharedCheck_4087_; 
v_v_4021_ = lean_array_uget(v_bs_4016_, v_i_4015_);
v_elseTk_4022_ = lean_ctor_get(v_v_4021_, 0);
v_ifTk_4023_ = lean_ctor_get(v_v_4021_, 1);
v_cond_4024_ = lean_ctor_get(v_v_4021_, 2);
v_thenTk_4025_ = lean_ctor_get(v_v_4021_, 3);
v_body_4026_ = lean_ctor_get(v_v_4021_, 4);
v_isSharedCheck_4087_ = !lean_is_exclusive(v_v_4021_);
if (v_isSharedCheck_4087_ == 0)
{
v___x_4028_ = v_v_4021_;
v_isShared_4029_ = v_isSharedCheck_4087_;
goto v_resetjp_4027_;
}
else
{
lean_inc(v_body_4026_);
lean_inc(v_thenTk_4025_);
lean_inc(v_cond_4024_);
lean_inc(v_ifTk_4023_);
lean_inc(v_elseTk_4022_);
lean_dec(v_v_4021_);
v___x_4028_ = lean_box(0);
v_isShared_4029_ = v_isSharedCheck_4087_;
goto v_resetjp_4027_;
}
v_resetjp_4027_:
{
lean_object* v___x_4030_; 
v___x_4030_ = l_Lean_Fmt_fmt(v_elseTk_4022_, v___y_4017_, v___y_4018_);
if (lean_obj_tag(v___x_4030_) == 0)
{
lean_object* v_a_4031_; lean_object* v_a_4032_; lean_object* v___x_4033_; 
v_a_4031_ = lean_ctor_get(v___x_4030_, 0);
lean_inc(v_a_4031_);
v_a_4032_ = lean_ctor_get(v___x_4030_, 1);
lean_inc(v_a_4032_);
lean_dec_ref_known(v___x_4030_, 2);
v___x_4033_ = l_Lean_Fmt_fmt(v_ifTk_4023_, v___y_4017_, v_a_4032_);
if (lean_obj_tag(v___x_4033_) == 0)
{
lean_object* v_a_4034_; lean_object* v_a_4035_; lean_object* v___x_4036_; 
v_a_4034_ = lean_ctor_get(v___x_4033_, 0);
lean_inc(v_a_4034_);
v_a_4035_ = lean_ctor_get(v___x_4033_, 1);
lean_inc(v_a_4035_);
lean_dec_ref_known(v___x_4033_, 2);
v___x_4036_ = l_Lean_Fmt_fmt(v_thenTk_4025_, v___y_4017_, v_a_4035_);
if (lean_obj_tag(v___x_4036_) == 0)
{
lean_object* v_a_4037_; lean_object* v_a_4038_; lean_object* v___x_4039_; 
v_a_4037_ = lean_ctor_get(v___x_4036_, 0);
lean_inc(v_a_4037_);
v_a_4038_ = lean_ctor_get(v___x_4036_, 1);
lean_inc(v_a_4038_);
lean_dec_ref_known(v___x_4036_, 2);
v___x_4039_ = l_Lean_Fmt_fmt(v_body_4026_, v___y_4017_, v_a_4038_);
if (lean_obj_tag(v___x_4039_) == 0)
{
lean_object* v_a_4040_; lean_object* v_a_4041_; lean_object* v___x_4042_; lean_object* v_bs_x27_4043_; lean_object* v___x_4045_; 
v_a_4040_ = lean_ctor_get(v___x_4039_, 0);
lean_inc(v_a_4040_);
v_a_4041_ = lean_ctor_get(v___x_4039_, 1);
lean_inc(v_a_4041_);
lean_dec_ref_known(v___x_4039_, 2);
v___x_4042_ = lean_unsigned_to_nat(0u);
v_bs_x27_4043_ = lean_array_uset(v_bs_4016_, v_i_4015_, v___x_4042_);
if (v_isShared_4029_ == 0)
{
lean_ctor_set(v___x_4028_, 4, v_a_4040_);
lean_ctor_set(v___x_4028_, 3, v_a_4037_);
lean_ctor_set(v___x_4028_, 1, v_a_4034_);
lean_ctor_set(v___x_4028_, 0, v_a_4031_);
v___x_4045_ = v___x_4028_;
goto v_reusejp_4044_;
}
else
{
lean_object* v_reuseFailAlloc_4050_; 
v_reuseFailAlloc_4050_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4050_, 0, v_a_4031_);
lean_ctor_set(v_reuseFailAlloc_4050_, 1, v_a_4034_);
lean_ctor_set(v_reuseFailAlloc_4050_, 2, v_cond_4024_);
lean_ctor_set(v_reuseFailAlloc_4050_, 3, v_a_4037_);
lean_ctor_set(v_reuseFailAlloc_4050_, 4, v_a_4040_);
v___x_4045_ = v_reuseFailAlloc_4050_;
goto v_reusejp_4044_;
}
v_reusejp_4044_:
{
size_t v___x_4046_; size_t v___x_4047_; lean_object* v___x_4048_; 
v___x_4046_ = ((size_t)1ULL);
v___x_4047_ = lean_usize_add(v_i_4015_, v___x_4046_);
v___x_4048_ = lean_array_uset(v_bs_x27_4043_, v_i_4015_, v___x_4045_);
v_i_4015_ = v___x_4047_;
v_bs_4016_ = v___x_4048_;
v___y_4018_ = v_a_4041_;
goto _start;
}
}
else
{
lean_object* v_a_4051_; lean_object* v_a_4052_; lean_object* v___x_4054_; uint8_t v_isShared_4055_; uint8_t v_isSharedCheck_4059_; 
lean_dec(v_a_4037_);
lean_dec(v_a_4034_);
lean_dec(v_a_4031_);
lean_del_object(v___x_4028_);
lean_dec_ref(v_cond_4024_);
lean_dec_ref(v_bs_4016_);
v_a_4051_ = lean_ctor_get(v___x_4039_, 0);
v_a_4052_ = lean_ctor_get(v___x_4039_, 1);
v_isSharedCheck_4059_ = !lean_is_exclusive(v___x_4039_);
if (v_isSharedCheck_4059_ == 0)
{
v___x_4054_ = v___x_4039_;
v_isShared_4055_ = v_isSharedCheck_4059_;
goto v_resetjp_4053_;
}
else
{
lean_inc(v_a_4052_);
lean_inc(v_a_4051_);
lean_dec(v___x_4039_);
v___x_4054_ = lean_box(0);
v_isShared_4055_ = v_isSharedCheck_4059_;
goto v_resetjp_4053_;
}
v_resetjp_4053_:
{
lean_object* v___x_4057_; 
if (v_isShared_4055_ == 0)
{
v___x_4057_ = v___x_4054_;
goto v_reusejp_4056_;
}
else
{
lean_object* v_reuseFailAlloc_4058_; 
v_reuseFailAlloc_4058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4058_, 0, v_a_4051_);
lean_ctor_set(v_reuseFailAlloc_4058_, 1, v_a_4052_);
v___x_4057_ = v_reuseFailAlloc_4058_;
goto v_reusejp_4056_;
}
v_reusejp_4056_:
{
return v___x_4057_;
}
}
}
}
else
{
lean_object* v_a_4060_; lean_object* v_a_4061_; lean_object* v___x_4063_; uint8_t v_isShared_4064_; uint8_t v_isSharedCheck_4068_; 
lean_dec(v_a_4034_);
lean_dec(v_a_4031_);
lean_del_object(v___x_4028_);
lean_dec(v_body_4026_);
lean_dec_ref(v_cond_4024_);
lean_dec_ref(v_bs_4016_);
v_a_4060_ = lean_ctor_get(v___x_4036_, 0);
v_a_4061_ = lean_ctor_get(v___x_4036_, 1);
v_isSharedCheck_4068_ = !lean_is_exclusive(v___x_4036_);
if (v_isSharedCheck_4068_ == 0)
{
v___x_4063_ = v___x_4036_;
v_isShared_4064_ = v_isSharedCheck_4068_;
goto v_resetjp_4062_;
}
else
{
lean_inc(v_a_4061_);
lean_inc(v_a_4060_);
lean_dec(v___x_4036_);
v___x_4063_ = lean_box(0);
v_isShared_4064_ = v_isSharedCheck_4068_;
goto v_resetjp_4062_;
}
v_resetjp_4062_:
{
lean_object* v___x_4066_; 
if (v_isShared_4064_ == 0)
{
v___x_4066_ = v___x_4063_;
goto v_reusejp_4065_;
}
else
{
lean_object* v_reuseFailAlloc_4067_; 
v_reuseFailAlloc_4067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4067_, 0, v_a_4060_);
lean_ctor_set(v_reuseFailAlloc_4067_, 1, v_a_4061_);
v___x_4066_ = v_reuseFailAlloc_4067_;
goto v_reusejp_4065_;
}
v_reusejp_4065_:
{
return v___x_4066_;
}
}
}
}
else
{
lean_object* v_a_4069_; lean_object* v_a_4070_; lean_object* v___x_4072_; uint8_t v_isShared_4073_; uint8_t v_isSharedCheck_4077_; 
lean_dec(v_a_4031_);
lean_del_object(v___x_4028_);
lean_dec(v_body_4026_);
lean_dec(v_thenTk_4025_);
lean_dec_ref(v_cond_4024_);
lean_dec_ref(v_bs_4016_);
v_a_4069_ = lean_ctor_get(v___x_4033_, 0);
v_a_4070_ = lean_ctor_get(v___x_4033_, 1);
v_isSharedCheck_4077_ = !lean_is_exclusive(v___x_4033_);
if (v_isSharedCheck_4077_ == 0)
{
v___x_4072_ = v___x_4033_;
v_isShared_4073_ = v_isSharedCheck_4077_;
goto v_resetjp_4071_;
}
else
{
lean_inc(v_a_4070_);
lean_inc(v_a_4069_);
lean_dec(v___x_4033_);
v___x_4072_ = lean_box(0);
v_isShared_4073_ = v_isSharedCheck_4077_;
goto v_resetjp_4071_;
}
v_resetjp_4071_:
{
lean_object* v___x_4075_; 
if (v_isShared_4073_ == 0)
{
v___x_4075_ = v___x_4072_;
goto v_reusejp_4074_;
}
else
{
lean_object* v_reuseFailAlloc_4076_; 
v_reuseFailAlloc_4076_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4076_, 0, v_a_4069_);
lean_ctor_set(v_reuseFailAlloc_4076_, 1, v_a_4070_);
v___x_4075_ = v_reuseFailAlloc_4076_;
goto v_reusejp_4074_;
}
v_reusejp_4074_:
{
return v___x_4075_;
}
}
}
}
else
{
lean_object* v_a_4078_; lean_object* v_a_4079_; lean_object* v___x_4081_; uint8_t v_isShared_4082_; uint8_t v_isSharedCheck_4086_; 
lean_del_object(v___x_4028_);
lean_dec(v_body_4026_);
lean_dec(v_thenTk_4025_);
lean_dec_ref(v_cond_4024_);
lean_dec(v_ifTk_4023_);
lean_dec_ref(v_bs_4016_);
v_a_4078_ = lean_ctor_get(v___x_4030_, 0);
v_a_4079_ = lean_ctor_get(v___x_4030_, 1);
v_isSharedCheck_4086_ = !lean_is_exclusive(v___x_4030_);
if (v_isSharedCheck_4086_ == 0)
{
v___x_4081_ = v___x_4030_;
v_isShared_4082_ = v_isSharedCheck_4086_;
goto v_resetjp_4080_;
}
else
{
lean_inc(v_a_4079_);
lean_inc(v_a_4078_);
lean_dec(v___x_4030_);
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
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1___boxed(lean_object* v_sz_4088_, lean_object* v_i_4089_, lean_object* v_bs_4090_, lean_object* v___y_4091_, lean_object* v___y_4092_){
_start:
{
size_t v_sz_boxed_4093_; size_t v_i_boxed_4094_; lean_object* v_res_4095_; 
v_sz_boxed_4093_ = lean_unbox_usize(v_sz_4088_);
lean_dec(v_sz_4088_);
v_i_boxed_4094_ = lean_unbox_usize(v_i_4089_);
lean_dec(v_i_4089_);
v_res_4095_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(v_sz_boxed_4093_, v_i_boxed_4094_, v_bs_4090_, v___y_4091_, v___y_4092_);
lean_dec_ref(v___y_4091_);
return v_res_4095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(lean_object* v_a_4096_, lean_object* v_x_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_){
_start:
{
lean_object* v___x_4100_; lean_object* v___x_4101_; 
v___x_4100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4100_, 0, v_a_4096_);
v___x_4101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4101_, 0, v___x_4100_);
lean_ctor_set(v___x_4101_, 1, v___y_4099_);
return v___x_4101_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0___boxed(lean_object* v_a_4102_, lean_object* v_x_4103_, lean_object* v___y_4104_, lean_object* v___y_4105_){
_start:
{
lean_object* v_res_4106_; 
v_res_4106_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4102_, v_x_4103_, v___y_4104_, v___y_4105_);
lean_dec_ref(v___y_4104_);
lean_dec_ref(v_x_4103_);
return v_res_4106_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(lean_object* v___x_4107_, lean_object* v_val_4108_, lean_object* v_elseIfs_4109_, lean_object* v_ifTk_4110_, lean_object* v_cond_4111_, lean_object* v_thenTk_4112_, lean_object* v_thenBody_4113_, lean_object* v_a_4114_, lean_object* v_____r_4115_, lean_object* v_elseBody_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_){
_start:
{
lean_object* v___x_4119_; lean_object* v___x_4120_; 
lean_inc(v_elseBody_4116_);
v___x_4119_ = l_Lean_Syntax_getKind(v_elseBody_4116_);
v___x_4120_ = l_Lean_Fmt_getConditionalFormatter_x3f(v___x_4107_, v___x_4119_);
lean_dec(v___x_4119_);
if (lean_obj_tag(v___x_4120_) == 1)
{
lean_object* v_val_4121_; lean_object* v___x_4123_; uint8_t v_isShared_4124_; uint8_t v_isSharedCheck_4181_; 
v_val_4121_ = lean_ctor_get(v___x_4120_, 0);
v_isSharedCheck_4181_ = !lean_is_exclusive(v___x_4120_);
if (v_isSharedCheck_4181_ == 0)
{
v___x_4123_ = v___x_4120_;
v_isShared_4124_ = v_isSharedCheck_4181_;
goto v_resetjp_4122_;
}
else
{
lean_inc(v_val_4121_);
lean_dec(v___x_4120_);
v___x_4123_ = lean_box(0);
v_isShared_4124_ = v_isSharedCheck_4181_;
goto v_resetjp_4122_;
}
v_resetjp_4122_:
{
lean_object* v___x_4125_; 
lean_inc_ref(v___y_4117_);
v___x_4125_ = lean_apply_3(v_val_4121_, v_elseBody_4116_, v___y_4117_, v___y_4118_);
if (lean_obj_tag(v___x_4125_) == 0)
{
lean_object* v_a_4126_; 
v_a_4126_ = lean_ctor_get(v___x_4125_, 0);
lean_inc(v_a_4126_);
if (lean_obj_tag(v_a_4126_) == 1)
{
lean_object* v_val_4127_; lean_object* v___x_4129_; uint8_t v_isShared_4130_; uint8_t v_isSharedCheck_4159_; 
lean_del_object(v___x_4123_);
lean_dec_ref(v_a_4114_);
v_val_4127_ = lean_ctor_get(v_a_4126_, 0);
v_isSharedCheck_4159_ = !lean_is_exclusive(v_a_4126_);
if (v_isSharedCheck_4159_ == 0)
{
v___x_4129_ = v_a_4126_;
v_isShared_4130_ = v_isSharedCheck_4159_;
goto v_resetjp_4128_;
}
else
{
lean_inc(v_val_4127_);
lean_dec(v_a_4126_);
v___x_4129_ = lean_box(0);
v_isShared_4130_ = v_isSharedCheck_4159_;
goto v_resetjp_4128_;
}
v_resetjp_4128_:
{
lean_object* v_a_4131_; lean_object* v___x_4133_; uint8_t v_isShared_4134_; uint8_t v_isSharedCheck_4157_; 
v_a_4131_ = lean_ctor_get(v___x_4125_, 1);
v_isSharedCheck_4157_ = !lean_is_exclusive(v___x_4125_);
if (v_isSharedCheck_4157_ == 0)
{
lean_object* v_unused_4158_; 
v_unused_4158_ = lean_ctor_get(v___x_4125_, 0);
lean_dec(v_unused_4158_);
v___x_4133_ = v___x_4125_;
v_isShared_4134_ = v_isSharedCheck_4157_;
goto v_resetjp_4132_;
}
else
{
lean_inc(v_a_4131_);
lean_dec(v___x_4125_);
v___x_4133_ = lean_box(0);
v_isShared_4134_ = v_isSharedCheck_4157_;
goto v_resetjp_4132_;
}
v_resetjp_4132_:
{
lean_object* v_ifTk_4135_; lean_object* v_cond_4136_; lean_object* v_thenTk_4137_; lean_object* v_thenBody_4138_; lean_object* v_elseTk_x3f_4139_; lean_object* v_elseBody_x3f_4140_; lean_object* v___x_4142_; uint8_t v_isShared_4143_; uint8_t v_isSharedCheck_4155_; 
v_ifTk_4135_ = lean_ctor_get(v_val_4127_, 0);
v_cond_4136_ = lean_ctor_get(v_val_4127_, 1);
v_thenTk_4137_ = lean_ctor_get(v_val_4127_, 2);
v_thenBody_4138_ = lean_ctor_get(v_val_4127_, 3);
v_elseTk_x3f_4139_ = lean_ctor_get(v_val_4127_, 5);
v_elseBody_x3f_4140_ = lean_ctor_get(v_val_4127_, 6);
v_isSharedCheck_4155_ = !lean_is_exclusive(v_val_4127_);
if (v_isSharedCheck_4155_ == 0)
{
lean_object* v_unused_4156_; 
v_unused_4156_ = lean_ctor_get(v_val_4127_, 4);
lean_dec(v_unused_4156_);
v___x_4142_ = v_val_4127_;
v_isShared_4143_ = v_isSharedCheck_4155_;
goto v_resetjp_4141_;
}
else
{
lean_inc(v_elseBody_x3f_4140_);
lean_inc(v_elseTk_x3f_4139_);
lean_inc(v_thenBody_4138_);
lean_inc(v_thenTk_4137_);
lean_inc(v_cond_4136_);
lean_inc(v_ifTk_4135_);
lean_dec(v_val_4127_);
v___x_4142_ = lean_box(0);
v_isShared_4143_ = v_isSharedCheck_4155_;
goto v_resetjp_4141_;
}
v_resetjp_4141_:
{
lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4147_; 
v___x_4144_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4144_, 0, v_val_4108_);
lean_ctor_set(v___x_4144_, 1, v_ifTk_4135_);
lean_ctor_set(v___x_4144_, 2, v_cond_4136_);
lean_ctor_set(v___x_4144_, 3, v_thenTk_4137_);
lean_ctor_set(v___x_4144_, 4, v_thenBody_4138_);
v___x_4145_ = lean_array_push(v_elseIfs_4109_, v___x_4144_);
if (v_isShared_4143_ == 0)
{
lean_ctor_set(v___x_4142_, 4, v___x_4145_);
lean_ctor_set(v___x_4142_, 3, v_thenBody_4113_);
lean_ctor_set(v___x_4142_, 2, v_thenTk_4112_);
lean_ctor_set(v___x_4142_, 1, v_cond_4111_);
lean_ctor_set(v___x_4142_, 0, v_ifTk_4110_);
v___x_4147_ = v___x_4142_;
goto v_reusejp_4146_;
}
else
{
lean_object* v_reuseFailAlloc_4154_; 
v_reuseFailAlloc_4154_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4154_, 0, v_ifTk_4110_);
lean_ctor_set(v_reuseFailAlloc_4154_, 1, v_cond_4111_);
lean_ctor_set(v_reuseFailAlloc_4154_, 2, v_thenTk_4112_);
lean_ctor_set(v_reuseFailAlloc_4154_, 3, v_thenBody_4113_);
lean_ctor_set(v_reuseFailAlloc_4154_, 4, v___x_4145_);
lean_ctor_set(v_reuseFailAlloc_4154_, 5, v_elseTk_x3f_4139_);
lean_ctor_set(v_reuseFailAlloc_4154_, 6, v_elseBody_x3f_4140_);
v___x_4147_ = v_reuseFailAlloc_4154_;
goto v_reusejp_4146_;
}
v_reusejp_4146_:
{
lean_object* v___x_4149_; 
if (v_isShared_4130_ == 0)
{
lean_ctor_set(v___x_4129_, 0, v___x_4147_);
v___x_4149_ = v___x_4129_;
goto v_reusejp_4148_;
}
else
{
lean_object* v_reuseFailAlloc_4153_; 
v_reuseFailAlloc_4153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4153_, 0, v___x_4147_);
v___x_4149_ = v_reuseFailAlloc_4153_;
goto v_reusejp_4148_;
}
v_reusejp_4148_:
{
lean_object* v___x_4151_; 
if (v_isShared_4134_ == 0)
{
lean_ctor_set(v___x_4133_, 0, v___x_4149_);
v___x_4151_ = v___x_4133_;
goto v_reusejp_4150_;
}
else
{
lean_object* v_reuseFailAlloc_4152_; 
v_reuseFailAlloc_4152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4152_, 0, v___x_4149_);
lean_ctor_set(v_reuseFailAlloc_4152_, 1, v_a_4131_);
v___x_4151_ = v_reuseFailAlloc_4152_;
goto v_reusejp_4150_;
}
v_reusejp_4150_:
{
return v___x_4151_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4160_; lean_object* v___x_4162_; uint8_t v_isShared_4163_; uint8_t v_isSharedCheck_4170_; 
lean_dec(v_a_4126_);
lean_dec(v_thenBody_4113_);
lean_dec(v_thenTk_4112_);
lean_dec_ref(v_cond_4111_);
lean_dec(v_ifTk_4110_);
lean_dec_ref(v_elseIfs_4109_);
lean_dec(v_val_4108_);
v_a_4160_ = lean_ctor_get(v___x_4125_, 1);
v_isSharedCheck_4170_ = !lean_is_exclusive(v___x_4125_);
if (v_isSharedCheck_4170_ == 0)
{
lean_object* v_unused_4171_; 
v_unused_4171_ = lean_ctor_get(v___x_4125_, 0);
lean_dec(v_unused_4171_);
v___x_4162_ = v___x_4125_;
v_isShared_4163_ = v_isSharedCheck_4170_;
goto v_resetjp_4161_;
}
else
{
lean_inc(v_a_4160_);
lean_dec(v___x_4125_);
v___x_4162_ = lean_box(0);
v_isShared_4163_ = v_isSharedCheck_4170_;
goto v_resetjp_4161_;
}
v_resetjp_4161_:
{
lean_object* v___x_4165_; 
if (v_isShared_4124_ == 0)
{
lean_ctor_set_tag(v___x_4123_, 0);
lean_ctor_set(v___x_4123_, 0, v_a_4114_);
v___x_4165_ = v___x_4123_;
goto v_reusejp_4164_;
}
else
{
lean_object* v_reuseFailAlloc_4169_; 
v_reuseFailAlloc_4169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4169_, 0, v_a_4114_);
v___x_4165_ = v_reuseFailAlloc_4169_;
goto v_reusejp_4164_;
}
v_reusejp_4164_:
{
lean_object* v___x_4167_; 
if (v_isShared_4163_ == 0)
{
lean_ctor_set(v___x_4162_, 0, v___x_4165_);
v___x_4167_ = v___x_4162_;
goto v_reusejp_4166_;
}
else
{
lean_object* v_reuseFailAlloc_4168_; 
v_reuseFailAlloc_4168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4168_, 0, v___x_4165_);
lean_ctor_set(v_reuseFailAlloc_4168_, 1, v_a_4160_);
v___x_4167_ = v_reuseFailAlloc_4168_;
goto v_reusejp_4166_;
}
v_reusejp_4166_:
{
return v___x_4167_;
}
}
}
}
}
else
{
lean_object* v_a_4172_; lean_object* v_a_4173_; lean_object* v___x_4175_; uint8_t v_isShared_4176_; uint8_t v_isSharedCheck_4180_; 
lean_del_object(v___x_4123_);
lean_dec_ref(v_a_4114_);
lean_dec(v_thenBody_4113_);
lean_dec(v_thenTk_4112_);
lean_dec_ref(v_cond_4111_);
lean_dec(v_ifTk_4110_);
lean_dec_ref(v_elseIfs_4109_);
lean_dec(v_val_4108_);
v_a_4172_ = lean_ctor_get(v___x_4125_, 0);
v_a_4173_ = lean_ctor_get(v___x_4125_, 1);
v_isSharedCheck_4180_ = !lean_is_exclusive(v___x_4125_);
if (v_isSharedCheck_4180_ == 0)
{
v___x_4175_ = v___x_4125_;
v_isShared_4176_ = v_isSharedCheck_4180_;
goto v_resetjp_4174_;
}
else
{
lean_inc(v_a_4173_);
lean_inc(v_a_4172_);
lean_dec(v___x_4125_);
v___x_4175_ = lean_box(0);
v_isShared_4176_ = v_isSharedCheck_4180_;
goto v_resetjp_4174_;
}
v_resetjp_4174_:
{
lean_object* v___x_4178_; 
if (v_isShared_4176_ == 0)
{
v___x_4178_ = v___x_4175_;
goto v_reusejp_4177_;
}
else
{
lean_object* v_reuseFailAlloc_4179_; 
v_reuseFailAlloc_4179_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4179_, 0, v_a_4172_);
lean_ctor_set(v_reuseFailAlloc_4179_, 1, v_a_4173_);
v___x_4178_ = v_reuseFailAlloc_4179_;
goto v_reusejp_4177_;
}
v_reusejp_4177_:
{
return v___x_4178_;
}
}
}
}
}
else
{
lean_object* v___x_4182_; lean_object* v___x_4183_; 
lean_dec(v___x_4120_);
lean_dec(v_elseBody_4116_);
lean_dec(v_thenBody_4113_);
lean_dec(v_thenTk_4112_);
lean_dec_ref(v_cond_4111_);
lean_dec(v_ifTk_4110_);
lean_dec_ref(v_elseIfs_4109_);
lean_dec(v_val_4108_);
v___x_4182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4182_, 0, v_a_4114_);
v___x_4183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4183_, 0, v___x_4182_);
lean_ctor_set(v___x_4183_, 1, v___y_4118_);
return v___x_4183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1___boxed(lean_object* v___x_4184_, lean_object* v_val_4185_, lean_object* v_elseIfs_4186_, lean_object* v_ifTk_4187_, lean_object* v_cond_4188_, lean_object* v_thenTk_4189_, lean_object* v_thenBody_4190_, lean_object* v_a_4191_, lean_object* v_____r_4192_, lean_object* v_elseBody_4193_, lean_object* v___y_4194_, lean_object* v___y_4195_){
_start:
{
lean_object* v_res_4196_; 
v_res_4196_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4184_, v_val_4185_, v_elseIfs_4186_, v_ifTk_4187_, v_cond_4188_, v_thenTk_4189_, v_thenBody_4190_, v_a_4191_, v_____r_4192_, v_elseBody_4193_, v___y_4194_, v___y_4195_);
lean_dec_ref(v___y_4194_);
lean_dec_ref(v___x_4184_);
return v_res_4196_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(lean_object* v___x_4211_, lean_object* v_a_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_){
_start:
{
lean_object* v___y_4216_; lean_object* v_elseTk_x3f_4240_; 
v_elseTk_x3f_4240_ = lean_ctor_get(v_a_4212_, 5);
if (lean_obj_tag(v_elseTk_x3f_4240_) == 1)
{
lean_object* v_elseBody_x3f_4241_; 
v_elseBody_x3f_4241_ = lean_ctor_get(v_a_4212_, 6);
if (lean_obj_tag(v_elseBody_x3f_4241_) == 1)
{
lean_object* v_ifTk_4242_; lean_object* v_cond_4243_; lean_object* v_thenTk_4244_; lean_object* v_thenBody_4245_; lean_object* v_elseIfs_4246_; lean_object* v_val_4247_; lean_object* v_val_4248_; lean_object* v___x_4249_; uint8_t v___x_4250_; 
v_ifTk_4242_ = lean_ctor_get(v_a_4212_, 0);
lean_inc(v_ifTk_4242_);
v_cond_4243_ = lean_ctor_get(v_a_4212_, 1);
lean_inc_ref(v_cond_4243_);
v_thenTk_4244_ = lean_ctor_get(v_a_4212_, 2);
lean_inc(v_thenTk_4244_);
v_thenBody_4245_ = lean_ctor_get(v_a_4212_, 3);
lean_inc(v_thenBody_4245_);
v_elseIfs_4246_ = lean_ctor_get(v_a_4212_, 4);
lean_inc_ref(v_elseIfs_4246_);
v_val_4247_ = lean_ctor_get(v_elseTk_x3f_4240_, 0);
lean_inc(v_val_4247_);
v_val_4248_ = lean_ctor_get(v_elseBody_x3f_4241_, 0);
v___x_4249_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3));
lean_inc(v_val_4248_);
v___x_4250_ = l_Lean_Syntax_isOfKind(v_val_4248_, v___x_4249_);
if (v___x_4250_ == 0)
{
lean_object* v___x_4251_; lean_object* v___x_4252_; 
lean_inc(v_val_4248_);
v___x_4251_ = lean_box(0);
v___x_4252_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4211_, v_val_4247_, v_elseIfs_4246_, v_ifTk_4242_, v_cond_4243_, v_thenTk_4244_, v_thenBody_4245_, v_a_4212_, v___x_4251_, v_val_4248_, v___y_4213_, v___y_4214_);
v___y_4216_ = v___x_4252_;
goto v___jp_4215_;
}
else
{
lean_object* v___x_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; uint8_t v___x_4256_; 
v___x_4253_ = lean_unsigned_to_nat(0u);
v___x_4254_ = l_Lean_Syntax_getArg(v_val_4248_, v___x_4253_);
v___x_4255_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5));
lean_inc(v___x_4254_);
v___x_4256_ = l_Lean_Syntax_isOfKind(v___x_4254_, v___x_4255_);
if (v___x_4256_ == 0)
{
lean_object* v___x_4257_; lean_object* v___x_4258_; 
lean_inc(v_val_4248_);
lean_dec(v___x_4254_);
v___x_4257_ = lean_box(0);
v___x_4258_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4211_, v_val_4247_, v_elseIfs_4246_, v_ifTk_4242_, v_cond_4243_, v_thenTk_4244_, v_thenBody_4245_, v_a_4212_, v___x_4257_, v_val_4248_, v___y_4213_, v___y_4214_);
v___y_4216_ = v___x_4258_;
goto v___jp_4215_;
}
else
{
lean_object* v___x_4259_; lean_object* v___x_4260_; uint8_t v___x_4261_; 
v___x_4259_ = l_Lean_Syntax_getArg(v___x_4254_, v___x_4253_);
lean_dec(v___x_4254_);
v___x_4260_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_4259_);
v___x_4261_ = l_Lean_Syntax_matchesNull(v___x_4259_, v___x_4260_);
if (v___x_4261_ == 0)
{
lean_object* v___x_4262_; lean_object* v___x_4263_; 
lean_inc(v_val_4248_);
lean_dec(v___x_4259_);
v___x_4262_ = lean_box(0);
v___x_4263_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4211_, v_val_4247_, v_elseIfs_4246_, v_ifTk_4242_, v_cond_4243_, v_thenTk_4244_, v_thenBody_4245_, v_a_4212_, v___x_4262_, v_val_4248_, v___y_4213_, v___y_4214_);
v___y_4216_ = v___x_4263_;
goto v___jp_4215_;
}
else
{
lean_object* v___x_4264_; lean_object* v___x_4265_; lean_object* v___x_4266_; 
v___x_4264_ = l_Lean_Syntax_getArg(v___x_4259_, v___x_4253_);
lean_dec(v___x_4259_);
v___x_4265_ = lean_box(0);
v___x_4266_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4211_, v_val_4247_, v_elseIfs_4246_, v_ifTk_4242_, v_cond_4243_, v_thenTk_4244_, v_thenBody_4245_, v_a_4212_, v___x_4265_, v___x_4264_, v___y_4213_, v___y_4214_);
v___y_4216_ = v___x_4266_;
goto v___jp_4215_;
}
}
}
}
else
{
lean_object* v___x_4267_; lean_object* v___x_4268_; 
lean_inc(v_elseBody_x3f_4241_);
lean_inc_ref(v_elseTk_x3f_4240_);
v___x_4267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4267_, 0, v_elseTk_x3f_4240_);
lean_ctor_set(v___x_4267_, 1, v_elseBody_x3f_4241_);
v___x_4268_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4212_, v___x_4267_, v___y_4213_, v___y_4214_);
lean_dec_ref_known(v___x_4267_, 2);
v___y_4216_ = v___x_4268_;
goto v___jp_4215_;
}
}
else
{
lean_object* v_elseBody_x3f_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; 
v_elseBody_x3f_4269_ = lean_ctor_get(v_a_4212_, 6);
lean_inc(v_elseBody_x3f_4269_);
lean_inc(v_elseTk_x3f_4240_);
v___x_4270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4270_, 0, v_elseTk_x3f_4240_);
lean_ctor_set(v___x_4270_, 1, v_elseBody_x3f_4269_);
v___x_4271_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4212_, v___x_4270_, v___y_4213_, v___y_4214_);
lean_dec_ref_known(v___x_4270_, 2);
v___y_4216_ = v___x_4271_;
goto v___jp_4215_;
}
v___jp_4215_:
{
if (lean_obj_tag(v___y_4216_) == 0)
{
lean_object* v_a_4217_; 
v_a_4217_ = lean_ctor_get(v___y_4216_, 0);
lean_inc(v_a_4217_);
if (lean_obj_tag(v_a_4217_) == 0)
{
lean_object* v_a_4218_; lean_object* v___x_4220_; uint8_t v_isShared_4221_; uint8_t v_isSharedCheck_4226_; 
v_a_4218_ = lean_ctor_get(v___y_4216_, 1);
v_isSharedCheck_4226_ = !lean_is_exclusive(v___y_4216_);
if (v_isSharedCheck_4226_ == 0)
{
lean_object* v_unused_4227_; 
v_unused_4227_ = lean_ctor_get(v___y_4216_, 0);
lean_dec(v_unused_4227_);
v___x_4220_ = v___y_4216_;
v_isShared_4221_ = v_isSharedCheck_4226_;
goto v_resetjp_4219_;
}
else
{
lean_inc(v_a_4218_);
lean_dec(v___y_4216_);
v___x_4220_ = lean_box(0);
v_isShared_4221_ = v_isSharedCheck_4226_;
goto v_resetjp_4219_;
}
v_resetjp_4219_:
{
lean_object* v_a_4222_; lean_object* v___x_4224_; 
v_a_4222_ = lean_ctor_get(v_a_4217_, 0);
lean_inc(v_a_4222_);
lean_dec_ref_known(v_a_4217_, 1);
if (v_isShared_4221_ == 0)
{
lean_ctor_set(v___x_4220_, 0, v_a_4222_);
v___x_4224_ = v___x_4220_;
goto v_reusejp_4223_;
}
else
{
lean_object* v_reuseFailAlloc_4225_; 
v_reuseFailAlloc_4225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4225_, 0, v_a_4222_);
lean_ctor_set(v_reuseFailAlloc_4225_, 1, v_a_4218_);
v___x_4224_ = v_reuseFailAlloc_4225_;
goto v_reusejp_4223_;
}
v_reusejp_4223_:
{
return v___x_4224_;
}
}
}
else
{
lean_object* v_a_4228_; lean_object* v_a_4229_; 
v_a_4228_ = lean_ctor_get(v___y_4216_, 1);
lean_inc(v_a_4228_);
lean_dec_ref_known(v___y_4216_, 2);
v_a_4229_ = lean_ctor_get(v_a_4217_, 0);
lean_inc(v_a_4229_);
lean_dec_ref_known(v_a_4217_, 1);
v_a_4212_ = v_a_4229_;
v___y_4214_ = v_a_4228_;
goto _start;
}
}
else
{
lean_object* v_a_4231_; lean_object* v_a_4232_; lean_object* v___x_4234_; uint8_t v_isShared_4235_; uint8_t v_isSharedCheck_4239_; 
v_a_4231_ = lean_ctor_get(v___y_4216_, 0);
v_a_4232_ = lean_ctor_get(v___y_4216_, 1);
v_isSharedCheck_4239_ = !lean_is_exclusive(v___y_4216_);
if (v_isSharedCheck_4239_ == 0)
{
v___x_4234_ = v___y_4216_;
v_isShared_4235_ = v_isSharedCheck_4239_;
goto v_resetjp_4233_;
}
else
{
lean_inc(v_a_4232_);
lean_inc(v_a_4231_);
lean_dec(v___y_4216_);
v___x_4234_ = lean_box(0);
v_isShared_4235_ = v_isSharedCheck_4239_;
goto v_resetjp_4233_;
}
v_resetjp_4233_:
{
lean_object* v___x_4237_; 
if (v_isShared_4235_ == 0)
{
v___x_4237_ = v___x_4234_;
goto v_reusejp_4236_;
}
else
{
lean_object* v_reuseFailAlloc_4238_; 
v_reuseFailAlloc_4238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4238_, 0, v_a_4231_);
lean_ctor_set(v_reuseFailAlloc_4238_, 1, v_a_4232_);
v___x_4237_ = v_reuseFailAlloc_4238_;
goto v_reusejp_4236_;
}
v_reusejp_4236_:
{
return v___x_4237_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___boxed(lean_object* v___x_4272_, lean_object* v_a_4273_, lean_object* v___y_4274_, lean_object* v___y_4275_){
_start:
{
lean_object* v_res_4276_; 
v_res_4276_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v___x_4272_, v_a_4273_, v___y_4274_, v___y_4275_);
lean_dec_ref(v___y_4274_);
lean_dec_ref(v___x_4272_);
return v_res_4276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConditional(lean_object* v_initialFmt_4277_, lean_object* v_stx_4278_, lean_object* v_a_4279_, lean_object* v_a_4280_){
_start:
{
lean_object* v___y_4282_; lean_object* v___y_4283_; uint8_t v___y_4284_; lean_object* v___y_4285_; lean_object* v___y_4286_; lean_object* v___y_4287_; lean_object* v___y_4288_; lean_object* v___y_4289_; lean_object* v___y_4290_; lean_object* v___y_4294_; uint8_t v___y_4295_; lean_object* v___y_4296_; lean_object* v___y_4297_; lean_object* v___y_4298_; lean_object* v___y_4299_; lean_object* v___y_4300_; lean_object* v___y_4301_; lean_object* v___y_4302_; lean_object* v_env_4308_; lean_object* v___x_4309_; 
v_env_4308_ = lean_ctor_get(v_a_4279_, 0);
lean_inc_ref(v_a_4279_);
lean_inc(v_stx_4278_);
v___x_4309_ = lean_apply_3(v_initialFmt_4277_, v_stx_4278_, v_a_4279_, v_a_4280_);
if (lean_obj_tag(v___x_4309_) == 0)
{
lean_object* v_a_4310_; 
v_a_4310_ = lean_ctor_get(v___x_4309_, 0);
lean_inc(v_a_4310_);
if (lean_obj_tag(v_a_4310_) == 1)
{
lean_object* v_a_4311_; lean_object* v_val_4312_; lean_object* v___x_4313_; 
v_a_4311_ = lean_ctor_get(v___x_4309_, 1);
lean_inc(v_a_4311_);
lean_dec_ref_known(v___x_4309_, 2);
v_val_4312_ = lean_ctor_get(v_a_4310_, 0);
lean_inc(v_val_4312_);
lean_dec_ref_known(v_a_4310_, 1);
v___x_4313_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(v_stx_4278_, v_a_4279_, v_a_4311_);
lean_dec(v_stx_4278_);
if (lean_obj_tag(v___x_4313_) == 0)
{
lean_object* v_a_4314_; lean_object* v_a_4315_; uint8_t v___y_4317_; uint8_t v___x_4367_; 
v_a_4314_ = lean_ctor_get(v___x_4313_, 0);
lean_inc(v_a_4314_);
v_a_4315_ = lean_ctor_get(v___x_4313_, 1);
lean_inc(v_a_4315_);
lean_dec_ref_known(v___x_4313_, 2);
v___x_4367_ = lean_unbox(v_a_4314_);
lean_dec(v_a_4314_);
if (v___x_4367_ == 0)
{
uint8_t v___x_4368_; 
v___x_4368_ = 1;
v___y_4317_ = v___x_4368_;
goto v___jp_4316_;
}
else
{
uint8_t v___x_4369_; 
v___x_4369_ = 0;
v___y_4317_ = v___x_4369_;
goto v___jp_4316_;
}
v___jp_4316_:
{
lean_object* v___x_4318_; 
v___x_4318_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v_env_4308_, v_val_4312_, v_a_4279_, v_a_4315_);
if (lean_obj_tag(v___x_4318_) == 0)
{
lean_object* v_a_4319_; lean_object* v_a_4320_; lean_object* v_ifTk_4321_; lean_object* v_cond_4322_; lean_object* v_thenTk_4323_; lean_object* v_thenBody_4324_; lean_object* v_elseIfs_4325_; lean_object* v_elseTk_x3f_4326_; lean_object* v_elseBody_x3f_4327_; lean_object* v___x_4328_; 
v_a_4319_ = lean_ctor_get(v___x_4318_, 0);
lean_inc(v_a_4319_);
v_a_4320_ = lean_ctor_get(v___x_4318_, 1);
lean_inc(v_a_4320_);
lean_dec_ref_known(v___x_4318_, 2);
v_ifTk_4321_ = lean_ctor_get(v_a_4319_, 0);
lean_inc(v_ifTk_4321_);
v_cond_4322_ = lean_ctor_get(v_a_4319_, 1);
lean_inc_ref(v_cond_4322_);
v_thenTk_4323_ = lean_ctor_get(v_a_4319_, 2);
lean_inc(v_thenTk_4323_);
v_thenBody_4324_ = lean_ctor_get(v_a_4319_, 3);
lean_inc(v_thenBody_4324_);
v_elseIfs_4325_ = lean_ctor_get(v_a_4319_, 4);
lean_inc_ref(v_elseIfs_4325_);
v_elseTk_x3f_4326_ = lean_ctor_get(v_a_4319_, 5);
lean_inc(v_elseTk_x3f_4326_);
v_elseBody_x3f_4327_ = lean_ctor_get(v_a_4319_, 6);
lean_inc(v_elseBody_x3f_4327_);
lean_dec(v_a_4319_);
v___x_4328_ = l_Lean_Fmt_fmt(v_ifTk_4321_, v_a_4279_, v_a_4320_);
if (lean_obj_tag(v___x_4328_) == 0)
{
lean_object* v_a_4329_; lean_object* v_a_4330_; lean_object* v___x_4331_; 
v_a_4329_ = lean_ctor_get(v___x_4328_, 0);
lean_inc(v_a_4329_);
v_a_4330_ = lean_ctor_get(v___x_4328_, 1);
lean_inc(v_a_4330_);
lean_dec_ref_known(v___x_4328_, 2);
v___x_4331_ = l_Lean_Fmt_fmt(v_thenTk_4323_, v_a_4279_, v_a_4330_);
if (lean_obj_tag(v___x_4331_) == 0)
{
lean_object* v_a_4332_; lean_object* v_a_4333_; lean_object* v___x_4334_; 
v_a_4332_ = lean_ctor_get(v___x_4331_, 0);
lean_inc(v_a_4332_);
v_a_4333_ = lean_ctor_get(v___x_4331_, 1);
lean_inc(v_a_4333_);
lean_dec_ref_known(v___x_4331_, 2);
v___x_4334_ = l_Lean_Fmt_fmt(v_thenBody_4324_, v_a_4279_, v_a_4333_);
if (lean_obj_tag(v___x_4334_) == 0)
{
lean_object* v_a_4335_; lean_object* v_a_4336_; size_t v_sz_4337_; size_t v___x_4338_; lean_object* v___x_4339_; 
v_a_4335_ = lean_ctor_get(v___x_4334_, 0);
lean_inc(v_a_4335_);
v_a_4336_ = lean_ctor_get(v___x_4334_, 1);
lean_inc(v_a_4336_);
lean_dec_ref_known(v___x_4334_, 2);
v_sz_4337_ = lean_array_size(v_elseIfs_4325_);
v___x_4338_ = ((size_t)0ULL);
v___x_4339_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(v_sz_4337_, v___x_4338_, v_elseIfs_4325_, v_a_4279_, v_a_4336_);
if (lean_obj_tag(v___x_4339_) == 0)
{
if (lean_obj_tag(v_elseTk_x3f_4326_) == 0)
{
lean_object* v_a_4340_; lean_object* v_a_4341_; lean_object* v___x_4342_; 
v_a_4340_ = lean_ctor_get(v___x_4339_, 0);
lean_inc(v_a_4340_);
v_a_4341_ = lean_ctor_get(v___x_4339_, 1);
lean_inc(v_a_4341_);
lean_dec_ref_known(v___x_4339_, 2);
v___x_4342_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4294_ = v_a_4329_;
v___y_4295_ = v___y_4317_;
v___y_4296_ = v_a_4332_;
v___y_4297_ = v_elseBody_x3f_4327_;
v___y_4298_ = v_a_4340_;
v___y_4299_ = v_cond_4322_;
v___y_4300_ = v_a_4341_;
v___y_4301_ = v_a_4335_;
v___y_4302_ = v___x_4342_;
goto v___jp_4293_;
}
else
{
lean_object* v_a_4343_; lean_object* v_a_4344_; lean_object* v_val_4345_; lean_object* v___x_4346_; 
v_a_4343_ = lean_ctor_get(v___x_4339_, 0);
lean_inc(v_a_4343_);
v_a_4344_ = lean_ctor_get(v___x_4339_, 1);
lean_inc(v_a_4344_);
lean_dec_ref_known(v___x_4339_, 2);
v_val_4345_ = lean_ctor_get(v_elseTk_x3f_4326_, 0);
lean_inc(v_val_4345_);
lean_dec_ref_known(v_elseTk_x3f_4326_, 1);
v___x_4346_ = l_Lean_Fmt_fmt(v_val_4345_, v_a_4279_, v_a_4344_);
if (lean_obj_tag(v___x_4346_) == 0)
{
lean_object* v_a_4347_; lean_object* v_a_4348_; 
v_a_4347_ = lean_ctor_get(v___x_4346_, 0);
lean_inc(v_a_4347_);
v_a_4348_ = lean_ctor_get(v___x_4346_, 1);
lean_inc(v_a_4348_);
lean_dec_ref_known(v___x_4346_, 2);
v___y_4294_ = v_a_4329_;
v___y_4295_ = v___y_4317_;
v___y_4296_ = v_a_4332_;
v___y_4297_ = v_elseBody_x3f_4327_;
v___y_4298_ = v_a_4343_;
v___y_4299_ = v_cond_4322_;
v___y_4300_ = v_a_4348_;
v___y_4301_ = v_a_4335_;
v___y_4302_ = v_a_4347_;
goto v___jp_4293_;
}
else
{
lean_dec(v_a_4343_);
lean_dec(v_a_4335_);
lean_dec(v_a_4332_);
lean_dec(v_a_4329_);
lean_dec(v_elseBody_x3f_4327_);
lean_dec_ref(v_cond_4322_);
return v___x_4346_;
}
}
}
else
{
lean_object* v_a_4349_; lean_object* v_a_4350_; lean_object* v___x_4352_; uint8_t v_isShared_4353_; uint8_t v_isSharedCheck_4357_; 
lean_dec(v_a_4335_);
lean_dec(v_a_4332_);
lean_dec(v_a_4329_);
lean_dec(v_elseBody_x3f_4327_);
lean_dec(v_elseTk_x3f_4326_);
lean_dec_ref(v_cond_4322_);
v_a_4349_ = lean_ctor_get(v___x_4339_, 0);
v_a_4350_ = lean_ctor_get(v___x_4339_, 1);
v_isSharedCheck_4357_ = !lean_is_exclusive(v___x_4339_);
if (v_isSharedCheck_4357_ == 0)
{
v___x_4352_ = v___x_4339_;
v_isShared_4353_ = v_isSharedCheck_4357_;
goto v_resetjp_4351_;
}
else
{
lean_inc(v_a_4350_);
lean_inc(v_a_4349_);
lean_dec(v___x_4339_);
v___x_4352_ = lean_box(0);
v_isShared_4353_ = v_isSharedCheck_4357_;
goto v_resetjp_4351_;
}
v_resetjp_4351_:
{
lean_object* v___x_4355_; 
if (v_isShared_4353_ == 0)
{
v___x_4355_ = v___x_4352_;
goto v_reusejp_4354_;
}
else
{
lean_object* v_reuseFailAlloc_4356_; 
v_reuseFailAlloc_4356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4356_, 0, v_a_4349_);
lean_ctor_set(v_reuseFailAlloc_4356_, 1, v_a_4350_);
v___x_4355_ = v_reuseFailAlloc_4356_;
goto v_reusejp_4354_;
}
v_reusejp_4354_:
{
return v___x_4355_;
}
}
}
}
else
{
lean_dec(v_a_4332_);
lean_dec(v_a_4329_);
lean_dec(v_elseBody_x3f_4327_);
lean_dec(v_elseTk_x3f_4326_);
lean_dec_ref(v_elseIfs_4325_);
lean_dec_ref(v_cond_4322_);
return v___x_4334_;
}
}
else
{
lean_dec(v_a_4329_);
lean_dec(v_elseBody_x3f_4327_);
lean_dec(v_elseTk_x3f_4326_);
lean_dec_ref(v_elseIfs_4325_);
lean_dec(v_thenBody_4324_);
lean_dec_ref(v_cond_4322_);
return v___x_4331_;
}
}
else
{
lean_dec(v_elseBody_x3f_4327_);
lean_dec(v_elseTk_x3f_4326_);
lean_dec_ref(v_elseIfs_4325_);
lean_dec(v_thenBody_4324_);
lean_dec(v_thenTk_4323_);
lean_dec_ref(v_cond_4322_);
return v___x_4328_;
}
}
else
{
lean_object* v_a_4358_; lean_object* v_a_4359_; lean_object* v___x_4361_; uint8_t v_isShared_4362_; uint8_t v_isSharedCheck_4366_; 
v_a_4358_ = lean_ctor_get(v___x_4318_, 0);
v_a_4359_ = lean_ctor_get(v___x_4318_, 1);
v_isSharedCheck_4366_ = !lean_is_exclusive(v___x_4318_);
if (v_isSharedCheck_4366_ == 0)
{
v___x_4361_ = v___x_4318_;
v_isShared_4362_ = v_isSharedCheck_4366_;
goto v_resetjp_4360_;
}
else
{
lean_inc(v_a_4359_);
lean_inc(v_a_4358_);
lean_dec(v___x_4318_);
v___x_4361_ = lean_box(0);
v_isShared_4362_ = v_isSharedCheck_4366_;
goto v_resetjp_4360_;
}
v_resetjp_4360_:
{
lean_object* v___x_4364_; 
if (v_isShared_4362_ == 0)
{
v___x_4364_ = v___x_4361_;
goto v_reusejp_4363_;
}
else
{
lean_object* v_reuseFailAlloc_4365_; 
v_reuseFailAlloc_4365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4365_, 0, v_a_4358_);
lean_ctor_set(v_reuseFailAlloc_4365_, 1, v_a_4359_);
v___x_4364_ = v_reuseFailAlloc_4365_;
goto v_reusejp_4363_;
}
v_reusejp_4363_:
{
return v___x_4364_;
}
}
}
}
}
else
{
lean_object* v_a_4370_; lean_object* v_a_4371_; lean_object* v___x_4373_; uint8_t v_isShared_4374_; uint8_t v_isSharedCheck_4378_; 
lean_dec(v_val_4312_);
v_a_4370_ = lean_ctor_get(v___x_4313_, 0);
v_a_4371_ = lean_ctor_get(v___x_4313_, 1);
v_isSharedCheck_4378_ = !lean_is_exclusive(v___x_4313_);
if (v_isSharedCheck_4378_ == 0)
{
v___x_4373_ = v___x_4313_;
v_isShared_4374_ = v_isSharedCheck_4378_;
goto v_resetjp_4372_;
}
else
{
lean_inc(v_a_4371_);
lean_inc(v_a_4370_);
lean_dec(v___x_4313_);
v___x_4373_ = lean_box(0);
v_isShared_4374_ = v_isSharedCheck_4378_;
goto v_resetjp_4372_;
}
v_resetjp_4372_:
{
lean_object* v___x_4376_; 
if (v_isShared_4374_ == 0)
{
v___x_4376_ = v___x_4373_;
goto v_reusejp_4375_;
}
else
{
lean_object* v_reuseFailAlloc_4377_; 
v_reuseFailAlloc_4377_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4377_, 0, v_a_4370_);
lean_ctor_set(v_reuseFailAlloc_4377_, 1, v_a_4371_);
v___x_4376_ = v_reuseFailAlloc_4377_;
goto v_reusejp_4375_;
}
v_reusejp_4375_:
{
return v___x_4376_;
}
}
}
}
else
{
lean_object* v_a_4379_; lean_object* v___x_4381_; uint8_t v_isShared_4382_; uint8_t v_isSharedCheck_4387_; 
lean_dec(v_a_4310_);
lean_dec(v_stx_4278_);
v_a_4379_ = lean_ctor_get(v___x_4309_, 1);
v_isSharedCheck_4387_ = !lean_is_exclusive(v___x_4309_);
if (v_isSharedCheck_4387_ == 0)
{
lean_object* v_unused_4388_; 
v_unused_4388_ = lean_ctor_get(v___x_4309_, 0);
lean_dec(v_unused_4388_);
v___x_4381_ = v___x_4309_;
v_isShared_4382_ = v_isSharedCheck_4387_;
goto v_resetjp_4380_;
}
else
{
lean_inc(v_a_4379_);
lean_dec(v___x_4309_);
v___x_4381_ = lean_box(0);
v_isShared_4382_ = v_isSharedCheck_4387_;
goto v_resetjp_4380_;
}
v_resetjp_4380_:
{
lean_object* v___x_4383_; lean_object* v___x_4385_; 
v___x_4383_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_4382_ == 0)
{
lean_ctor_set_tag(v___x_4381_, 1);
lean_ctor_set(v___x_4381_, 0, v___x_4383_);
v___x_4385_ = v___x_4381_;
goto v_reusejp_4384_;
}
else
{
lean_object* v_reuseFailAlloc_4386_; 
v_reuseFailAlloc_4386_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4386_, 0, v___x_4383_);
lean_ctor_set(v_reuseFailAlloc_4386_, 1, v_a_4379_);
v___x_4385_ = v_reuseFailAlloc_4386_;
goto v_reusejp_4384_;
}
v_reusejp_4384_:
{
return v___x_4385_;
}
}
}
}
else
{
lean_object* v_a_4389_; lean_object* v_a_4390_; lean_object* v___x_4392_; uint8_t v_isShared_4393_; uint8_t v_isSharedCheck_4397_; 
lean_dec(v_stx_4278_);
v_a_4389_ = lean_ctor_get(v___x_4309_, 0);
v_a_4390_ = lean_ctor_get(v___x_4309_, 1);
v_isSharedCheck_4397_ = !lean_is_exclusive(v___x_4309_);
if (v_isSharedCheck_4397_ == 0)
{
v___x_4392_ = v___x_4309_;
v_isShared_4393_ = v_isSharedCheck_4397_;
goto v_resetjp_4391_;
}
else
{
lean_inc(v_a_4390_);
lean_inc(v_a_4389_);
lean_dec(v___x_4309_);
v___x_4392_ = lean_box(0);
v_isShared_4393_ = v_isSharedCheck_4397_;
goto v_resetjp_4391_;
}
v_resetjp_4391_:
{
lean_object* v___x_4395_; 
if (v_isShared_4393_ == 0)
{
v___x_4395_ = v___x_4392_;
goto v_reusejp_4394_;
}
else
{
lean_object* v_reuseFailAlloc_4396_; 
v_reuseFailAlloc_4396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4396_, 0, v_a_4389_);
lean_ctor_set(v_reuseFailAlloc_4396_, 1, v_a_4390_);
v___x_4395_ = v_reuseFailAlloc_4396_;
goto v_reusejp_4394_;
}
v_reusejp_4394_:
{
return v___x_4395_;
}
}
}
v___jp_4281_:
{
lean_object* v___x_4291_; lean_object* v___x_4292_; 
v___x_4291_ = l_Lean_Fmt_Layouts_conditional(v___y_4283_, v___y_4287_, v___y_4285_, v___y_4289_, v___y_4286_, v___y_4288_, v___y_4290_, v___y_4284_);
lean_dec_ref(v___y_4286_);
v___x_4292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4292_, 0, v___x_4291_);
lean_ctor_set(v___x_4292_, 1, v___y_4282_);
return v___x_4292_;
}
v___jp_4293_:
{
if (lean_obj_tag(v___y_4297_) == 0)
{
lean_object* v___x_4303_; 
v___x_4303_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4282_ = v___y_4300_;
v___y_4283_ = v___y_4294_;
v___y_4284_ = v___y_4295_;
v___y_4285_ = v___y_4296_;
v___y_4286_ = v___y_4298_;
v___y_4287_ = v___y_4299_;
v___y_4288_ = v___y_4302_;
v___y_4289_ = v___y_4301_;
v___y_4290_ = v___x_4303_;
goto v___jp_4281_;
}
else
{
lean_object* v_val_4304_; lean_object* v___x_4305_; 
v_val_4304_ = lean_ctor_get(v___y_4297_, 0);
lean_inc(v_val_4304_);
lean_dec_ref_known(v___y_4297_, 1);
v___x_4305_ = l_Lean_Fmt_fmt(v_val_4304_, v_a_4279_, v___y_4300_);
if (lean_obj_tag(v___x_4305_) == 0)
{
lean_object* v_a_4306_; lean_object* v_a_4307_; 
v_a_4306_ = lean_ctor_get(v___x_4305_, 0);
lean_inc(v_a_4306_);
v_a_4307_ = lean_ctor_get(v___x_4305_, 1);
lean_inc(v_a_4307_);
lean_dec_ref_known(v___x_4305_, 2);
v___y_4282_ = v_a_4307_;
v___y_4283_ = v___y_4294_;
v___y_4284_ = v___y_4295_;
v___y_4285_ = v___y_4296_;
v___y_4286_ = v___y_4298_;
v___y_4287_ = v___y_4299_;
v___y_4288_ = v___y_4302_;
v___y_4289_ = v___y_4301_;
v___y_4290_ = v_a_4306_;
goto v___jp_4281_;
}
else
{
lean_dec_ref(v___y_4302_);
lean_dec_ref(v___y_4301_);
lean_dec_ref(v___y_4299_);
lean_dec_ref(v___y_4298_);
lean_dec_ref(v___y_4296_);
lean_dec_ref(v___y_4294_);
return v___x_4305_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConditional___boxed(lean_object* v_initialFmt_4398_, lean_object* v_stx_4399_, lean_object* v_a_4400_, lean_object* v_a_4401_){
_start:
{
lean_object* v_res_4402_; 
v_res_4402_ = l_Lean_Fmt_fmtConditional(v_initialFmt_4398_, v_stx_4399_, v_a_4400_, v_a_4401_);
lean_dec_ref(v_a_4400_);
return v_res_4402_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0(lean_object* v___x_4403_, lean_object* v_inst_4404_, lean_object* v_a_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_){
_start:
{
lean_object* v___x_4408_; 
v___x_4408_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v___x_4403_, v_a_4405_, v___y_4406_, v___y_4407_);
return v___x_4408_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___boxed(lean_object* v___x_4409_, lean_object* v_inst_4410_, lean_object* v_a_4411_, lean_object* v___y_4412_, lean_object* v___y_4413_){
_start:
{
lean_object* v_res_4414_; 
v_res_4414_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0(v___x_4409_, v_inst_4410_, v_a_4411_, v___y_4412_, v___y_4413_);
lean_dec_ref(v___y_4412_);
lean_dec_ref(v___x_4409_);
return v_res_4414_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(size_t v_sz_4415_, size_t v_i_4416_, lean_object* v_bs_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_){
_start:
{
uint8_t v___x_4420_; 
v___x_4420_ = lean_usize_dec_lt(v_i_4416_, v_sz_4415_);
if (v___x_4420_ == 0)
{
lean_object* v___x_4421_; 
v___x_4421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4421_, 0, v_bs_4417_);
lean_ctor_set(v___x_4421_, 1, v___y_4419_);
return v___x_4421_;
}
else
{
lean_object* v_v_4422_; size_t v_sz_4423_; size_t v___x_4424_; lean_object* v___x_4425_; 
v_v_4422_ = lean_array_uget_borrowed(v_bs_4417_, v_i_4416_);
v_sz_4423_ = lean_array_size(v_v_4422_);
v___x_4424_ = ((size_t)0ULL);
lean_inc(v_v_4422_);
v___x_4425_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_4423_, v___x_4424_, v_v_4422_, v___y_4418_, v___y_4419_);
if (lean_obj_tag(v___x_4425_) == 0)
{
lean_object* v_a_4426_; lean_object* v_a_4427_; lean_object* v___x_4428_; lean_object* v_bs_x27_4429_; size_t v___x_4430_; size_t v___x_4431_; lean_object* v___x_4432_; 
v_a_4426_ = lean_ctor_get(v___x_4425_, 0);
lean_inc(v_a_4426_);
v_a_4427_ = lean_ctor_get(v___x_4425_, 1);
lean_inc(v_a_4427_);
lean_dec_ref_known(v___x_4425_, 2);
v___x_4428_ = lean_unsigned_to_nat(0u);
v_bs_x27_4429_ = lean_array_uset(v_bs_4417_, v_i_4416_, v___x_4428_);
v___x_4430_ = ((size_t)1ULL);
v___x_4431_ = lean_usize_add(v_i_4416_, v___x_4430_);
v___x_4432_ = lean_array_uset(v_bs_x27_4429_, v_i_4416_, v_a_4426_);
v_i_4416_ = v___x_4431_;
v_bs_4417_ = v___x_4432_;
v___y_4419_ = v_a_4427_;
goto _start;
}
else
{
lean_dec_ref(v_bs_4417_);
return v___x_4425_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0___boxed(lean_object* v_sz_4434_, lean_object* v_i_4435_, lean_object* v_bs_4436_, lean_object* v___y_4437_, lean_object* v___y_4438_){
_start:
{
size_t v_sz_boxed_4439_; size_t v_i_boxed_4440_; lean_object* v_res_4441_; 
v_sz_boxed_4439_ = lean_unbox_usize(v_sz_4434_);
lean_dec(v_sz_4434_);
v_i_boxed_4440_ = lean_unbox_usize(v_i_4435_);
lean_dec(v_i_4435_);
v_res_4441_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(v_sz_boxed_4439_, v_i_boxed_4440_, v_bs_4436_, v___y_4437_, v___y_4438_);
lean_dec_ref(v___y_4437_);
return v_res_4441_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(size_t v_sz_4442_, size_t v_i_4443_, lean_object* v_bs_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_){
_start:
{
uint8_t v___x_4447_; 
v___x_4447_ = lean_usize_dec_lt(v_i_4443_, v_sz_4442_);
if (v___x_4447_ == 0)
{
lean_object* v___x_4448_; 
v___x_4448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4448_, 0, v_bs_4444_);
lean_ctor_set(v___x_4448_, 1, v___y_4446_);
return v___x_4448_;
}
else
{
lean_object* v_v_4449_; size_t v_sz_4450_; size_t v___x_4451_; lean_object* v___x_4452_; 
v_v_4449_ = lean_array_uget_borrowed(v_bs_4444_, v_i_4443_);
v_sz_4450_ = lean_array_size(v_v_4449_);
v___x_4451_ = ((size_t)0ULL);
lean_inc(v_v_4449_);
v___x_4452_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(v_sz_4450_, v___x_4451_, v_v_4449_, v___y_4445_, v___y_4446_);
if (lean_obj_tag(v___x_4452_) == 0)
{
lean_object* v_a_4453_; lean_object* v_a_4454_; lean_object* v___x_4455_; lean_object* v_bs_x27_4456_; size_t v___x_4457_; size_t v___x_4458_; lean_object* v___x_4459_; 
v_a_4453_ = lean_ctor_get(v___x_4452_, 0);
lean_inc(v_a_4453_);
v_a_4454_ = lean_ctor_get(v___x_4452_, 1);
lean_inc(v_a_4454_);
lean_dec_ref_known(v___x_4452_, 2);
v___x_4455_ = lean_unsigned_to_nat(0u);
v_bs_x27_4456_ = lean_array_uset(v_bs_4444_, v_i_4443_, v___x_4455_);
v___x_4457_ = ((size_t)1ULL);
v___x_4458_ = lean_usize_add(v_i_4443_, v___x_4457_);
v___x_4459_ = lean_array_uset(v_bs_x27_4456_, v_i_4443_, v_a_4453_);
v_i_4443_ = v___x_4458_;
v_bs_4444_ = v___x_4459_;
v___y_4446_ = v_a_4454_;
goto _start;
}
else
{
lean_dec_ref(v_bs_4444_);
return v___x_4452_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1___boxed(lean_object* v_sz_4461_, lean_object* v_i_4462_, lean_object* v_bs_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_){
_start:
{
size_t v_sz_boxed_4466_; size_t v_i_boxed_4467_; lean_object* v_res_4468_; 
v_sz_boxed_4466_ = lean_unbox_usize(v_sz_4461_);
lean_dec(v_sz_4461_);
v_i_boxed_4467_ = lean_unbox_usize(v_i_4462_);
lean_dec(v_i_4462_);
v_res_4468_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(v_sz_boxed_4466_, v_i_boxed_4467_, v_bs_4463_, v___y_4464_, v___y_4465_);
lean_dec_ref(v___y_4464_);
return v_res_4468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderGroups(lean_object* v_bgs_4469_, lean_object* v_a_4470_, lean_object* v_a_4471_){
_start:
{
size_t v_sz_4472_; size_t v___x_4473_; lean_object* v___x_4474_; 
v_sz_4472_ = lean_array_size(v_bgs_4469_);
v___x_4473_ = ((size_t)0ULL);
v___x_4474_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(v_sz_4472_, v___x_4473_, v_bgs_4469_, v_a_4470_, v_a_4471_);
return v___x_4474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderGroups___boxed(lean_object* v_bgs_4475_, lean_object* v_a_4476_, lean_object* v_a_4477_){
_start:
{
lean_object* v_res_4478_; 
v_res_4478_ = l_Lean_Fmt_fmtBinderGroups(v_bgs_4475_, v_a_4476_, v_a_4477_);
lean_dec_ref(v_a_4476_);
return v_res_4478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithBinderPred(lean_object* v_lhs_4479_, lean_object* v_rhs_4480_, lean_object* v_a_4481_, lean_object* v_a_4482_){
_start:
{
lean_object* v___x_4483_; 
v___x_4483_ = l_Lean_Fmt_fmt(v_lhs_4479_, v_a_4481_, v_a_4482_);
if (lean_obj_tag(v___x_4483_) == 0)
{
lean_object* v_a_4484_; lean_object* v_a_4485_; lean_object* v___x_4486_; 
v_a_4484_ = lean_ctor_get(v___x_4483_, 0);
lean_inc(v_a_4484_);
v_a_4485_ = lean_ctor_get(v___x_4483_, 1);
lean_inc(v_a_4485_);
lean_dec_ref_known(v___x_4483_, 2);
v___x_4486_ = l_Lean_Fmt_fmt(v_rhs_4480_, v_a_4481_, v_a_4485_);
if (lean_obj_tag(v___x_4486_) == 0)
{
lean_object* v_a_4487_; lean_object* v_a_4488_; lean_object* v___x_4490_; uint8_t v_isShared_4491_; uint8_t v_isSharedCheck_4502_; 
v_a_4487_ = lean_ctor_get(v___x_4486_, 0);
v_a_4488_ = lean_ctor_get(v___x_4486_, 1);
v_isSharedCheck_4502_ = !lean_is_exclusive(v___x_4486_);
if (v_isSharedCheck_4502_ == 0)
{
v___x_4490_ = v___x_4486_;
v_isShared_4491_ = v_isSharedCheck_4502_;
goto v_resetjp_4489_;
}
else
{
lean_inc(v_a_4488_);
lean_inc(v_a_4487_);
lean_dec(v___x_4486_);
v___x_4490_ = lean_box(0);
v_isShared_4491_ = v_isSharedCheck_4502_;
goto v_resetjp_4489_;
}
v_resetjp_4489_:
{
lean_object* v___x_4492_; lean_object* v___x_4493_; lean_object* v___x_4494_; lean_object* v___x_4495_; uint8_t v___x_4496_; lean_object* v___x_4497_; lean_object* v___x_4498_; lean_object* v___x_4500_; 
v___x_4492_ = lean_unsigned_to_nat(2u);
v___x_4493_ = lean_mk_empty_array_with_capacity(v___x_4492_);
v___x_4494_ = lean_array_push(v___x_4493_, v_a_4484_);
v___x_4495_ = lean_array_push(v___x_4494_, v_a_4487_);
v___x_4496_ = 1;
v___x_4497_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_4495_, v___x_4496_);
lean_dec_ref(v___x_4495_);
v___x_4498_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4497_);
if (v_isShared_4491_ == 0)
{
lean_ctor_set(v___x_4490_, 0, v___x_4498_);
v___x_4500_ = v___x_4490_;
goto v_reusejp_4499_;
}
else
{
lean_object* v_reuseFailAlloc_4501_; 
v_reuseFailAlloc_4501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4501_, 0, v___x_4498_);
lean_ctor_set(v_reuseFailAlloc_4501_, 1, v_a_4488_);
v___x_4500_ = v_reuseFailAlloc_4501_;
goto v_reusejp_4499_;
}
v_reusejp_4499_:
{
return v___x_4500_;
}
}
}
else
{
lean_dec(v_a_4484_);
return v___x_4486_;
}
}
else
{
lean_dec(v_rhs_4480_);
return v___x_4483_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithBinderPred___boxed(lean_object* v_lhs_4503_, lean_object* v_rhs_4504_, lean_object* v_a_4505_, lean_object* v_a_4506_){
_start:
{
lean_object* v_res_4507_; 
v_res_4507_ = l_Lean_Fmt_fmtWithBinderPred(v_lhs_4503_, v_rhs_4504_, v_a_4505_, v_a_4506_);
lean_dec_ref(v_a_4505_);
return v_res_4507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifierHead(lean_object* v_head_4508_, lean_object* v_a_4509_, lean_object* v_a_4510_){
_start:
{
lean_object* v_quantifier_4511_; lean_object* v_binders_4512_; lean_object* v_typeAscriptionTk_x3f_4513_; lean_object* v_type_x3f_4514_; lean_object* v_commaTk_4515_; lean_object* v___x_4517_; uint8_t v_isShared_4518_; uint8_t v_isSharedCheck_4628_; 
v_quantifier_4511_ = lean_ctor_get(v_head_4508_, 0);
v_binders_4512_ = lean_ctor_get(v_head_4508_, 1);
v_typeAscriptionTk_x3f_4513_ = lean_ctor_get(v_head_4508_, 2);
v_type_x3f_4514_ = lean_ctor_get(v_head_4508_, 3);
v_commaTk_4515_ = lean_ctor_get(v_head_4508_, 4);
v_isSharedCheck_4628_ = !lean_is_exclusive(v_head_4508_);
if (v_isSharedCheck_4628_ == 0)
{
v___x_4517_ = v_head_4508_;
v_isShared_4518_ = v_isSharedCheck_4628_;
goto v_resetjp_4516_;
}
else
{
lean_inc(v_commaTk_4515_);
lean_inc(v_type_x3f_4514_);
lean_inc(v_typeAscriptionTk_x3f_4513_);
lean_inc(v_binders_4512_);
lean_inc(v_quantifier_4511_);
lean_dec(v_head_4508_);
v___x_4517_ = lean_box(0);
v_isShared_4518_ = v_isSharedCheck_4628_;
goto v_resetjp_4516_;
}
v_resetjp_4516_:
{
lean_object* v___x_4519_; 
v___x_4519_ = l_Lean_Fmt_fmt(v_quantifier_4511_, v_a_4509_, v_a_4510_);
if (lean_obj_tag(v___x_4519_) == 0)
{
lean_object* v_a_4520_; lean_object* v_a_4521_; lean_object* v___y_4523_; lean_object* v___y_4524_; lean_object* v___y_4525_; lean_object* v___y_4526_; lean_object* v___y_4527_; lean_object* v___y_4551_; lean_object* v___y_4552_; lean_object* v___y_4553_; lean_object* v___y_4554_; lean_object* v_binderGroups_4570_; lean_object* v___y_4571_; lean_object* v___y_4572_; 
v_a_4520_ = lean_ctor_get(v___x_4519_, 0);
lean_inc(v_a_4520_);
v_a_4521_ = lean_ctor_get(v___x_4519_, 1);
lean_inc(v_a_4521_);
lean_dec_ref_known(v___x_4519_, 2);
if (lean_obj_tag(v_binders_4512_) == 0)
{
lean_object* v_group_4587_; lean_object* v___x_4588_; 
v_group_4587_ = lean_ctor_get(v_binders_4512_, 0);
lean_inc_ref(v_group_4587_);
lean_dec_ref_known(v_binders_4512_, 1);
v___x_4588_ = l_Lean_Fmt_fmtBinderGroups(v_group_4587_, v_a_4509_, v_a_4521_);
if (lean_obj_tag(v___x_4588_) == 0)
{
lean_object* v_a_4589_; lean_object* v_a_4590_; 
v_a_4589_ = lean_ctor_get(v___x_4588_, 0);
lean_inc(v_a_4589_);
v_a_4590_ = lean_ctor_get(v___x_4588_, 1);
lean_inc(v_a_4590_);
lean_dec_ref_known(v___x_4588_, 2);
v_binderGroups_4570_ = v_a_4589_;
v___y_4571_ = v_a_4509_;
v___y_4572_ = v_a_4590_;
goto v___jp_4569_;
}
else
{
lean_object* v_a_4591_; lean_object* v_a_4592_; lean_object* v___x_4594_; uint8_t v_isShared_4595_; uint8_t v_isSharedCheck_4599_; 
lean_dec(v_a_4520_);
lean_del_object(v___x_4517_);
lean_dec(v_commaTk_4515_);
lean_dec(v_type_x3f_4514_);
lean_dec(v_typeAscriptionTk_x3f_4513_);
v_a_4591_ = lean_ctor_get(v___x_4588_, 0);
v_a_4592_ = lean_ctor_get(v___x_4588_, 1);
v_isSharedCheck_4599_ = !lean_is_exclusive(v___x_4588_);
if (v_isSharedCheck_4599_ == 0)
{
v___x_4594_ = v___x_4588_;
v_isShared_4595_ = v_isSharedCheck_4599_;
goto v_resetjp_4593_;
}
else
{
lean_inc(v_a_4592_);
lean_inc(v_a_4591_);
lean_dec(v___x_4588_);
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
else
{
lean_object* v_lhs_4600_; lean_object* v_rhs_4601_; lean_object* v___x_4602_; 
v_lhs_4600_ = lean_ctor_get(v_binders_4512_, 0);
lean_inc(v_lhs_4600_);
v_rhs_4601_ = lean_ctor_get(v_binders_4512_, 1);
lean_inc(v_rhs_4601_);
lean_dec_ref_known(v_binders_4512_, 2);
v___x_4602_ = l_Lean_Fmt_fmtWithBinderPred(v_lhs_4600_, v_rhs_4601_, v_a_4509_, v_a_4521_);
if (lean_obj_tag(v___x_4602_) == 0)
{
lean_object* v_a_4603_; lean_object* v_a_4604_; lean_object* v___x_4605_; lean_object* v___x_4606_; lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; 
v_a_4603_ = lean_ctor_get(v___x_4602_, 0);
lean_inc(v_a_4603_);
v_a_4604_ = lean_ctor_get(v___x_4602_, 1);
lean_inc(v_a_4604_);
lean_dec_ref_known(v___x_4602_, 2);
v___x_4605_ = lean_unsigned_to_nat(1u);
v___x_4606_ = lean_mk_empty_array_with_capacity(v___x_4605_);
lean_inc_ref_n(v___x_4606_, 2);
v___x_4607_ = lean_array_push(v___x_4606_, v_a_4603_);
v___x_4608_ = lean_array_push(v___x_4606_, v___x_4607_);
v___x_4609_ = lean_array_push(v___x_4606_, v___x_4608_);
v_binderGroups_4570_ = v___x_4609_;
v___y_4571_ = v_a_4509_;
v___y_4572_ = v_a_4604_;
goto v___jp_4569_;
}
else
{
lean_object* v_a_4610_; lean_object* v_a_4611_; lean_object* v___x_4613_; uint8_t v_isShared_4614_; uint8_t v_isSharedCheck_4618_; 
lean_dec(v_a_4520_);
lean_del_object(v___x_4517_);
lean_dec(v_commaTk_4515_);
lean_dec(v_type_x3f_4514_);
lean_dec(v_typeAscriptionTk_x3f_4513_);
v_a_4610_ = lean_ctor_get(v___x_4602_, 0);
v_a_4611_ = lean_ctor_get(v___x_4602_, 1);
v_isSharedCheck_4618_ = !lean_is_exclusive(v___x_4602_);
if (v_isSharedCheck_4618_ == 0)
{
v___x_4613_ = v___x_4602_;
v_isShared_4614_ = v_isSharedCheck_4618_;
goto v_resetjp_4612_;
}
else
{
lean_inc(v_a_4611_);
lean_inc(v_a_4610_);
lean_dec(v___x_4602_);
v___x_4613_ = lean_box(0);
v_isShared_4614_ = v_isSharedCheck_4618_;
goto v_resetjp_4612_;
}
v_resetjp_4612_:
{
lean_object* v___x_4616_; 
if (v_isShared_4614_ == 0)
{
v___x_4616_ = v___x_4613_;
goto v_reusejp_4615_;
}
else
{
lean_object* v_reuseFailAlloc_4617_; 
v_reuseFailAlloc_4617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4617_, 0, v_a_4610_);
lean_ctor_set(v_reuseFailAlloc_4617_, 1, v_a_4611_);
v___x_4616_ = v_reuseFailAlloc_4617_;
goto v_reusejp_4615_;
}
v_reusejp_4615_:
{
return v___x_4616_;
}
}
}
}
v___jp_4522_:
{
lean_object* v___x_4528_; 
v___x_4528_ = l_Lean_Fmt_fmt(v_commaTk_4515_, v___y_4525_, v___y_4524_);
if (lean_obj_tag(v___x_4528_) == 0)
{
lean_object* v_a_4529_; lean_object* v_a_4530_; lean_object* v___x_4532_; uint8_t v_isShared_4533_; uint8_t v_isSharedCheck_4540_; 
v_a_4529_ = lean_ctor_get(v___x_4528_, 0);
v_a_4530_ = lean_ctor_get(v___x_4528_, 1);
v_isSharedCheck_4540_ = !lean_is_exclusive(v___x_4528_);
if (v_isSharedCheck_4540_ == 0)
{
v___x_4532_ = v___x_4528_;
v_isShared_4533_ = v_isSharedCheck_4540_;
goto v_resetjp_4531_;
}
else
{
lean_inc(v_a_4530_);
lean_inc(v_a_4529_);
lean_dec(v___x_4528_);
v___x_4532_ = lean_box(0);
v_isShared_4533_ = v_isSharedCheck_4540_;
goto v_resetjp_4531_;
}
v_resetjp_4531_:
{
lean_object* v___x_4535_; 
if (v_isShared_4518_ == 0)
{
lean_ctor_set(v___x_4517_, 4, v_a_4529_);
lean_ctor_set(v___x_4517_, 3, v___y_4527_);
lean_ctor_set(v___x_4517_, 2, v___y_4526_);
lean_ctor_set(v___x_4517_, 1, v___y_4523_);
lean_ctor_set(v___x_4517_, 0, v_a_4520_);
v___x_4535_ = v___x_4517_;
goto v_reusejp_4534_;
}
else
{
lean_object* v_reuseFailAlloc_4539_; 
v_reuseFailAlloc_4539_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4539_, 0, v_a_4520_);
lean_ctor_set(v_reuseFailAlloc_4539_, 1, v___y_4523_);
lean_ctor_set(v_reuseFailAlloc_4539_, 2, v___y_4526_);
lean_ctor_set(v_reuseFailAlloc_4539_, 3, v___y_4527_);
lean_ctor_set(v_reuseFailAlloc_4539_, 4, v_a_4529_);
v___x_4535_ = v_reuseFailAlloc_4539_;
goto v_reusejp_4534_;
}
v_reusejp_4534_:
{
lean_object* v___x_4537_; 
if (v_isShared_4533_ == 0)
{
lean_ctor_set(v___x_4532_, 0, v___x_4535_);
v___x_4537_ = v___x_4532_;
goto v_reusejp_4536_;
}
else
{
lean_object* v_reuseFailAlloc_4538_; 
v_reuseFailAlloc_4538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4538_, 0, v___x_4535_);
lean_ctor_set(v_reuseFailAlloc_4538_, 1, v_a_4530_);
v___x_4537_ = v_reuseFailAlloc_4538_;
goto v_reusejp_4536_;
}
v_reusejp_4536_:
{
return v___x_4537_;
}
}
}
}
else
{
lean_object* v_a_4541_; lean_object* v_a_4542_; lean_object* v___x_4544_; uint8_t v_isShared_4545_; uint8_t v_isSharedCheck_4549_; 
lean_dec_ref(v___y_4527_);
lean_dec_ref(v___y_4526_);
lean_dec_ref(v___y_4523_);
lean_dec(v_a_4520_);
lean_del_object(v___x_4517_);
v_a_4541_ = lean_ctor_get(v___x_4528_, 0);
v_a_4542_ = lean_ctor_get(v___x_4528_, 1);
v_isSharedCheck_4549_ = !lean_is_exclusive(v___x_4528_);
if (v_isSharedCheck_4549_ == 0)
{
v___x_4544_ = v___x_4528_;
v_isShared_4545_ = v_isSharedCheck_4549_;
goto v_resetjp_4543_;
}
else
{
lean_inc(v_a_4542_);
lean_inc(v_a_4541_);
lean_dec(v___x_4528_);
v___x_4544_ = lean_box(0);
v_isShared_4545_ = v_isSharedCheck_4549_;
goto v_resetjp_4543_;
}
v_resetjp_4543_:
{
lean_object* v___x_4547_; 
if (v_isShared_4545_ == 0)
{
v___x_4547_ = v___x_4544_;
goto v_reusejp_4546_;
}
else
{
lean_object* v_reuseFailAlloc_4548_; 
v_reuseFailAlloc_4548_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4548_, 0, v_a_4541_);
lean_ctor_set(v_reuseFailAlloc_4548_, 1, v_a_4542_);
v___x_4547_ = v_reuseFailAlloc_4548_;
goto v_reusejp_4546_;
}
v_reusejp_4546_:
{
return v___x_4547_;
}
}
}
}
v___jp_4550_:
{
if (lean_obj_tag(v_type_x3f_4514_) == 0)
{
lean_object* v___x_4555_; 
v___x_4555_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4523_ = v___y_4552_;
v___y_4524_ = v___y_4551_;
v___y_4525_ = v___y_4553_;
v___y_4526_ = v___y_4554_;
v___y_4527_ = v___x_4555_;
goto v___jp_4522_;
}
else
{
lean_object* v_val_4556_; lean_object* v___x_4557_; 
v_val_4556_ = lean_ctor_get(v_type_x3f_4514_, 0);
lean_inc(v_val_4556_);
lean_dec_ref_known(v_type_x3f_4514_, 1);
v___x_4557_ = l_Lean_Fmt_fmt(v_val_4556_, v___y_4553_, v___y_4551_);
if (lean_obj_tag(v___x_4557_) == 0)
{
lean_object* v_a_4558_; lean_object* v_a_4559_; 
v_a_4558_ = lean_ctor_get(v___x_4557_, 0);
lean_inc(v_a_4558_);
v_a_4559_ = lean_ctor_get(v___x_4557_, 1);
lean_inc(v_a_4559_);
lean_dec_ref_known(v___x_4557_, 2);
v___y_4523_ = v___y_4552_;
v___y_4524_ = v_a_4559_;
v___y_4525_ = v___y_4553_;
v___y_4526_ = v___y_4554_;
v___y_4527_ = v_a_4558_;
goto v___jp_4522_;
}
else
{
lean_object* v_a_4560_; lean_object* v_a_4561_; lean_object* v___x_4563_; uint8_t v_isShared_4564_; uint8_t v_isSharedCheck_4568_; 
lean_dec_ref(v___y_4554_);
lean_dec_ref(v___y_4552_);
lean_dec(v_a_4520_);
lean_del_object(v___x_4517_);
lean_dec(v_commaTk_4515_);
v_a_4560_ = lean_ctor_get(v___x_4557_, 0);
v_a_4561_ = lean_ctor_get(v___x_4557_, 1);
v_isSharedCheck_4568_ = !lean_is_exclusive(v___x_4557_);
if (v_isSharedCheck_4568_ == 0)
{
v___x_4563_ = v___x_4557_;
v_isShared_4564_ = v_isSharedCheck_4568_;
goto v_resetjp_4562_;
}
else
{
lean_inc(v_a_4561_);
lean_inc(v_a_4560_);
lean_dec(v___x_4557_);
v___x_4563_ = lean_box(0);
v_isShared_4564_ = v_isSharedCheck_4568_;
goto v_resetjp_4562_;
}
v_resetjp_4562_:
{
lean_object* v___x_4566_; 
if (v_isShared_4564_ == 0)
{
v___x_4566_ = v___x_4563_;
goto v_reusejp_4565_;
}
else
{
lean_object* v_reuseFailAlloc_4567_; 
v_reuseFailAlloc_4567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4567_, 0, v_a_4560_);
lean_ctor_set(v_reuseFailAlloc_4567_, 1, v_a_4561_);
v___x_4566_ = v_reuseFailAlloc_4567_;
goto v_reusejp_4565_;
}
v_reusejp_4565_:
{
return v___x_4566_;
}
}
}
}
}
v___jp_4569_:
{
if (lean_obj_tag(v_typeAscriptionTk_x3f_4513_) == 0)
{
lean_object* v___x_4573_; 
v___x_4573_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4551_ = v___y_4572_;
v___y_4552_ = v_binderGroups_4570_;
v___y_4553_ = v___y_4571_;
v___y_4554_ = v___x_4573_;
goto v___jp_4550_;
}
else
{
lean_object* v_val_4574_; lean_object* v___x_4575_; 
v_val_4574_ = lean_ctor_get(v_typeAscriptionTk_x3f_4513_, 0);
lean_inc(v_val_4574_);
lean_dec_ref_known(v_typeAscriptionTk_x3f_4513_, 1);
v___x_4575_ = l_Lean_Fmt_fmt(v_val_4574_, v___y_4571_, v___y_4572_);
if (lean_obj_tag(v___x_4575_) == 0)
{
lean_object* v_a_4576_; lean_object* v_a_4577_; 
v_a_4576_ = lean_ctor_get(v___x_4575_, 0);
lean_inc(v_a_4576_);
v_a_4577_ = lean_ctor_get(v___x_4575_, 1);
lean_inc(v_a_4577_);
lean_dec_ref_known(v___x_4575_, 2);
v___y_4551_ = v_a_4577_;
v___y_4552_ = v_binderGroups_4570_;
v___y_4553_ = v___y_4571_;
v___y_4554_ = v_a_4576_;
goto v___jp_4550_;
}
else
{
lean_object* v_a_4578_; lean_object* v_a_4579_; lean_object* v___x_4581_; uint8_t v_isShared_4582_; uint8_t v_isSharedCheck_4586_; 
lean_dec_ref(v_binderGroups_4570_);
lean_dec(v_a_4520_);
lean_del_object(v___x_4517_);
lean_dec(v_commaTk_4515_);
lean_dec(v_type_x3f_4514_);
v_a_4578_ = lean_ctor_get(v___x_4575_, 0);
v_a_4579_ = lean_ctor_get(v___x_4575_, 1);
v_isSharedCheck_4586_ = !lean_is_exclusive(v___x_4575_);
if (v_isSharedCheck_4586_ == 0)
{
v___x_4581_ = v___x_4575_;
v_isShared_4582_ = v_isSharedCheck_4586_;
goto v_resetjp_4580_;
}
else
{
lean_inc(v_a_4579_);
lean_inc(v_a_4578_);
lean_dec(v___x_4575_);
v___x_4581_ = lean_box(0);
v_isShared_4582_ = v_isSharedCheck_4586_;
goto v_resetjp_4580_;
}
v_resetjp_4580_:
{
lean_object* v___x_4584_; 
if (v_isShared_4582_ == 0)
{
v___x_4584_ = v___x_4581_;
goto v_reusejp_4583_;
}
else
{
lean_object* v_reuseFailAlloc_4585_; 
v_reuseFailAlloc_4585_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4585_, 0, v_a_4578_);
lean_ctor_set(v_reuseFailAlloc_4585_, 1, v_a_4579_);
v___x_4584_ = v_reuseFailAlloc_4585_;
goto v_reusejp_4583_;
}
v_reusejp_4583_:
{
return v___x_4584_;
}
}
}
}
}
}
else
{
lean_object* v_a_4619_; lean_object* v_a_4620_; lean_object* v___x_4622_; uint8_t v_isShared_4623_; uint8_t v_isSharedCheck_4627_; 
lean_del_object(v___x_4517_);
lean_dec(v_commaTk_4515_);
lean_dec(v_type_x3f_4514_);
lean_dec(v_typeAscriptionTk_x3f_4513_);
lean_dec_ref(v_binders_4512_);
v_a_4619_ = lean_ctor_get(v___x_4519_, 0);
v_a_4620_ = lean_ctor_get(v___x_4519_, 1);
v_isSharedCheck_4627_ = !lean_is_exclusive(v___x_4519_);
if (v_isSharedCheck_4627_ == 0)
{
v___x_4622_ = v___x_4519_;
v_isShared_4623_ = v_isSharedCheck_4627_;
goto v_resetjp_4621_;
}
else
{
lean_inc(v_a_4620_);
lean_inc(v_a_4619_);
lean_dec(v___x_4519_);
v___x_4622_ = lean_box(0);
v_isShared_4623_ = v_isSharedCheck_4627_;
goto v_resetjp_4621_;
}
v_resetjp_4621_:
{
lean_object* v___x_4625_; 
if (v_isShared_4623_ == 0)
{
v___x_4625_ = v___x_4622_;
goto v_reusejp_4624_;
}
else
{
lean_object* v_reuseFailAlloc_4626_; 
v_reuseFailAlloc_4626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4626_, 0, v_a_4619_);
lean_ctor_set(v_reuseFailAlloc_4626_, 1, v_a_4620_);
v___x_4625_ = v_reuseFailAlloc_4626_;
goto v_reusejp_4624_;
}
v_reusejp_4624_:
{
return v___x_4625_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifierHead___boxed(lean_object* v_head_4629_, lean_object* v_a_4630_, lean_object* v_a_4631_){
_start:
{
lean_object* v_res_4632_; 
v_res_4632_ = l_Lean_Fmt_fmtQuantifierHead(v_head_4629_, v_a_4630_, v_a_4631_);
lean_dec_ref(v_a_4630_);
return v_res_4632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(size_t v_sz_4633_, size_t v_i_4634_, lean_object* v_bs_4635_, lean_object* v___y_4636_, lean_object* v___y_4637_){
_start:
{
uint8_t v___x_4638_; 
v___x_4638_ = lean_usize_dec_lt(v_i_4634_, v_sz_4633_);
if (v___x_4638_ == 0)
{
lean_object* v___x_4639_; 
v___x_4639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4639_, 0, v_bs_4635_);
lean_ctor_set(v___x_4639_, 1, v___y_4637_);
return v___x_4639_;
}
else
{
lean_object* v_v_4640_; lean_object* v___x_4641_; 
v_v_4640_ = lean_array_uget_borrowed(v_bs_4635_, v_i_4634_);
lean_inc(v_v_4640_);
v___x_4641_ = l_Lean_Fmt_fmtQuantifierHead(v_v_4640_, v___y_4636_, v___y_4637_);
if (lean_obj_tag(v___x_4641_) == 0)
{
lean_object* v_a_4642_; lean_object* v_a_4643_; lean_object* v___x_4644_; lean_object* v_bs_x27_4645_; size_t v___x_4646_; size_t v___x_4647_; lean_object* v___x_4648_; 
v_a_4642_ = lean_ctor_get(v___x_4641_, 0);
lean_inc(v_a_4642_);
v_a_4643_ = lean_ctor_get(v___x_4641_, 1);
lean_inc(v_a_4643_);
lean_dec_ref_known(v___x_4641_, 2);
v___x_4644_ = lean_unsigned_to_nat(0u);
v_bs_x27_4645_ = lean_array_uset(v_bs_4635_, v_i_4634_, v___x_4644_);
v___x_4646_ = ((size_t)1ULL);
v___x_4647_ = lean_usize_add(v_i_4634_, v___x_4646_);
v___x_4648_ = lean_array_uset(v_bs_x27_4645_, v_i_4634_, v_a_4642_);
v_i_4634_ = v___x_4647_;
v_bs_4635_ = v___x_4648_;
v___y_4637_ = v_a_4643_;
goto _start;
}
else
{
lean_object* v_a_4650_; lean_object* v_a_4651_; lean_object* v___x_4653_; uint8_t v_isShared_4654_; uint8_t v_isSharedCheck_4658_; 
lean_dec_ref(v_bs_4635_);
v_a_4650_ = lean_ctor_get(v___x_4641_, 0);
v_a_4651_ = lean_ctor_get(v___x_4641_, 1);
v_isSharedCheck_4658_ = !lean_is_exclusive(v___x_4641_);
if (v_isSharedCheck_4658_ == 0)
{
v___x_4653_ = v___x_4641_;
v_isShared_4654_ = v_isSharedCheck_4658_;
goto v_resetjp_4652_;
}
else
{
lean_inc(v_a_4651_);
lean_inc(v_a_4650_);
lean_dec(v___x_4641_);
v___x_4653_ = lean_box(0);
v_isShared_4654_ = v_isSharedCheck_4658_;
goto v_resetjp_4652_;
}
v_resetjp_4652_:
{
lean_object* v___x_4656_; 
if (v_isShared_4654_ == 0)
{
v___x_4656_ = v___x_4653_;
goto v_reusejp_4655_;
}
else
{
lean_object* v_reuseFailAlloc_4657_; 
v_reuseFailAlloc_4657_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4657_, 0, v_a_4650_);
lean_ctor_set(v_reuseFailAlloc_4657_, 1, v_a_4651_);
v___x_4656_ = v_reuseFailAlloc_4657_;
goto v_reusejp_4655_;
}
v_reusejp_4655_:
{
return v___x_4656_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0___boxed(lean_object* v_sz_4659_, lean_object* v_i_4660_, lean_object* v_bs_4661_, lean_object* v___y_4662_, lean_object* v___y_4663_){
_start:
{
size_t v_sz_boxed_4664_; size_t v_i_boxed_4665_; lean_object* v_res_4666_; 
v_sz_boxed_4664_ = lean_unbox_usize(v_sz_4659_);
lean_dec(v_sz_4659_);
v_i_boxed_4665_ = lean_unbox_usize(v_i_4660_);
lean_dec(v_i_4660_);
v_res_4666_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(v_sz_boxed_4664_, v_i_boxed_4665_, v_bs_4661_, v___y_4662_, v___y_4663_);
lean_dec_ref(v___y_4662_);
return v_res_4666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifier(lean_object* v_deconstructQuantifier_x3f_4667_, lean_object* v_stx_4668_, lean_object* v_a_4669_, lean_object* v_a_4670_){
_start:
{
lean_object* v_env_4671_; lean_object* v___x_4672_; lean_object* v_quantifiers_4673_; lean_object* v_body_4674_; lean_object* v___x_4676_; uint8_t v_isShared_4677_; uint8_t v_isSharedCheck_4710_; 
v_env_4671_ = lean_ctor_get(v_a_4669_, 0);
v___x_4672_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(v_env_4671_, v_deconstructQuantifier_x3f_4667_, v_stx_4668_);
v_quantifiers_4673_ = lean_ctor_get(v___x_4672_, 0);
v_body_4674_ = lean_ctor_get(v___x_4672_, 1);
v_isSharedCheck_4710_ = !lean_is_exclusive(v___x_4672_);
if (v_isSharedCheck_4710_ == 0)
{
v___x_4676_ = v___x_4672_;
v_isShared_4677_ = v_isSharedCheck_4710_;
goto v_resetjp_4675_;
}
else
{
lean_inc(v_body_4674_);
lean_inc(v_quantifiers_4673_);
lean_dec(v___x_4672_);
v___x_4676_ = lean_box(0);
v_isShared_4677_ = v_isSharedCheck_4710_;
goto v_resetjp_4675_;
}
v_resetjp_4675_:
{
lean_object* v___x_4678_; lean_object* v___x_4679_; uint8_t v___x_4680_; 
v___x_4678_ = lean_array_get_size(v_quantifiers_4673_);
v___x_4679_ = lean_unsigned_to_nat(0u);
v___x_4680_ = lean_nat_dec_eq(v___x_4678_, v___x_4679_);
if (v___x_4680_ == 0)
{
size_t v_sz_4681_; size_t v___x_4682_; lean_object* v___x_4683_; 
lean_del_object(v___x_4676_);
v_sz_4681_ = lean_array_size(v_quantifiers_4673_);
v___x_4682_ = ((size_t)0ULL);
v___x_4683_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(v_sz_4681_, v___x_4682_, v_quantifiers_4673_, v_a_4669_, v_a_4670_);
if (lean_obj_tag(v___x_4683_) == 0)
{
lean_object* v_a_4684_; lean_object* v_a_4685_; lean_object* v___x_4686_; 
v_a_4684_ = lean_ctor_get(v___x_4683_, 0);
lean_inc(v_a_4684_);
v_a_4685_ = lean_ctor_get(v___x_4683_, 1);
lean_inc(v_a_4685_);
lean_dec_ref_known(v___x_4683_, 2);
v___x_4686_ = l_Lean_Fmt_fmt(v_body_4674_, v_a_4669_, v_a_4685_);
if (lean_obj_tag(v___x_4686_) == 0)
{
lean_object* v_a_4687_; lean_object* v_a_4688_; lean_object* v___x_4690_; uint8_t v_isShared_4691_; uint8_t v_isSharedCheck_4696_; 
v_a_4687_ = lean_ctor_get(v___x_4686_, 0);
v_a_4688_ = lean_ctor_get(v___x_4686_, 1);
v_isSharedCheck_4696_ = !lean_is_exclusive(v___x_4686_);
if (v_isSharedCheck_4696_ == 0)
{
v___x_4690_ = v___x_4686_;
v_isShared_4691_ = v_isSharedCheck_4696_;
goto v_resetjp_4689_;
}
else
{
lean_inc(v_a_4688_);
lean_inc(v_a_4687_);
lean_dec(v___x_4686_);
v___x_4690_ = lean_box(0);
v_isShared_4691_ = v_isSharedCheck_4696_;
goto v_resetjp_4689_;
}
v_resetjp_4689_:
{
lean_object* v___x_4692_; lean_object* v___x_4694_; 
v___x_4692_ = l_Lean_Fmt_Layouts_quantified(v_a_4684_, v_a_4687_);
if (v_isShared_4691_ == 0)
{
lean_ctor_set(v___x_4690_, 0, v___x_4692_);
v___x_4694_ = v___x_4690_;
goto v_reusejp_4693_;
}
else
{
lean_object* v_reuseFailAlloc_4695_; 
v_reuseFailAlloc_4695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4695_, 0, v___x_4692_);
lean_ctor_set(v_reuseFailAlloc_4695_, 1, v_a_4688_);
v___x_4694_ = v_reuseFailAlloc_4695_;
goto v_reusejp_4693_;
}
v_reusejp_4693_:
{
return v___x_4694_;
}
}
}
else
{
lean_dec(v_a_4684_);
return v___x_4686_;
}
}
else
{
lean_object* v_a_4697_; lean_object* v_a_4698_; lean_object* v___x_4700_; uint8_t v_isShared_4701_; uint8_t v_isSharedCheck_4705_; 
lean_dec(v_body_4674_);
v_a_4697_ = lean_ctor_get(v___x_4683_, 0);
v_a_4698_ = lean_ctor_get(v___x_4683_, 1);
v_isSharedCheck_4705_ = !lean_is_exclusive(v___x_4683_);
if (v_isSharedCheck_4705_ == 0)
{
v___x_4700_ = v___x_4683_;
v_isShared_4701_ = v_isSharedCheck_4705_;
goto v_resetjp_4699_;
}
else
{
lean_inc(v_a_4698_);
lean_inc(v_a_4697_);
lean_dec(v___x_4683_);
v___x_4700_ = lean_box(0);
v_isShared_4701_ = v_isSharedCheck_4705_;
goto v_resetjp_4699_;
}
v_resetjp_4699_:
{
lean_object* v___x_4703_; 
if (v_isShared_4701_ == 0)
{
v___x_4703_ = v___x_4700_;
goto v_reusejp_4702_;
}
else
{
lean_object* v_reuseFailAlloc_4704_; 
v_reuseFailAlloc_4704_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4704_, 0, v_a_4697_);
lean_ctor_set(v_reuseFailAlloc_4704_, 1, v_a_4698_);
v___x_4703_ = v_reuseFailAlloc_4704_;
goto v_reusejp_4702_;
}
v_reusejp_4702_:
{
return v___x_4703_;
}
}
}
}
else
{
lean_object* v___x_4706_; lean_object* v___x_4708_; 
lean_dec(v_body_4674_);
lean_dec_ref(v_quantifiers_4673_);
v___x_4706_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_4677_ == 0)
{
lean_ctor_set_tag(v___x_4676_, 1);
lean_ctor_set(v___x_4676_, 1, v_a_4670_);
lean_ctor_set(v___x_4676_, 0, v___x_4706_);
v___x_4708_ = v___x_4676_;
goto v_reusejp_4707_;
}
else
{
lean_object* v_reuseFailAlloc_4709_; 
v_reuseFailAlloc_4709_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4709_, 0, v___x_4706_);
lean_ctor_set(v_reuseFailAlloc_4709_, 1, v_a_4670_);
v___x_4708_ = v_reuseFailAlloc_4709_;
goto v_reusejp_4707_;
}
v_reusejp_4707_:
{
return v___x_4708_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifier___boxed(lean_object* v_deconstructQuantifier_x3f_4711_, lean_object* v_stx_4712_, lean_object* v_a_4713_, lean_object* v_a_4714_){
_start:
{
lean_object* v_res_4715_; 
v_res_4715_ = l_Lean_Fmt_fmtQuantifier(v_deconstructQuantifier_x3f_4711_, v_stx_4712_, v_a_4713_, v_a_4714_);
lean_dec_ref(v_a_4713_);
return v_res_4715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAtomic(lean_object* v_a_4716_, lean_object* v_a_4717_, lean_object* v_a_4718_){
_start:
{
uint8_t v___x_4719_; lean_object* v___x_4720_; 
v___x_4719_ = 0;
v___x_4720_ = l_Lean_Fmt_fmtRaw(v___x_4719_, v_a_4716_, v_a_4717_, v_a_4718_);
return v___x_4720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object* v_a_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_){
_start:
{
lean_object* v_res_4724_; 
v_res_4724_ = l_Lean_Fmt_fmtAtomic(v_a_4721_, v_a_4722_, v_a_4723_);
lean_dec_ref(v_a_4722_);
return v_res_4724_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(lean_object* v_ctx_4725_, lean_object* v_choiceStx_4726_){
_start:
{
uint8_t v___x_4727_; lean_object* v___x_4728_; 
v___x_4727_ = 0;
v___x_4728_ = l_Lean_Syntax_getRange_x3f(v_choiceStx_4726_, v___x_4727_);
if (lean_obj_tag(v___x_4728_) == 0)
{
lean_object* v___x_4729_; 
lean_dec_ref(v_ctx_4725_);
v___x_4729_ = lean_box(0);
return v___x_4729_;
}
else
{
lean_object* v_val_4730_; lean_object* v_resolveChoiceNode_4731_; lean_object* v___x_4732_; 
v_val_4730_ = lean_ctor_get(v___x_4728_, 0);
lean_inc(v_val_4730_);
lean_dec_ref_known(v___x_4728_, 1);
v_resolveChoiceNode_4731_ = lean_ctor_get(v_ctx_4725_, 2);
lean_inc_ref(v_resolveChoiceNode_4731_);
lean_dec_ref(v_ctx_4725_);
v___x_4732_ = lean_apply_1(v_resolveChoiceNode_4731_, v_val_4730_);
if (lean_obj_tag(v___x_4732_) == 0)
{
lean_object* v___x_4733_; 
v___x_4733_ = lean_box(0);
return v___x_4733_;
}
else
{
lean_object* v_val_4734_; lean_object* v___x_4736_; uint8_t v_isShared_4737_; uint8_t v_isSharedCheck_4752_; 
v_val_4734_ = lean_ctor_get(v___x_4732_, 0);
v_isSharedCheck_4752_ = !lean_is_exclusive(v___x_4732_);
if (v_isSharedCheck_4752_ == 0)
{
v___x_4736_ = v___x_4732_;
v_isShared_4737_ = v_isSharedCheck_4752_;
goto v_resetjp_4735_;
}
else
{
lean_inc(v_val_4734_);
lean_dec(v___x_4732_);
v___x_4736_ = lean_box(0);
v_isShared_4737_ = v_isSharedCheck_4752_;
goto v_resetjp_4735_;
}
v_resetjp_4735_:
{
lean_object* v_stx_4738_; lean_object* v_chosenAltIdx_4739_; lean_object* v___x_4740_; lean_object* v___x_4741_; uint8_t v___x_4742_; 
v_stx_4738_ = lean_ctor_get(v_val_4734_, 0);
lean_inc(v_stx_4738_);
v_chosenAltIdx_4739_ = lean_ctor_get(v_val_4734_, 1);
lean_inc(v_chosenAltIdx_4739_);
lean_dec(v_val_4734_);
v___x_4740_ = l_Lean_Syntax_getNumArgs(v_stx_4738_);
lean_dec(v_stx_4738_);
v___x_4741_ = l_Lean_Syntax_getNumArgs(v_choiceStx_4726_);
v___x_4742_ = lean_nat_dec_eq(v___x_4740_, v___x_4741_);
lean_dec(v___x_4741_);
lean_dec(v___x_4740_);
if (v___x_4742_ == 0)
{
lean_object* v___x_4743_; 
lean_dec(v_chosenAltIdx_4739_);
lean_del_object(v___x_4736_);
v___x_4743_ = lean_box(0);
return v___x_4743_;
}
else
{
lean_object* v___x_4744_; lean_object* v___x_4745_; uint8_t v___x_4746_; 
v___x_4744_ = l_Lean_Syntax_getArgs(v_choiceStx_4726_);
v___x_4745_ = lean_array_get_size(v___x_4744_);
v___x_4746_ = lean_nat_dec_lt(v_chosenAltIdx_4739_, v___x_4745_);
if (v___x_4746_ == 0)
{
lean_object* v___x_4747_; 
lean_dec_ref(v___x_4744_);
lean_dec(v_chosenAltIdx_4739_);
lean_del_object(v___x_4736_);
v___x_4747_ = lean_box(0);
return v___x_4747_;
}
else
{
lean_object* v___x_4748_; lean_object* v___x_4750_; 
v___x_4748_ = lean_array_fget(v___x_4744_, v_chosenAltIdx_4739_);
lean_dec(v_chosenAltIdx_4739_);
lean_dec_ref(v___x_4744_);
if (v_isShared_4737_ == 0)
{
lean_ctor_set(v___x_4736_, 0, v___x_4748_);
v___x_4750_ = v___x_4736_;
goto v_reusejp_4749_;
}
else
{
lean_object* v_reuseFailAlloc_4751_; 
v_reuseFailAlloc_4751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4751_, 0, v___x_4748_);
v___x_4750_ = v_reuseFailAlloc_4751_;
goto v_reusejp_4749_;
}
v_reusejp_4749_:
{
return v___x_4750_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f___boxed(lean_object* v_ctx_4753_, lean_object* v_choiceStx_4754_){
_start:
{
lean_object* v_res_4755_; 
v_res_4755_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(v_ctx_4753_, v_choiceStx_4754_);
lean_dec(v_choiceStx_4754_);
return v_res_4755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_resolveChoiceNodes(lean_object* v_ctx_4756_, lean_object* v_x_4757_){
_start:
{
if (lean_obj_tag(v_x_4757_) == 1)
{
lean_object* v_info_4758_; lean_object* v_kind_4759_; lean_object* v_args_4760_; lean_object* v___x_4761_; uint8_t v___x_4762_; 
v_info_4758_ = lean_ctor_get(v_x_4757_, 0);
lean_inc(v_info_4758_);
v_kind_4759_ = lean_ctor_get(v_x_4757_, 1);
lean_inc(v_kind_4759_);
v_args_4760_ = lean_ctor_get(v_x_4757_, 2);
lean_inc_ref(v_args_4760_);
v___x_4761_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_4762_ = lean_name_eq(v_kind_4759_, v___x_4761_);
if (v___x_4762_ == 0)
{
lean_object* v___x_4764_; uint8_t v_isShared_4765_; uint8_t v_isSharedCheck_4772_; 
v_isSharedCheck_4772_ = !lean_is_exclusive(v_x_4757_);
if (v_isSharedCheck_4772_ == 0)
{
lean_object* v_unused_4773_; lean_object* v_unused_4774_; lean_object* v_unused_4775_; 
v_unused_4773_ = lean_ctor_get(v_x_4757_, 2);
lean_dec(v_unused_4773_);
v_unused_4774_ = lean_ctor_get(v_x_4757_, 1);
lean_dec(v_unused_4774_);
v_unused_4775_ = lean_ctor_get(v_x_4757_, 0);
lean_dec(v_unused_4775_);
v___x_4764_ = v_x_4757_;
v_isShared_4765_ = v_isSharedCheck_4772_;
goto v_resetjp_4763_;
}
else
{
lean_dec(v_x_4757_);
v___x_4764_ = lean_box(0);
v_isShared_4765_ = v_isSharedCheck_4772_;
goto v_resetjp_4763_;
}
v_resetjp_4763_:
{
size_t v_sz_4766_; size_t v___x_4767_; lean_object* v___x_4768_; lean_object* v___x_4770_; 
v_sz_4766_ = lean_array_size(v_args_4760_);
v___x_4767_ = ((size_t)0ULL);
v___x_4768_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4756_, v_sz_4766_, v___x_4767_, v_args_4760_);
if (v_isShared_4765_ == 0)
{
lean_ctor_set(v___x_4764_, 2, v___x_4768_);
v___x_4770_ = v___x_4764_;
goto v_reusejp_4769_;
}
else
{
lean_object* v_reuseFailAlloc_4771_; 
v_reuseFailAlloc_4771_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4771_, 0, v_info_4758_);
lean_ctor_set(v_reuseFailAlloc_4771_, 1, v_kind_4759_);
lean_ctor_set(v_reuseFailAlloc_4771_, 2, v___x_4768_);
v___x_4770_ = v_reuseFailAlloc_4771_;
goto v_reusejp_4769_;
}
v_reusejp_4769_:
{
return v___x_4770_;
}
}
}
else
{
lean_object* v___x_4776_; lean_object* v___x_4778_; uint8_t v_isShared_4779_; uint8_t v_isSharedCheck_4788_; 
lean_inc_ref(v_ctx_4756_);
v___x_4776_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(v_ctx_4756_, v_x_4757_);
v_isSharedCheck_4788_ = !lean_is_exclusive(v_x_4757_);
if (v_isSharedCheck_4788_ == 0)
{
lean_object* v_unused_4789_; lean_object* v_unused_4790_; lean_object* v_unused_4791_; 
v_unused_4789_ = lean_ctor_get(v_x_4757_, 2);
lean_dec(v_unused_4789_);
v_unused_4790_ = lean_ctor_get(v_x_4757_, 1);
lean_dec(v_unused_4790_);
v_unused_4791_ = lean_ctor_get(v_x_4757_, 0);
lean_dec(v_unused_4791_);
v___x_4778_ = v_x_4757_;
v_isShared_4779_ = v_isSharedCheck_4788_;
goto v_resetjp_4777_;
}
else
{
lean_dec(v_x_4757_);
v___x_4778_ = lean_box(0);
v_isShared_4779_ = v_isSharedCheck_4788_;
goto v_resetjp_4777_;
}
v_resetjp_4777_:
{
if (lean_obj_tag(v___x_4776_) == 0)
{
size_t v_sz_4780_; size_t v___x_4781_; lean_object* v___x_4782_; lean_object* v___x_4784_; 
v_sz_4780_ = lean_array_size(v_args_4760_);
v___x_4781_ = ((size_t)0ULL);
v___x_4782_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4756_, v_sz_4780_, v___x_4781_, v_args_4760_);
if (v_isShared_4779_ == 0)
{
lean_ctor_set(v___x_4778_, 2, v___x_4782_);
v___x_4784_ = v___x_4778_;
goto v_reusejp_4783_;
}
else
{
lean_object* v_reuseFailAlloc_4785_; 
v_reuseFailAlloc_4785_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4785_, 0, v_info_4758_);
lean_ctor_set(v_reuseFailAlloc_4785_, 1, v_kind_4759_);
lean_ctor_set(v_reuseFailAlloc_4785_, 2, v___x_4782_);
v___x_4784_ = v_reuseFailAlloc_4785_;
goto v_reusejp_4783_;
}
v_reusejp_4783_:
{
return v___x_4784_;
}
}
else
{
lean_object* v_val_4786_; 
lean_del_object(v___x_4778_);
lean_dec_ref(v_args_4760_);
lean_dec(v_kind_4759_);
lean_dec(v_info_4758_);
v_val_4786_ = lean_ctor_get(v___x_4776_, 0);
lean_inc(v_val_4786_);
lean_dec_ref_known(v___x_4776_, 1);
v_x_4757_ = v_val_4786_;
goto _start;
}
}
}
}
else
{
lean_dec_ref(v_ctx_4756_);
return v_x_4757_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(lean_object* v_ctx_4792_, size_t v_sz_4793_, size_t v_i_4794_, lean_object* v_bs_4795_){
_start:
{
uint8_t v___x_4796_; 
v___x_4796_ = lean_usize_dec_lt(v_i_4794_, v_sz_4793_);
if (v___x_4796_ == 0)
{
lean_dec_ref(v_ctx_4792_);
return v_bs_4795_;
}
else
{
lean_object* v_v_4797_; lean_object* v___x_4798_; lean_object* v_bs_x27_4799_; lean_object* v___x_4800_; size_t v___x_4801_; size_t v___x_4802_; lean_object* v___x_4803_; 
v_v_4797_ = lean_array_uget(v_bs_4795_, v_i_4794_);
v___x_4798_ = lean_unsigned_to_nat(0u);
v_bs_x27_4799_ = lean_array_uset(v_bs_4795_, v_i_4794_, v___x_4798_);
lean_inc_ref(v_ctx_4792_);
v___x_4800_ = l_Lean_Fmt_resolveChoiceNodes(v_ctx_4792_, v_v_4797_);
v___x_4801_ = ((size_t)1ULL);
v___x_4802_ = lean_usize_add(v_i_4794_, v___x_4801_);
v___x_4803_ = lean_array_uset(v_bs_x27_4799_, v_i_4794_, v___x_4800_);
v_i_4794_ = v___x_4802_;
v_bs_4795_ = v___x_4803_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0___boxed(lean_object* v_ctx_4805_, lean_object* v_sz_4806_, lean_object* v_i_4807_, lean_object* v_bs_4808_){
_start:
{
size_t v_sz_boxed_4809_; size_t v_i_boxed_4810_; lean_object* v_res_4811_; 
v_sz_boxed_4809_ = lean_unbox_usize(v_sz_4806_);
lean_dec(v_sz_4806_);
v_i_boxed_4810_ = lean_unbox_usize(v_i_4807_);
lean_dec(v_i_4807_);
v_res_4811_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4805_, v_sz_boxed_4809_, v_i_boxed_4810_, v_bs_4808_);
return v_res_4811_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3(void){
_start:
{
lean_object* v___x_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; 
v___x_4818_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode___boxed), 3, 0);
v___x_4819_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2));
v___x_4820_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4820_, 0, v___x_4819_);
lean_ctor_set(v___x_4820_, 1, v___x_4818_);
return v___x_4820_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4(void){
_start:
{
lean_object* v___x_4821_; lean_object* v___x_4822_; 
v___x_4821_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3);
v___x_4822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4822_, 0, v___x_4821_);
return v___x_4822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(lean_object* v_kind_4823_){
_start:
{
lean_object* v___x_4824_; uint8_t v___x_4825_; 
v___x_4824_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_4825_ = lean_name_eq(v_kind_4823_, v___x_4824_);
if (v___x_4825_ == 0)
{
lean_object* v___x_4826_; 
v___x_4826_ = lean_box(0);
return v___x_4826_;
}
else
{
lean_object* v___x_4827_; 
v___x_4827_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4);
return v___x_4827_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___boxed(lean_object* v_kind_4828_){
_start:
{
lean_object* v_res_4829_; 
v_res_4829_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(v_kind_4828_);
lean_dec(v_kind_4828_);
return v_res_4829_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider(lean_object* v_x_4830_, lean_object* v_x_4831_, lean_object* v_kind_4832_){
_start:
{
lean_object* v___x_4833_; 
v___x_4833_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(v_kind_4832_);
return v___x_4833_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___boxed(lean_object* v_x_4834_, lean_object* v_x_4835_, lean_object* v_kind_4836_){
_start:
{
lean_object* v_res_4837_; 
v_res_4837_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider(v_x_4834_, v_x_4835_, v_kind_4836_);
lean_dec(v_kind_4836_);
lean_dec_ref(v_x_4835_);
lean_dec_ref(v_x_4834_);
return v_res_4837_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(lean_object* v_x_4843_){
_start:
{
if (lean_obj_tag(v_x_4843_) == 1)
{
lean_object* v_pre_4844_; lean_object* v_str_4845_; lean_object* v___x_4846_; uint8_t v___x_4847_; 
v_pre_4844_ = lean_ctor_get(v_x_4843_, 0);
v_str_4845_ = lean_ctor_get(v_x_4843_, 1);
v___x_4846_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__0));
v___x_4847_ = lean_string_dec_eq(v_str_4845_, v___x_4846_);
if (v___x_4847_ == 0)
{
lean_object* v___x_4848_; uint8_t v___x_4849_; 
v___x_4848_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__1));
v___x_4849_ = lean_string_dec_eq(v_str_4845_, v___x_4848_);
if (v___x_4849_ == 0)
{
lean_object* v___x_4850_; uint8_t v___x_4851_; 
v___x_4850_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__2));
v___x_4851_ = lean_string_dec_eq(v_str_4845_, v___x_4850_);
if (v___x_4851_ == 0)
{
lean_object* v___x_4852_; uint8_t v___x_4853_; 
v___x_4852_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__3));
v___x_4853_ = lean_string_dec_eq(v_str_4845_, v___x_4852_);
if (v___x_4853_ == 0)
{
lean_object* v___x_4854_; uint8_t v___x_4855_; 
v___x_4854_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__4));
v___x_4855_ = lean_string_dec_eq(v_str_4845_, v___x_4854_);
if (v___x_4855_ == 0)
{
return v___x_4855_;
}
else
{
if (lean_obj_tag(v_pre_4844_) == 0)
{
return v___x_4855_;
}
else
{
return v___x_4853_;
}
}
}
else
{
return v___x_4853_;
}
}
else
{
return v___x_4851_;
}
}
else
{
return v___x_4849_;
}
}
else
{
return v___x_4847_;
}
}
else
{
uint8_t v___x_4856_; 
v___x_4856_ = 0;
return v___x_4856_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___boxed(lean_object* v_x_4857_){
_start:
{
uint8_t v_res_4858_; lean_object* v_r_4859_; 
v_res_4858_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(v_x_4857_);
lean_dec(v_x_4857_);
v_r_4859_ = lean_box(v_res_4858_);
return v_r_4859_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2(void){
_start:
{
lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; 
v___x_4865_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtAtomic___boxed), 3, 0);
v___x_4866_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1));
v___x_4867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4867_, 0, v___x_4866_);
lean_ctor_set(v___x_4867_, 1, v___x_4865_);
return v___x_4867_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3(void){
_start:
{
lean_object* v___x_4868_; lean_object* v___x_4869_; 
v___x_4868_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2);
v___x_4869_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4869_, 0, v___x_4868_);
return v___x_4869_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(lean_object* v_kind_4870_){
_start:
{
uint8_t v___x_4871_; 
v___x_4871_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(v_kind_4870_);
if (v___x_4871_ == 0)
{
lean_object* v___x_4872_; 
v___x_4872_ = lean_box(0);
return v___x_4872_;
}
else
{
lean_object* v___x_4873_; 
v___x_4873_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3);
return v___x_4873_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___boxed(lean_object* v_kind_4874_){
_start:
{
lean_object* v_res_4875_; 
v_res_4875_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(v_kind_4874_);
lean_dec(v_kind_4874_);
return v_res_4875_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider(lean_object* v_x_4876_, lean_object* v_x_4877_, lean_object* v_kind_4878_){
_start:
{
lean_object* v___x_4879_; 
v___x_4879_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(v_kind_4878_);
return v___x_4879_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___boxed(lean_object* v_x_4880_, lean_object* v_x_4881_, lean_object* v_kind_4882_){
_start:
{
lean_object* v_res_4883_; 
v_res_4883_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider(v_x_4880_, v_x_4881_, v_kind_4882_);
lean_dec(v_kind_4882_);
lean_dec_ref(v_x_4881_);
lean_dec_ref(v_x_4880_);
return v_res_4883_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4(void){
_start:
{
lean_object* v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4896_; 
v___x_4894_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPostfixOperator___boxed), 3, 0);
v___x_4895_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3));
v___x_4896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4896_, 0, v___x_4895_);
lean_ctor_set(v___x_4896_, 1, v___x_4894_);
return v___x_4896_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5(void){
_start:
{
lean_object* v___x_4897_; lean_object* v___x_4898_; 
v___x_4897_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4);
v___x_4898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4898_, 0, v___x_4897_);
return v___x_4898_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8(void){
_start:
{
lean_object* v___x_4904_; lean_object* v___x_4905_; lean_object* v___x_4906_; 
v___x_4904_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPrefixOperator___boxed), 3, 0);
v___x_4905_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7));
v___x_4906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4906_, 0, v___x_4905_);
lean_ctor_set(v___x_4906_, 1, v___x_4904_);
return v___x_4906_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9(void){
_start:
{
lean_object* v___x_4907_; lean_object* v___x_4908_; 
v___x_4907_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8);
v___x_4908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4908_, 0, v___x_4907_);
return v___x_4908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider(lean_object* v_env_4909_, lean_object* v_opts_4910_, lean_object* v_kind_4911_){
_start:
{
lean_object* v___x_4912_; 
v___x_4912_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_4909_, v_opts_4910_, v_kind_4911_);
if (lean_obj_tag(v___x_4912_) == 1)
{
lean_object* v_val_4913_; lean_object* v___x_4915_; uint8_t v_isShared_4916_; uint8_t v_isSharedCheck_4923_; 
v_val_4913_ = lean_ctor_get(v___x_4912_, 0);
v_isSharedCheck_4923_ = !lean_is_exclusive(v___x_4912_);
if (v_isSharedCheck_4923_ == 0)
{
v___x_4915_ = v___x_4912_;
v_isShared_4916_ = v_isSharedCheck_4923_;
goto v_resetjp_4914_;
}
else
{
lean_inc(v_val_4913_);
lean_dec(v___x_4912_);
v___x_4915_ = lean_box(0);
v_isShared_4916_ = v_isSharedCheck_4923_;
goto v_resetjp_4914_;
}
v_resetjp_4914_:
{
lean_object* v___x_4917_; lean_object* v___x_4918_; lean_object* v___x_4919_; lean_object* v___x_4921_; 
v___x_4917_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1));
v___x_4918_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtInfixOperator___boxed), 4, 1);
lean_closure_set(v___x_4918_, 0, v_val_4913_);
v___x_4919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4919_, 0, v___x_4917_);
lean_ctor_set(v___x_4919_, 1, v___x_4918_);
if (v_isShared_4916_ == 0)
{
lean_ctor_set(v___x_4915_, 0, v___x_4919_);
v___x_4921_ = v___x_4915_;
goto v_reusejp_4920_;
}
else
{
lean_object* v_reuseFailAlloc_4922_; 
v_reuseFailAlloc_4922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4922_, 0, v___x_4919_);
v___x_4921_ = v_reuseFailAlloc_4922_;
goto v_reusejp_4920_;
}
v_reusejp_4920_:
{
return v___x_4921_;
}
}
}
else
{
uint8_t v___x_4924_; 
lean_dec(v___x_4912_);
v___x_4924_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(v_env_4909_, v_opts_4910_, v_kind_4911_);
if (v___x_4924_ == 0)
{
uint8_t v___x_4925_; 
v___x_4925_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(v_env_4909_, v_opts_4910_, v_kind_4911_);
if (v___x_4925_ == 0)
{
lean_object* v___x_4926_; 
v___x_4926_ = lean_box(0);
return v___x_4926_;
}
else
{
lean_object* v___x_4927_; 
v___x_4927_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5);
return v___x_4927_;
}
}
else
{
lean_object* v___x_4928_; 
v___x_4928_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9);
return v___x_4928_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___boxed(lean_object* v_env_4929_, lean_object* v_opts_4930_, lean_object* v_kind_4931_){
_start:
{
lean_object* v_res_4932_; 
v_res_4932_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider(v_env_4929_, v_opts_4930_, v_kind_4931_);
lean_dec(v_kind_4931_);
lean_dec_ref(v_opts_4930_);
lean_dec_ref(v_env_4929_);
return v_res_4932_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider(lean_object* v_env_4933_, lean_object* v_opts_4934_, lean_object* v_kind_4935_){
_start:
{
uint8_t v___x_4936_; 
v___x_4936_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(v_env_4933_, v_opts_4934_, v_kind_4935_);
if (v___x_4936_ == 0)
{
lean_object* v___x_4937_; 
v___x_4937_ = lean_box(0);
return v___x_4937_;
}
else
{
lean_object* v___x_4938_; 
v___x_4938_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3);
return v___x_4938_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider___boxed(lean_object* v_env_4939_, lean_object* v_opts_4940_, lean_object* v_kind_4941_){
_start:
{
lean_object* v_res_4942_; 
v_res_4942_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider(v_env_4939_, v_opts_4940_, v_kind_4941_);
lean_dec(v_kind_4941_);
lean_dec_ref(v_opts_4940_);
lean_dec_ref(v_env_4939_);
return v_res_4942_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(lean_object* v_x_4943_, lean_object* v_x_4944_){
_start:
{
if (lean_obj_tag(v_x_4943_) == 0)
{
if (lean_obj_tag(v_x_4944_) == 0)
{
uint8_t v___x_4945_; 
v___x_4945_ = 1;
return v___x_4945_;
}
else
{
uint8_t v___x_4946_; 
v___x_4946_ = 0;
return v___x_4946_;
}
}
else
{
if (lean_obj_tag(v_x_4944_) == 0)
{
uint8_t v___x_4947_; 
v___x_4947_ = 0;
return v___x_4947_;
}
else
{
lean_object* v_val_4948_; lean_object* v_val_4949_; uint8_t v___x_4950_; 
v_val_4948_ = lean_ctor_get(v_x_4943_, 0);
v_val_4949_ = lean_ctor_get(v_x_4944_, 0);
v___x_4950_ = lean_nat_dec_eq(v_val_4948_, v_val_4949_);
return v___x_4950_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0___boxed(lean_object* v_x_4951_, lean_object* v_x_4952_){
_start:
{
uint8_t v_res_4953_; lean_object* v_r_4954_; 
v_res_4953_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(v_x_4951_, v_x_4952_);
lean_dec(v_x_4952_);
lean_dec(v_x_4951_);
v_r_4954_ = lean_box(v_res_4953_);
return v_r_4954_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2(lean_object* v_lineInfos_4955_, lean_object* v___f_4956_, lean_object* v___f_4957_, lean_object* v_pos_4958_){
_start:
{
lean_object* v___x_4959_; 
v___x_4959_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_4955_, v_pos_4958_, v___f_4956_, v___f_4957_);
if (lean_obj_tag(v___x_4959_) == 0)
{
lean_object* v___x_4960_; 
v___x_4960_ = lean_box(0);
return v___x_4960_;
}
else
{
lean_object* v_val_4961_; lean_object* v___x_4963_; uint8_t v_isShared_4964_; uint8_t v_isSharedCheck_4969_; 
v_val_4961_ = lean_ctor_get(v___x_4959_, 0);
v_isSharedCheck_4969_ = !lean_is_exclusive(v___x_4959_);
if (v_isSharedCheck_4969_ == 0)
{
v___x_4963_ = v___x_4959_;
v_isShared_4964_ = v_isSharedCheck_4969_;
goto v_resetjp_4962_;
}
else
{
lean_inc(v_val_4961_);
lean_dec(v___x_4959_);
v___x_4963_ = lean_box(0);
v_isShared_4964_ = v_isSharedCheck_4969_;
goto v_resetjp_4962_;
}
v_resetjp_4962_:
{
lean_object* v_fst_4965_; lean_object* v___x_4967_; 
v_fst_4965_ = lean_ctor_get(v_val_4961_, 0);
lean_inc(v_fst_4965_);
lean_dec(v_val_4961_);
if (v_isShared_4964_ == 0)
{
lean_ctor_set(v___x_4963_, 0, v_fst_4965_);
v___x_4967_ = v___x_4963_;
goto v_reusejp_4966_;
}
else
{
lean_object* v_reuseFailAlloc_4968_; 
v_reuseFailAlloc_4968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4968_, 0, v_fst_4965_);
v___x_4967_ = v_reuseFailAlloc_4968_;
goto v_reusejp_4966_;
}
v_reusejp_4966_:
{
return v___x_4967_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2___boxed(lean_object* v_lineInfos_4970_, lean_object* v___f_4971_, lean_object* v___f_4972_, lean_object* v_pos_4973_){
_start:
{
lean_object* v_res_4974_; 
v_res_4974_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2(v_lineInfos_4970_, v___f_4971_, v___f_4972_, v_pos_4973_);
lean_dec_ref(v_lineInfos_4970_);
return v_res_4974_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(lean_object* v_lineInfos_4975_, lean_object* v_a_4976_, lean_object* v_b_4977_){
_start:
{
lean_object* v___f_4978_; lean_object* v___f_4979_; lean_object* v___x_4980_; lean_object* v___x_4981_; uint8_t v___x_4982_; 
v___f_4978_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_4979_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_4980_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2(v_lineInfos_4975_, v___f_4978_, v___f_4979_, v_a_4976_);
v___x_4981_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__2(v_lineInfos_4975_, v___f_4978_, v___f_4979_, v_b_4977_);
v___x_4982_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(v___x_4980_, v___x_4981_);
lean_dec(v___x_4981_);
lean_dec(v___x_4980_);
return v___x_4982_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___boxed(lean_object* v_lineInfos_4983_, lean_object* v_a_4984_, lean_object* v_b_4985_){
_start:
{
uint8_t v_res_4986_; lean_object* v_r_4987_; 
v_res_4986_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_4983_, v_a_4984_, v_b_4985_);
lean_dec_ref(v_lineInfos_4983_);
v_r_4987_ = lean_box(v_res_4986_);
return v_r_4987_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(lean_object* v_val_4988_, uint8_t v_opOnLhsLine_4989_, lean_object* v_val_4990_, uint8_t v_opOnRhsLine_4991_, lean_object* v___x_4992_, lean_object* v___x_4993_, lean_object* v_as_4994_, size_t v_sz_4995_, size_t v_i_4996_, lean_object* v_b_4997_){
_start:
{
lean_object* v_a_4999_; uint8_t v___x_5003_; 
v___x_5003_ = lean_usize_dec_lt(v_i_4996_, v_sz_4995_);
if (v___x_5003_ == 0)
{
lean_dec_ref(v_val_4990_);
lean_dec_ref(v_val_4988_);
return v_b_4997_;
}
else
{
lean_object* v_a_5004_; uint8_t v_kind_5005_; uint8_t v_placement_5006_; lean_object* v_originalTokenRange_5007_; lean_object* v_originalWhitespaceRange_5008_; uint8_t v_originalWhitespaceKind_5009_; lean_object* v_content_5010_; uint8_t v_emptyLineBefore_5011_; uint8_t v___y_5018_; 
v_a_5004_ = lean_array_uget_borrowed(v_as_4994_, v_i_4996_);
v_kind_5005_ = lean_ctor_get_uint8(v_a_5004_, sizeof(void*)*3);
v_placement_5006_ = lean_ctor_get_uint8(v_a_5004_, sizeof(void*)*3 + 1);
v_originalTokenRange_5007_ = lean_ctor_get(v_a_5004_, 0);
v_originalWhitespaceRange_5008_ = lean_ctor_get(v_a_5004_, 1);
v_originalWhitespaceKind_5009_ = lean_ctor_get_uint8(v_a_5004_, sizeof(void*)*3 + 2);
v_content_5010_ = lean_ctor_get(v_a_5004_, 2);
v_emptyLineBefore_5011_ = lean_ctor_get_uint8(v_a_5004_, sizeof(void*)*3 + 3);
if (v_placement_5006_ == 0)
{
lean_object* v___x_5021_; uint8_t v___x_5022_; 
v___x_5021_ = lean_unsigned_to_nat(3u);
v___x_5022_ = lean_nat_dec_eq(v___x_4992_, v___x_5021_);
v___y_5018_ = v___x_5022_;
goto v___jp_5017_;
}
else
{
lean_object* v___x_5023_; uint8_t v___x_5024_; 
v___x_5023_ = lean_unsigned_to_nat(0u);
v___x_5024_ = lean_nat_dec_eq(v___x_4993_, v___x_5023_);
v___y_5018_ = v___x_5024_;
goto v___jp_5017_;
}
v___jp_5012_:
{
uint8_t v___x_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; 
v___x_5013_ = 1;
lean_inc_ref(v_content_5010_);
lean_inc_ref(v_originalWhitespaceRange_5008_);
lean_inc_ref(v_originalTokenRange_5007_);
v___x_5014_ = lean_alloc_ctor(0, 3, 4);
lean_ctor_set(v___x_5014_, 0, v_originalTokenRange_5007_);
lean_ctor_set(v___x_5014_, 1, v_originalWhitespaceRange_5008_);
lean_ctor_set(v___x_5014_, 2, v_content_5010_);
lean_ctor_set_uint8(v___x_5014_, sizeof(void*)*3, v_kind_5005_);
lean_ctor_set_uint8(v___x_5014_, sizeof(void*)*3 + 1, v___x_5013_);
lean_ctor_set_uint8(v___x_5014_, sizeof(void*)*3 + 2, v_originalWhitespaceKind_5009_);
lean_ctor_set_uint8(v___x_5014_, sizeof(void*)*3 + 3, v_emptyLineBefore_5011_);
lean_inc_ref(v_val_4988_);
v___x_5015_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5015_, 0, v___x_5014_);
lean_ctor_set(v___x_5015_, 1, v_val_4988_);
v___x_5016_ = lean_array_push(v_b_4997_, v___x_5015_);
v_a_4999_ = v___x_5016_;
goto v___jp_4998_;
}
v___jp_5017_:
{
if (v___y_5018_ == 0)
{
goto v___jp_5012_;
}
else
{
if (v_opOnRhsLine_4991_ == 0)
{
if (v_opOnLhsLine_4989_ == 0)
{
goto v___jp_5012_;
}
else
{
lean_object* v___x_5019_; lean_object* v___x_5020_; 
lean_inc_ref(v_val_4990_);
lean_inc(v_a_5004_);
v___x_5019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5019_, 0, v_a_5004_);
lean_ctor_set(v___x_5019_, 1, v_val_4990_);
v___x_5020_ = lean_array_push(v_b_4997_, v___x_5019_);
v_a_4999_ = v___x_5020_;
goto v___jp_4998_;
}
}
else
{
v_a_4999_ = v_b_4997_;
goto v___jp_4998_;
}
}
}
}
v___jp_4998_:
{
size_t v___x_5000_; size_t v___x_5001_; 
v___x_5000_ = ((size_t)1ULL);
v___x_5001_ = lean_usize_add(v_i_4996_, v___x_5000_);
v_i_4996_ = v___x_5001_;
v_b_4997_ = v_a_4999_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0___boxed(lean_object* v_val_5025_, lean_object* v_opOnLhsLine_5026_, lean_object* v_val_5027_, lean_object* v_opOnRhsLine_5028_, lean_object* v___x_5029_, lean_object* v___x_5030_, lean_object* v_as_5031_, lean_object* v_sz_5032_, lean_object* v_i_5033_, lean_object* v_b_5034_){
_start:
{
uint8_t v_opOnLhsLine_boxed_5035_; uint8_t v_opOnRhsLine_boxed_5036_; size_t v_sz_boxed_5037_; size_t v_i_boxed_5038_; lean_object* v_res_5039_; 
v_opOnLhsLine_boxed_5035_ = lean_unbox(v_opOnLhsLine_5026_);
v_opOnRhsLine_boxed_5036_ = lean_unbox(v_opOnRhsLine_5028_);
v_sz_boxed_5037_ = lean_unbox_usize(v_sz_5032_);
lean_dec(v_sz_5032_);
v_i_boxed_5038_ = lean_unbox_usize(v_i_5033_);
lean_dec(v_i_5033_);
v_res_5039_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(v_val_5025_, v_opOnLhsLine_boxed_5035_, v_val_5027_, v_opOnRhsLine_boxed_5036_, v___x_5029_, v___x_5030_, v_as_5031_, v_sz_boxed_5037_, v_i_boxed_5038_, v_b_5034_);
lean_dec_ref(v_as_5031_);
lean_dec(v___x_5030_);
lean_dec(v___x_5029_);
return v_res_5039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector(lean_object* v_ctx_5042_, lean_object* v_stx_5043_){
_start:
{
lean_object* v___x_5046_; lean_object* v___x_5047_; uint8_t v___x_5048_; 
v___x_5046_ = l_Lean_Syntax_getNumArgs(v_stx_5043_);
v___x_5047_ = lean_unsigned_to_nat(3u);
v___x_5048_ = lean_nat_dec_eq(v___x_5046_, v___x_5047_);
if (v___x_5048_ == 0)
{
lean_object* v___x_5049_; 
lean_dec(v___x_5046_);
lean_dec(v_stx_5043_);
v___x_5049_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5049_;
}
else
{
lean_object* v___x_5050_; lean_object* v___x_5051_; uint8_t v___x_5052_; 
v___x_5050_ = lean_unsigned_to_nat(1u);
v___x_5051_ = l_Lean_Syntax_getArg(v_stx_5043_, v___x_5050_);
v___x_5052_ = l_Lean_Syntax_isAtom(v___x_5051_);
if (v___x_5052_ == 0)
{
lean_object* v___x_5053_; 
lean_dec(v___x_5051_);
lean_dec(v___x_5046_);
lean_dec(v_stx_5043_);
v___x_5053_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5053_;
}
else
{
lean_object* v_env_5054_; lean_object* v_opts_5055_; lean_object* v_lineInfos_5056_; lean_object* v___x_5057_; lean_object* v___x_5058_; lean_object* v___x_5059_; lean_object* v___x_5060_; lean_object* v___x_5061_; lean_object* v___x_5062_; 
v_env_5054_ = lean_ctor_get(v_ctx_5042_, 0);
v_opts_5055_ = lean_ctor_get(v_ctx_5042_, 1);
v_lineInfos_5056_ = lean_ctor_get(v_ctx_5042_, 2);
v___x_5057_ = lean_unsigned_to_nat(0u);
v___x_5058_ = l_Lean_Syntax_getArg(v_stx_5043_, v___x_5057_);
v___x_5059_ = lean_unsigned_to_nat(2u);
v___x_5060_ = l_Lean_Syntax_getArg(v_stx_5043_, v___x_5059_);
v___x_5061_ = l_Lean_Syntax_getKind(v_stx_5043_);
v___x_5062_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_5054_, v_opts_5055_, v___x_5061_);
lean_dec(v___x_5061_);
if (lean_obj_tag(v___x_5062_) == 0)
{
lean_object* v___x_5063_; 
lean_dec(v___x_5060_);
lean_dec(v___x_5058_);
lean_dec(v___x_5051_);
lean_dec(v___x_5046_);
v___x_5063_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5063_;
}
else
{
lean_object* v_comments_5064_; lean_object* v___x_5065_; uint8_t v___x_5066_; 
lean_dec_ref_known(v___x_5062_, 1);
v_comments_5064_ = l_Lean_Fmt_CommentCollector_Context_trailingComments(v_ctx_5042_, v___x_5051_);
v___x_5065_ = lean_array_get_size(v_comments_5064_);
v___x_5066_ = lean_nat_dec_eq(v___x_5065_, v___x_5057_);
if (v___x_5066_ == 0)
{
lean_object* v___x_5067_; lean_object* v___x_5068_; 
v___x_5067_ = l_Lean_Syntax_getTailInfo(v___x_5058_);
lean_dec(v___x_5058_);
v___x_5068_ = l_Lean_SourceInfo_getRange_x3f(v___x_5066_, v___x_5067_);
lean_dec(v___x_5067_);
if (lean_obj_tag(v___x_5068_) == 1)
{
lean_object* v_val_5069_; lean_object* v___x_5070_; 
v_val_5069_ = lean_ctor_get(v___x_5068_, 0);
lean_inc(v_val_5069_);
lean_dec_ref_known(v___x_5068_, 1);
v___x_5070_ = l_Lean_Syntax_getRange_x3f(v___x_5051_, v___x_5066_);
lean_dec(v___x_5051_);
if (lean_obj_tag(v___x_5070_) == 1)
{
lean_object* v_val_5071_; lean_object* v___x_5072_; 
v_val_5071_ = lean_ctor_get(v___x_5070_, 0);
lean_inc(v_val_5071_);
lean_dec_ref_known(v___x_5070_, 1);
v___x_5072_ = l_Lean_Syntax_getPos_x3f(v___x_5060_, v___x_5066_);
lean_dec(v___x_5060_);
if (lean_obj_tag(v___x_5072_) == 1)
{
lean_object* v_val_5073_; lean_object* v_stop_5074_; lean_object* v_start_5075_; lean_object* v_stop_5076_; uint8_t v_opOnLhsLine_5077_; uint8_t v_opOnRhsLine_5078_; lean_object* v_r_5079_; size_t v_sz_5080_; size_t v___x_5081_; lean_object* v___x_5082_; 
v_val_5073_ = lean_ctor_get(v___x_5072_, 0);
lean_inc(v_val_5073_);
lean_dec_ref_known(v___x_5072_, 1);
v_stop_5074_ = lean_ctor_get(v_val_5069_, 1);
v_start_5075_ = lean_ctor_get(v_val_5071_, 0);
v_stop_5076_ = lean_ctor_get(v_val_5071_, 1);
lean_inc(v_start_5075_);
lean_inc(v_stop_5074_);
v_opOnLhsLine_5077_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_5056_, v_stop_5074_, v_start_5075_);
lean_inc(v_stop_5076_);
v_opOnRhsLine_5078_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_5056_, v_stop_5076_, v_val_5073_);
v_r_5079_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
v_sz_5080_ = lean_array_size(v_comments_5064_);
v___x_5081_ = ((size_t)0ULL);
v___x_5082_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(v_val_5071_, v_opOnLhsLine_5077_, v_val_5069_, v_opOnRhsLine_5078_, v___x_5046_, v___x_5065_, v_comments_5064_, v_sz_5080_, v___x_5081_, v_r_5079_);
lean_dec_ref(v_comments_5064_);
lean_dec(v___x_5046_);
return v___x_5082_;
}
else
{
lean_dec(v___x_5072_);
lean_dec(v_val_5071_);
lean_dec(v_val_5069_);
lean_dec_ref(v_comments_5064_);
lean_dec(v___x_5046_);
goto v___jp_5044_;
}
}
else
{
lean_dec(v___x_5070_);
lean_dec(v_val_5069_);
lean_dec_ref(v_comments_5064_);
lean_dec(v___x_5060_);
lean_dec(v___x_5046_);
goto v___jp_5044_;
}
}
else
{
lean_dec(v___x_5068_);
lean_dec_ref(v_comments_5064_);
lean_dec(v___x_5060_);
lean_dec(v___x_5051_);
lean_dec(v___x_5046_);
goto v___jp_5044_;
}
}
else
{
lean_object* v___x_5083_; 
lean_dec_ref(v_comments_5064_);
lean_dec(v___x_5060_);
lean_dec(v___x_5058_);
lean_dec(v___x_5051_);
lean_dec(v___x_5046_);
v___x_5083_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5083_;
}
}
}
}
v___jp_5044_:
{
lean_object* v___x_5045_; 
v___x_5045_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5045_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___boxed(lean_object* v_ctx_5084_, lean_object* v_stx_5085_){
_start:
{
lean_object* v_res_5086_; 
v_res_5086_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector(v_ctx_5084_, v_stx_5085_);
lean_dec_ref(v_ctx_5084_);
return v_res_5086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(lean_object* v___y_5087_, lean_object* v___y_5088_, lean_object* v___y_5089_, lean_object* v___y_5090_){
_start:
{
lean_object* v___x_5091_; 
lean_inc_ref(v___y_5089_);
v___x_5091_ = lean_apply_3(v___y_5087_, v___y_5088_, v___y_5089_, v___y_5090_);
return v___x_5091_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object* v___y_5092_, lean_object* v___y_5093_, lean_object* v___y_5094_, lean_object* v___y_5095_){
_start:
{
lean_object* v_res_5096_; 
v_res_5096_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(v___y_5092_, v___y_5093_, v___y_5094_, v___y_5095_);
lean_dec_ref(v___y_5094_);
return v_res_5096_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; 
v___f_5099_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__1_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5100_ = l_Lean_Fmt_fmtAttribute;
v___x_5101_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5101_, 0, lean_box(0));
lean_closure_set(v___x_5101_, 1, v___x_5100_);
lean_closure_set(v___x_5101_, 2, v___f_5099_);
return v___x_5101_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_5102_; lean_object* v___x_5103_; lean_object* v___x_5104_; 
v___f_5102_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5103_ = l_Lean_Fmt_infixFmtAttribute;
v___x_5104_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5104_, 0, lean_box(0));
lean_closure_set(v___x_5104_, 1, v___x_5103_);
lean_closure_set(v___x_5104_, 2, v___f_5102_);
return v___x_5104_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; 
v___x_5106_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__4_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5107_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_5108_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5108_, 0, lean_box(0));
lean_closure_set(v___x_5108_, 1, v___x_5107_);
lean_closure_set(v___x_5108_, 2, v___x_5106_);
return v___x_5108_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v___x_5112_; 
v___x_5110_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__6_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5111_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_5112_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5112_, 0, lean_box(0));
lean_closure_set(v___x_5112_, 1, v___x_5111_);
lean_closure_set(v___x_5112_, 2, v___x_5110_);
return v___x_5112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5114_; lean_object* v___x_5115_; lean_object* v___x_5116_; 
v___x_5114_ = lean_unsigned_to_nat(1100u);
v___x_5115_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___boxed), 3, 0);
v___x_5116_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5114_, v___x_5115_);
if (lean_obj_tag(v___x_5116_) == 0)
{
lean_object* v___x_5117_; lean_object* v___x_5118_; lean_object* v___x_5119_; 
lean_dec_ref_known(v___x_5116_, 1);
v___x_5117_ = lean_unsigned_to_nat(1000u);
v___x_5118_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5119_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5117_, v___x_5118_);
if (lean_obj_tag(v___x_5119_) == 0)
{
lean_object* v___x_5120_; lean_object* v___x_5121_; lean_object* v___x_5122_; 
lean_dec_ref_known(v___x_5119_, 1);
v___x_5120_ = lean_unsigned_to_nat(900u);
v___x_5121_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___boxed), 3, 0);
v___x_5122_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5120_, v___x_5121_);
if (lean_obj_tag(v___x_5122_) == 0)
{
lean_object* v___x_5123_; lean_object* v___x_5124_; lean_object* v___x_5125_; 
lean_dec_ref_known(v___x_5122_, 1);
v___x_5123_ = lean_unsigned_to_nat(800u);
v___x_5124_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5125_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5123_, v___x_5124_);
if (lean_obj_tag(v___x_5125_) == 0)
{
lean_object* v___x_5126_; lean_object* v___x_5127_; 
lean_dec_ref_known(v___x_5125_, 1);
v___x_5126_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5127_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5123_, v___x_5126_);
if (lean_obj_tag(v___x_5127_) == 0)
{
lean_object* v___x_5128_; lean_object* v___x_5129_; 
lean_dec_ref_known(v___x_5127_, 1);
v___x_5128_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5129_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5123_, v___x_5128_);
if (lean_obj_tag(v___x_5129_) == 0)
{
lean_object* v___x_5130_; lean_object* v___x_5131_; lean_object* v___x_5132_; 
lean_dec_ref_known(v___x_5129_, 1);
v___x_5130_ = lean_unsigned_to_nat(600u);
v___x_5131_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___boxed), 3, 0);
v___x_5132_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5130_, v___x_5131_);
if (lean_obj_tag(v___x_5132_) == 0)
{
lean_object* v___x_5133_; lean_object* v___x_5134_; lean_object* v___x_5135_; 
lean_dec_ref_known(v___x_5132_, 1);
v___x_5133_ = lean_unsigned_to_nat(400u);
v___x_5134_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider___boxed), 3, 0);
v___x_5135_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5133_, v___x_5134_);
return v___x_5135_;
}
else
{
return v___x_5132_;
}
}
else
{
return v___x_5129_;
}
}
else
{
return v___x_5127_;
}
}
else
{
return v___x_5125_;
}
}
else
{
return v___x_5122_;
}
}
else
{
return v___x_5119_;
}
}
else
{
return v___x_5116_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object* v_a_5136_){
_start:
{
lean_object* v_res_5137_; 
v_res_5137_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_();
return v_res_5137_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5139_; lean_object* v___x_5140_; lean_object* v___x_5141_; 
v___x_5139_ = lean_unsigned_to_nat(500u);
v___x_5140_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___boxed), 2, 0);
v___x_5141_ = l_Lean_Fmt_addBuiltinCommentCollector(v___x_5139_, v___x_5140_);
return v___x_5141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2____boxed(lean_object* v_a_5142_){
_start:
{
lean_object* v_res_5143_; 
v_res_5143_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_();
return v_res_5143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt_x3f(lean_object* v_stx_x3f_5144_, lean_object* v_a_5145_, lean_object* v_a_5146_){
_start:
{
if (lean_obj_tag(v_stx_x3f_5144_) == 1)
{
lean_object* v_val_5147_; lean_object* v___x_5148_; 
v_val_5147_ = lean_ctor_get(v_stx_x3f_5144_, 0);
lean_inc(v_val_5147_);
lean_dec_ref_known(v_stx_x3f_5144_, 1);
v___x_5148_ = l_Lean_Fmt_fmt(v_val_5147_, v_a_5145_, v_a_5146_);
return v___x_5148_;
}
else
{
lean_object* v___x_5149_; lean_object* v___x_5150_; 
lean_dec(v_stx_x3f_5144_);
v___x_5149_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5150_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5150_, 0, v___x_5149_);
lean_ctor_set(v___x_5150_, 1, v_a_5146_);
return v___x_5150_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt_x3f___boxed(lean_object* v_stx_x3f_5151_, lean_object* v_a_5152_, lean_object* v_a_5153_){
_start:
{
lean_object* v_res_5154_; 
v_res_5154_ = l_Lean_Fmt_fmt_x3f(v_stx_x3f_5151_, v_a_5152_, v_a_5153_);
lean_dec_ref(v_a_5152_);
return v_res_5154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith_x3f(lean_object* v_f_5155_, lean_object* v_formatterName_5156_, lean_object* v_stx_x3f_5157_, lean_object* v_a_5158_, lean_object* v_a_5159_){
_start:
{
if (lean_obj_tag(v_stx_x3f_5157_) == 1)
{
lean_object* v_val_5160_; lean_object* v___x_5161_; 
v_val_5160_ = lean_ctor_get(v_stx_x3f_5157_, 0);
lean_inc(v_val_5160_);
lean_dec_ref_known(v_stx_x3f_5157_, 1);
v___x_5161_ = l_Lean_Fmt_fmtWith(v_f_5155_, v_formatterName_5156_, v_val_5160_, v_a_5158_, v_a_5159_);
return v___x_5161_;
}
else
{
lean_object* v___x_5162_; lean_object* v___x_5163_; 
lean_dec(v_stx_x3f_5157_);
lean_dec(v_formatterName_5156_);
lean_dec_ref(v_f_5155_);
v___x_5162_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5163_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5163_, 0, v___x_5162_);
lean_ctor_set(v___x_5163_, 1, v_a_5159_);
return v___x_5163_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith_x3f___boxed(lean_object* v_f_5164_, lean_object* v_formatterName_5165_, lean_object* v_stx_x3f_5166_, lean_object* v_a_5167_, lean_object* v_a_5168_){
_start:
{
lean_object* v_res_5169_; 
v_res_5169_ = l_Lean_Fmt_fmtWith_x3f(v_f_5164_, v_formatterName_5165_, v_stx_x3f_5166_, v_a_5167_, v_a_5168_);
lean_dec_ref(v_a_5167_);
return v_res_5169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object* v_array_5170_, lean_object* v_a_5171_, lean_object* v_a_5172_){
_start:
{
size_t v_sz_5173_; size_t v___x_5174_; lean_object* v___x_5175_; 
v_sz_5173_ = lean_array_size(v_array_5170_);
v___x_5174_ = ((size_t)0ULL);
v___x_5175_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5173_, v___x_5174_, v_array_5170_, v_a_5171_, v_a_5172_);
return v___x_5175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___redArg___boxed(lean_object* v_array_5176_, lean_object* v_a_5177_, lean_object* v_a_5178_){
_start:
{
lean_object* v_res_5179_; 
v_res_5179_ = l_Lean_Fmt_fmtArray___redArg(v_array_5176_, v_a_5177_, v_a_5178_);
lean_dec_ref(v_a_5177_);
return v_res_5179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray(lean_object* v_ks_5180_, lean_object* v_array_5181_, lean_object* v_a_5182_, lean_object* v_a_5183_){
_start:
{
lean_object* v___x_5184_; 
v___x_5184_ = l_Lean_Fmt_fmtArray___redArg(v_array_5181_, v_a_5182_, v_a_5183_);
return v___x_5184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___boxed(lean_object* v_ks_5185_, lean_object* v_array_5186_, lean_object* v_a_5187_, lean_object* v_a_5188_){
_start:
{
lean_object* v_res_5189_; 
v_res_5189_ = l_Lean_Fmt_fmtArray(v_ks_5185_, v_array_5186_, v_a_5187_, v_a_5188_);
lean_dec_ref(v_a_5187_);
lean_dec(v_ks_5185_);
return v_res_5189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(lean_object* v_f_5190_, lean_object* v_formatterName_5191_, size_t v_sz_5192_, size_t v_i_5193_, lean_object* v_bs_5194_, lean_object* v___y_5195_, lean_object* v___y_5196_){
_start:
{
uint8_t v___x_5197_; 
v___x_5197_ = lean_usize_dec_lt(v_i_5193_, v_sz_5192_);
if (v___x_5197_ == 0)
{
lean_object* v___x_5198_; 
lean_dec(v_formatterName_5191_);
lean_dec_ref(v_f_5190_);
v___x_5198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5198_, 0, v_bs_5194_);
lean_ctor_set(v___x_5198_, 1, v___y_5196_);
return v___x_5198_;
}
else
{
lean_object* v_v_5199_; lean_object* v___x_5200_; 
v_v_5199_ = lean_array_uget_borrowed(v_bs_5194_, v_i_5193_);
lean_inc(v_v_5199_);
lean_inc(v_formatterName_5191_);
lean_inc_ref(v_f_5190_);
v___x_5200_ = l_Lean_Fmt_fmtWith(v_f_5190_, v_formatterName_5191_, v_v_5199_, v___y_5195_, v___y_5196_);
if (lean_obj_tag(v___x_5200_) == 0)
{
lean_object* v_a_5201_; lean_object* v_a_5202_; lean_object* v___x_5203_; lean_object* v_bs_x27_5204_; size_t v___x_5205_; size_t v___x_5206_; lean_object* v___x_5207_; 
v_a_5201_ = lean_ctor_get(v___x_5200_, 0);
lean_inc(v_a_5201_);
v_a_5202_ = lean_ctor_get(v___x_5200_, 1);
lean_inc(v_a_5202_);
lean_dec_ref_known(v___x_5200_, 2);
v___x_5203_ = lean_unsigned_to_nat(0u);
v_bs_x27_5204_ = lean_array_uset(v_bs_5194_, v_i_5193_, v___x_5203_);
v___x_5205_ = ((size_t)1ULL);
v___x_5206_ = lean_usize_add(v_i_5193_, v___x_5205_);
v___x_5207_ = lean_array_uset(v_bs_x27_5204_, v_i_5193_, v_a_5201_);
v_i_5193_ = v___x_5206_;
v_bs_5194_ = v___x_5207_;
v___y_5196_ = v_a_5202_;
goto _start;
}
else
{
lean_object* v_a_5209_; lean_object* v_a_5210_; lean_object* v___x_5212_; uint8_t v_isShared_5213_; uint8_t v_isSharedCheck_5217_; 
lean_dec_ref(v_bs_5194_);
lean_dec(v_formatterName_5191_);
lean_dec_ref(v_f_5190_);
v_a_5209_ = lean_ctor_get(v___x_5200_, 0);
v_a_5210_ = lean_ctor_get(v___x_5200_, 1);
v_isSharedCheck_5217_ = !lean_is_exclusive(v___x_5200_);
if (v_isSharedCheck_5217_ == 0)
{
v___x_5212_ = v___x_5200_;
v_isShared_5213_ = v_isSharedCheck_5217_;
goto v_resetjp_5211_;
}
else
{
lean_inc(v_a_5210_);
lean_inc(v_a_5209_);
lean_dec(v___x_5200_);
v___x_5212_ = lean_box(0);
v_isShared_5213_ = v_isSharedCheck_5217_;
goto v_resetjp_5211_;
}
v_resetjp_5211_:
{
lean_object* v___x_5215_; 
if (v_isShared_5213_ == 0)
{
v___x_5215_ = v___x_5212_;
goto v_reusejp_5214_;
}
else
{
lean_object* v_reuseFailAlloc_5216_; 
v_reuseFailAlloc_5216_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5216_, 0, v_a_5209_);
lean_ctor_set(v_reuseFailAlloc_5216_, 1, v_a_5210_);
v___x_5215_ = v_reuseFailAlloc_5216_;
goto v_reusejp_5214_;
}
v_reusejp_5214_:
{
return v___x_5215_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0___boxed(lean_object* v_f_5218_, lean_object* v_formatterName_5219_, lean_object* v_sz_5220_, lean_object* v_i_5221_, lean_object* v_bs_5222_, lean_object* v___y_5223_, lean_object* v___y_5224_){
_start:
{
size_t v_sz_boxed_5225_; size_t v_i_boxed_5226_; lean_object* v_res_5227_; 
v_sz_boxed_5225_ = lean_unbox_usize(v_sz_5220_);
lean_dec(v_sz_5220_);
v_i_boxed_5226_ = lean_unbox_usize(v_i_5221_);
lean_dec(v_i_5221_);
v_res_5227_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(v_f_5218_, v_formatterName_5219_, v_sz_boxed_5225_, v_i_boxed_5226_, v_bs_5222_, v___y_5223_, v___y_5224_);
lean_dec_ref(v___y_5223_);
return v_res_5227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___redArg(lean_object* v_f_5228_, lean_object* v_formatterName_5229_, lean_object* v_array_5230_, lean_object* v_a_5231_, lean_object* v_a_5232_){
_start:
{
size_t v_sz_5233_; size_t v___x_5234_; lean_object* v___x_5235_; 
v_sz_5233_ = lean_array_size(v_array_5230_);
v___x_5234_ = ((size_t)0ULL);
v___x_5235_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(v_f_5228_, v_formatterName_5229_, v_sz_5233_, v___x_5234_, v_array_5230_, v_a_5231_, v_a_5232_);
return v___x_5235_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___redArg___boxed(lean_object* v_f_5236_, lean_object* v_formatterName_5237_, lean_object* v_array_5238_, lean_object* v_a_5239_, lean_object* v_a_5240_){
_start:
{
lean_object* v_res_5241_; 
v_res_5241_ = l_Lean_Fmt_fmtArrayWith___redArg(v_f_5236_, v_formatterName_5237_, v_array_5238_, v_a_5239_, v_a_5240_);
lean_dec_ref(v_a_5239_);
return v_res_5241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith(lean_object* v_ks_5242_, lean_object* v_f_5243_, lean_object* v_formatterName_5244_, lean_object* v_array_5245_, lean_object* v_a_5246_, lean_object* v_a_5247_){
_start:
{
lean_object* v___x_5248_; 
v___x_5248_ = l_Lean_Fmt_fmtArrayWith___redArg(v_f_5243_, v_formatterName_5244_, v_array_5245_, v_a_5246_, v_a_5247_);
return v___x_5248_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___boxed(lean_object* v_ks_5249_, lean_object* v_f_5250_, lean_object* v_formatterName_5251_, lean_object* v_array_5252_, lean_object* v_a_5253_, lean_object* v_a_5254_){
_start:
{
lean_object* v_res_5255_; 
v_res_5255_ = l_Lean_Fmt_fmtArrayWith(v_ks_5249_, v_f_5250_, v_formatterName_5251_, v_array_5252_, v_a_5253_, v_a_5254_);
lean_dec_ref(v_a_5253_);
lean_dec(v_ks_5249_);
return v_res_5255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___redArg(lean_object* v_sepArray_5256_, lean_object* v_a_5257_, lean_object* v_a_5258_){
_start:
{
size_t v_sz_5259_; size_t v___x_5260_; lean_object* v___x_5261_; 
v_sz_5259_ = lean_array_size(v_sepArray_5256_);
v___x_5260_ = ((size_t)0ULL);
v___x_5261_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5259_, v___x_5260_, v_sepArray_5256_, v_a_5257_, v_a_5258_);
if (lean_obj_tag(v___x_5261_) == 0)
{
lean_object* v_a_5262_; lean_object* v_a_5263_; lean_object* v___x_5265_; uint8_t v_isShared_5266_; uint8_t v_isSharedCheck_5270_; 
v_a_5262_ = lean_ctor_get(v___x_5261_, 0);
v_a_5263_ = lean_ctor_get(v___x_5261_, 1);
v_isSharedCheck_5270_ = !lean_is_exclusive(v___x_5261_);
if (v_isSharedCheck_5270_ == 0)
{
v___x_5265_ = v___x_5261_;
v_isShared_5266_ = v_isSharedCheck_5270_;
goto v_resetjp_5264_;
}
else
{
lean_inc(v_a_5263_);
lean_inc(v_a_5262_);
lean_dec(v___x_5261_);
v___x_5265_ = lean_box(0);
v_isShared_5266_ = v_isSharedCheck_5270_;
goto v_resetjp_5264_;
}
v_resetjp_5264_:
{
lean_object* v___x_5268_; 
if (v_isShared_5266_ == 0)
{
v___x_5268_ = v___x_5265_;
goto v_reusejp_5267_;
}
else
{
lean_object* v_reuseFailAlloc_5269_; 
v_reuseFailAlloc_5269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5269_, 0, v_a_5262_);
lean_ctor_set(v_reuseFailAlloc_5269_, 1, v_a_5263_);
v___x_5268_ = v_reuseFailAlloc_5269_;
goto v_reusejp_5267_;
}
v_reusejp_5267_:
{
return v___x_5268_;
}
}
}
else
{
lean_object* v_a_5271_; lean_object* v_a_5272_; lean_object* v___x_5274_; uint8_t v_isShared_5275_; uint8_t v_isSharedCheck_5279_; 
v_a_5271_ = lean_ctor_get(v___x_5261_, 0);
v_a_5272_ = lean_ctor_get(v___x_5261_, 1);
v_isSharedCheck_5279_ = !lean_is_exclusive(v___x_5261_);
if (v_isSharedCheck_5279_ == 0)
{
v___x_5274_ = v___x_5261_;
v_isShared_5275_ = v_isSharedCheck_5279_;
goto v_resetjp_5273_;
}
else
{
lean_inc(v_a_5272_);
lean_inc(v_a_5271_);
lean_dec(v___x_5261_);
v___x_5274_ = lean_box(0);
v_isShared_5275_ = v_isSharedCheck_5279_;
goto v_resetjp_5273_;
}
v_resetjp_5273_:
{
lean_object* v___x_5277_; 
if (v_isShared_5275_ == 0)
{
v___x_5277_ = v___x_5274_;
goto v_reusejp_5276_;
}
else
{
lean_object* v_reuseFailAlloc_5278_; 
v_reuseFailAlloc_5278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5278_, 0, v_a_5271_);
lean_ctor_set(v_reuseFailAlloc_5278_, 1, v_a_5272_);
v___x_5277_ = v_reuseFailAlloc_5278_;
goto v_reusejp_5276_;
}
v_reusejp_5276_:
{
return v___x_5277_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___redArg___boxed(lean_object* v_sepArray_5280_, lean_object* v_a_5281_, lean_object* v_a_5282_){
_start:
{
lean_object* v_res_5283_; 
v_res_5283_ = l_Lean_Fmt_fmtSepArray___redArg(v_sepArray_5280_, v_a_5281_, v_a_5282_);
lean_dec_ref(v_a_5281_);
return v_res_5283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray(lean_object* v_sep_5284_, lean_object* v_sepArray_5285_, lean_object* v_a_5286_, lean_object* v_a_5287_){
_start:
{
lean_object* v___x_5288_; 
v___x_5288_ = l_Lean_Fmt_fmtSepArray___redArg(v_sepArray_5285_, v_a_5286_, v_a_5287_);
return v___x_5288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___boxed(lean_object* v_sep_5289_, lean_object* v_sepArray_5290_, lean_object* v_a_5291_, lean_object* v_a_5292_){
_start:
{
lean_object* v_res_5293_; 
v_res_5293_ = l_Lean_Fmt_fmtSepArray(v_sep_5289_, v_sepArray_5290_, v_a_5291_, v_a_5292_);
lean_dec_ref(v_a_5291_);
lean_dec_ref(v_sep_5289_);
return v_res_5293_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(lean_object* v_f_5294_, lean_object* v_formatterName_5295_, size_t v_sz_5296_, size_t v_i_5297_, lean_object* v_bs_5298_, lean_object* v___y_5299_, lean_object* v___y_5300_){
_start:
{
uint8_t v___x_5301_; 
v___x_5301_ = lean_usize_dec_lt(v_i_5297_, v_sz_5296_);
if (v___x_5301_ == 0)
{
lean_object* v___x_5302_; 
lean_dec(v_formatterName_5295_);
lean_dec_ref(v_f_5294_);
v___x_5302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5302_, 0, v_bs_5298_);
lean_ctor_set(v___x_5302_, 1, v___y_5300_);
return v___x_5302_;
}
else
{
lean_object* v_v_5303_; lean_object* v___x_5304_; lean_object* v_bs_x27_5305_; lean_object* v___y_5307_; lean_object* v___x_5323_; lean_object* v___x_5324_; lean_object* v___x_5325_; uint8_t v___x_5326_; 
v_v_5303_ = lean_array_uget(v_bs_5298_, v_i_5297_);
v___x_5304_ = lean_unsigned_to_nat(0u);
v_bs_x27_5305_ = lean_array_uset(v_bs_5298_, v_i_5297_, v___x_5304_);
v___x_5323_ = lean_usize_to_nat(v_i_5297_);
v___x_5324_ = lean_unsigned_to_nat(2u);
v___x_5325_ = lean_nat_mod(v___x_5323_, v___x_5324_);
lean_dec(v___x_5323_);
v___x_5326_ = lean_nat_dec_eq(v___x_5325_, v___x_5304_);
lean_dec(v___x_5325_);
if (v___x_5326_ == 0)
{
lean_object* v___x_5327_; 
v___x_5327_ = l_Lean_Fmt_fmt(v_v_5303_, v___y_5299_, v___y_5300_);
v___y_5307_ = v___x_5327_;
goto v___jp_5306_;
}
else
{
lean_object* v___x_5328_; 
lean_inc(v_formatterName_5295_);
lean_inc_ref(v_f_5294_);
v___x_5328_ = l_Lean_Fmt_fmtWith(v_f_5294_, v_formatterName_5295_, v_v_5303_, v___y_5299_, v___y_5300_);
v___y_5307_ = v___x_5328_;
goto v___jp_5306_;
}
v___jp_5306_:
{
if (lean_obj_tag(v___y_5307_) == 0)
{
lean_object* v_a_5308_; lean_object* v_a_5309_; size_t v___x_5310_; size_t v___x_5311_; lean_object* v___x_5312_; 
v_a_5308_ = lean_ctor_get(v___y_5307_, 0);
lean_inc(v_a_5308_);
v_a_5309_ = lean_ctor_get(v___y_5307_, 1);
lean_inc(v_a_5309_);
lean_dec_ref_known(v___y_5307_, 2);
v___x_5310_ = ((size_t)1ULL);
v___x_5311_ = lean_usize_add(v_i_5297_, v___x_5310_);
v___x_5312_ = lean_array_uset(v_bs_x27_5305_, v_i_5297_, v_a_5308_);
v_i_5297_ = v___x_5311_;
v_bs_5298_ = v___x_5312_;
v___y_5300_ = v_a_5309_;
goto _start;
}
else
{
lean_object* v_a_5314_; lean_object* v_a_5315_; lean_object* v___x_5317_; uint8_t v_isShared_5318_; uint8_t v_isSharedCheck_5322_; 
lean_dec_ref(v_bs_x27_5305_);
lean_dec(v_formatterName_5295_);
lean_dec_ref(v_f_5294_);
v_a_5314_ = lean_ctor_get(v___y_5307_, 0);
v_a_5315_ = lean_ctor_get(v___y_5307_, 1);
v_isSharedCheck_5322_ = !lean_is_exclusive(v___y_5307_);
if (v_isSharedCheck_5322_ == 0)
{
v___x_5317_ = v___y_5307_;
v_isShared_5318_ = v_isSharedCheck_5322_;
goto v_resetjp_5316_;
}
else
{
lean_inc(v_a_5315_);
lean_inc(v_a_5314_);
lean_dec(v___y_5307_);
v___x_5317_ = lean_box(0);
v_isShared_5318_ = v_isSharedCheck_5322_;
goto v_resetjp_5316_;
}
v_resetjp_5316_:
{
lean_object* v___x_5320_; 
if (v_isShared_5318_ == 0)
{
v___x_5320_ = v___x_5317_;
goto v_reusejp_5319_;
}
else
{
lean_object* v_reuseFailAlloc_5321_; 
v_reuseFailAlloc_5321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5321_, 0, v_a_5314_);
lean_ctor_set(v_reuseFailAlloc_5321_, 1, v_a_5315_);
v___x_5320_ = v_reuseFailAlloc_5321_;
goto v_reusejp_5319_;
}
v_reusejp_5319_:
{
return v___x_5320_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg___boxed(lean_object* v_f_5329_, lean_object* v_formatterName_5330_, lean_object* v_sz_5331_, lean_object* v_i_5332_, lean_object* v_bs_5333_, lean_object* v___y_5334_, lean_object* v___y_5335_){
_start:
{
size_t v_sz_boxed_5336_; size_t v_i_boxed_5337_; lean_object* v_res_5338_; 
v_sz_boxed_5336_ = lean_unbox_usize(v_sz_5331_);
lean_dec(v_sz_5331_);
v_i_boxed_5337_ = lean_unbox_usize(v_i_5332_);
lean_dec(v_i_5332_);
v_res_5338_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5329_, v_formatterName_5330_, v_sz_boxed_5336_, v_i_boxed_5337_, v_bs_5333_, v___y_5334_, v___y_5335_);
lean_dec_ref(v___y_5334_);
return v_res_5338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___redArg(lean_object* v_f_5339_, lean_object* v_formatterName_5340_, lean_object* v_sepArray_5341_, lean_object* v_a_5342_, lean_object* v_a_5343_){
_start:
{
size_t v_sz_5344_; size_t v___x_5345_; lean_object* v___x_5346_; 
v_sz_5344_ = lean_array_size(v_sepArray_5341_);
v___x_5345_ = ((size_t)0ULL);
v___x_5346_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5339_, v_formatterName_5340_, v_sz_5344_, v___x_5345_, v_sepArray_5341_, v_a_5342_, v_a_5343_);
if (lean_obj_tag(v___x_5346_) == 0)
{
lean_object* v_a_5347_; lean_object* v_a_5348_; lean_object* v___x_5350_; uint8_t v_isShared_5351_; uint8_t v_isSharedCheck_5355_; 
v_a_5347_ = lean_ctor_get(v___x_5346_, 0);
v_a_5348_ = lean_ctor_get(v___x_5346_, 1);
v_isSharedCheck_5355_ = !lean_is_exclusive(v___x_5346_);
if (v_isSharedCheck_5355_ == 0)
{
v___x_5350_ = v___x_5346_;
v_isShared_5351_ = v_isSharedCheck_5355_;
goto v_resetjp_5349_;
}
else
{
lean_inc(v_a_5348_);
lean_inc(v_a_5347_);
lean_dec(v___x_5346_);
v___x_5350_ = lean_box(0);
v_isShared_5351_ = v_isSharedCheck_5355_;
goto v_resetjp_5349_;
}
v_resetjp_5349_:
{
lean_object* v___x_5353_; 
if (v_isShared_5351_ == 0)
{
v___x_5353_ = v___x_5350_;
goto v_reusejp_5352_;
}
else
{
lean_object* v_reuseFailAlloc_5354_; 
v_reuseFailAlloc_5354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5354_, 0, v_a_5347_);
lean_ctor_set(v_reuseFailAlloc_5354_, 1, v_a_5348_);
v___x_5353_ = v_reuseFailAlloc_5354_;
goto v_reusejp_5352_;
}
v_reusejp_5352_:
{
return v___x_5353_;
}
}
}
else
{
lean_object* v_a_5356_; lean_object* v_a_5357_; lean_object* v___x_5359_; uint8_t v_isShared_5360_; uint8_t v_isSharedCheck_5364_; 
v_a_5356_ = lean_ctor_get(v___x_5346_, 0);
v_a_5357_ = lean_ctor_get(v___x_5346_, 1);
v_isSharedCheck_5364_ = !lean_is_exclusive(v___x_5346_);
if (v_isSharedCheck_5364_ == 0)
{
v___x_5359_ = v___x_5346_;
v_isShared_5360_ = v_isSharedCheck_5364_;
goto v_resetjp_5358_;
}
else
{
lean_inc(v_a_5357_);
lean_inc(v_a_5356_);
lean_dec(v___x_5346_);
v___x_5359_ = lean_box(0);
v_isShared_5360_ = v_isSharedCheck_5364_;
goto v_resetjp_5358_;
}
v_resetjp_5358_:
{
lean_object* v___x_5362_; 
if (v_isShared_5360_ == 0)
{
v___x_5362_ = v___x_5359_;
goto v_reusejp_5361_;
}
else
{
lean_object* v_reuseFailAlloc_5363_; 
v_reuseFailAlloc_5363_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5363_, 0, v_a_5356_);
lean_ctor_set(v_reuseFailAlloc_5363_, 1, v_a_5357_);
v___x_5362_ = v_reuseFailAlloc_5363_;
goto v_reusejp_5361_;
}
v_reusejp_5361_:
{
return v___x_5362_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___redArg___boxed(lean_object* v_f_5365_, lean_object* v_formatterName_5366_, lean_object* v_sepArray_5367_, lean_object* v_a_5368_, lean_object* v_a_5369_){
_start:
{
lean_object* v_res_5370_; 
v_res_5370_ = l_Lean_Fmt_fmtSepArrayWith___redArg(v_f_5365_, v_formatterName_5366_, v_sepArray_5367_, v_a_5368_, v_a_5369_);
lean_dec_ref(v_a_5368_);
return v_res_5370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith(lean_object* v_sep_5371_, lean_object* v_f_5372_, lean_object* v_formatterName_5373_, lean_object* v_sepArray_5374_, lean_object* v_a_5375_, lean_object* v_a_5376_){
_start:
{
lean_object* v___x_5377_; 
v___x_5377_ = l_Lean_Fmt_fmtSepArrayWith___redArg(v_f_5372_, v_formatterName_5373_, v_sepArray_5374_, v_a_5375_, v_a_5376_);
return v___x_5377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___boxed(lean_object* v_sep_5378_, lean_object* v_f_5379_, lean_object* v_formatterName_5380_, lean_object* v_sepArray_5381_, lean_object* v_a_5382_, lean_object* v_a_5383_){
_start:
{
lean_object* v_res_5384_; 
v_res_5384_ = l_Lean_Fmt_fmtSepArrayWith(v_sep_5378_, v_f_5379_, v_formatterName_5380_, v_sepArray_5381_, v_a_5382_, v_a_5383_);
lean_dec_ref(v_a_5382_);
lean_dec_ref(v_sep_5378_);
return v_res_5384_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0(lean_object* v_f_5385_, lean_object* v_formatterName_5386_, lean_object* v_as_5387_, size_t v_sz_5388_, size_t v_i_5389_, lean_object* v_bs_5390_, lean_object* v___y_5391_, lean_object* v___y_5392_){
_start:
{
lean_object* v___x_5393_; 
v___x_5393_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5385_, v_formatterName_5386_, v_sz_5388_, v_i_5389_, v_bs_5390_, v___y_5391_, v___y_5392_);
return v___x_5393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___boxed(lean_object* v_f_5394_, lean_object* v_formatterName_5395_, lean_object* v_as_5396_, lean_object* v_sz_5397_, lean_object* v_i_5398_, lean_object* v_bs_5399_, lean_object* v___y_5400_, lean_object* v___y_5401_){
_start:
{
size_t v_sz_boxed_5402_; size_t v_i_boxed_5403_; lean_object* v_res_5404_; 
v_sz_boxed_5402_ = lean_unbox_usize(v_sz_5397_);
lean_dec(v_sz_5397_);
v_i_boxed_5403_ = lean_unbox_usize(v_i_5398_);
lean_dec(v_i_5398_);
v_res_5404_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0(v_f_5394_, v_formatterName_5395_, v_as_5396_, v_sz_boxed_5402_, v_i_boxed_5403_, v_bs_5399_, v___y_5400_, v___y_5401_);
lean_dec_ref(v___y_5400_);
lean_dec_ref(v_as_5396_);
return v_res_5404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object* v_sepArray_5405_, lean_object* v_a_5406_, lean_object* v_a_5407_){
_start:
{
size_t v_sz_5408_; size_t v___x_5409_; lean_object* v___x_5410_; 
v_sz_5408_ = lean_array_size(v_sepArray_5405_);
v___x_5409_ = ((size_t)0ULL);
v___x_5410_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5408_, v___x_5409_, v_sepArray_5405_, v_a_5406_, v_a_5407_);
if (lean_obj_tag(v___x_5410_) == 0)
{
lean_object* v_a_5411_; lean_object* v_a_5412_; lean_object* v___x_5414_; uint8_t v_isShared_5415_; uint8_t v_isSharedCheck_5419_; 
v_a_5411_ = lean_ctor_get(v___x_5410_, 0);
v_a_5412_ = lean_ctor_get(v___x_5410_, 1);
v_isSharedCheck_5419_ = !lean_is_exclusive(v___x_5410_);
if (v_isSharedCheck_5419_ == 0)
{
v___x_5414_ = v___x_5410_;
v_isShared_5415_ = v_isSharedCheck_5419_;
goto v_resetjp_5413_;
}
else
{
lean_inc(v_a_5412_);
lean_inc(v_a_5411_);
lean_dec(v___x_5410_);
v___x_5414_ = lean_box(0);
v_isShared_5415_ = v_isSharedCheck_5419_;
goto v_resetjp_5413_;
}
v_resetjp_5413_:
{
lean_object* v___x_5417_; 
if (v_isShared_5415_ == 0)
{
v___x_5417_ = v___x_5414_;
goto v_reusejp_5416_;
}
else
{
lean_object* v_reuseFailAlloc_5418_; 
v_reuseFailAlloc_5418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5418_, 0, v_a_5411_);
lean_ctor_set(v_reuseFailAlloc_5418_, 1, v_a_5412_);
v___x_5417_ = v_reuseFailAlloc_5418_;
goto v_reusejp_5416_;
}
v_reusejp_5416_:
{
return v___x_5417_;
}
}
}
else
{
lean_object* v_a_5420_; lean_object* v_a_5421_; lean_object* v___x_5423_; uint8_t v_isShared_5424_; uint8_t v_isSharedCheck_5428_; 
v_a_5420_ = lean_ctor_get(v___x_5410_, 0);
v_a_5421_ = lean_ctor_get(v___x_5410_, 1);
v_isSharedCheck_5428_ = !lean_is_exclusive(v___x_5410_);
if (v_isSharedCheck_5428_ == 0)
{
v___x_5423_ = v___x_5410_;
v_isShared_5424_ = v_isSharedCheck_5428_;
goto v_resetjp_5422_;
}
else
{
lean_inc(v_a_5421_);
lean_inc(v_a_5420_);
lean_dec(v___x_5410_);
v___x_5423_ = lean_box(0);
v_isShared_5424_ = v_isSharedCheck_5428_;
goto v_resetjp_5422_;
}
v_resetjp_5422_:
{
lean_object* v___x_5426_; 
if (v_isShared_5424_ == 0)
{
v___x_5426_ = v___x_5423_;
goto v_reusejp_5425_;
}
else
{
lean_object* v_reuseFailAlloc_5427_; 
v_reuseFailAlloc_5427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5427_, 0, v_a_5420_);
lean_ctor_set(v_reuseFailAlloc_5427_, 1, v_a_5421_);
v___x_5426_ = v_reuseFailAlloc_5427_;
goto v_reusejp_5425_;
}
v_reusejp_5425_:
{
return v___x_5426_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___redArg___boxed(lean_object* v_sepArray_5429_, lean_object* v_a_5430_, lean_object* v_a_5431_){
_start:
{
lean_object* v_res_5432_; 
v_res_5432_ = l_Lean_Fmt_fmtTSepArray___redArg(v_sepArray_5429_, v_a_5430_, v_a_5431_);
lean_dec_ref(v_a_5430_);
return v_res_5432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray(lean_object* v_ks_5433_, lean_object* v_sep_5434_, lean_object* v_sepArray_5435_, lean_object* v_a_5436_, lean_object* v_a_5437_){
_start:
{
lean_object* v___x_5438_; 
v___x_5438_ = l_Lean_Fmt_fmtTSepArray___redArg(v_sepArray_5435_, v_a_5436_, v_a_5437_);
return v___x_5438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___boxed(lean_object* v_ks_5439_, lean_object* v_sep_5440_, lean_object* v_sepArray_5441_, lean_object* v_a_5442_, lean_object* v_a_5443_){
_start:
{
lean_object* v_res_5444_; 
v_res_5444_ = l_Lean_Fmt_fmtTSepArray(v_ks_5439_, v_sep_5440_, v_sepArray_5441_, v_a_5442_, v_a_5443_);
lean_dec_ref(v_a_5442_);
lean_dec_ref(v_sep_5440_);
lean_dec(v_ks_5439_);
return v_res_5444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg(lean_object* v_f_5445_, lean_object* v_formatterName_5446_, lean_object* v_sepArray_5447_, lean_object* v_a_5448_, lean_object* v_a_5449_){
_start:
{
size_t v_sz_5450_; size_t v___x_5451_; lean_object* v___x_5452_; 
v_sz_5450_ = lean_array_size(v_sepArray_5447_);
v___x_5451_ = ((size_t)0ULL);
v___x_5452_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5445_, v_formatterName_5446_, v_sz_5450_, v___x_5451_, v_sepArray_5447_, v_a_5448_, v_a_5449_);
if (lean_obj_tag(v___x_5452_) == 0)
{
lean_object* v_a_5453_; lean_object* v_a_5454_; lean_object* v___x_5456_; uint8_t v_isShared_5457_; uint8_t v_isSharedCheck_5461_; 
v_a_5453_ = lean_ctor_get(v___x_5452_, 0);
v_a_5454_ = lean_ctor_get(v___x_5452_, 1);
v_isSharedCheck_5461_ = !lean_is_exclusive(v___x_5452_);
if (v_isSharedCheck_5461_ == 0)
{
v___x_5456_ = v___x_5452_;
v_isShared_5457_ = v_isSharedCheck_5461_;
goto v_resetjp_5455_;
}
else
{
lean_inc(v_a_5454_);
lean_inc(v_a_5453_);
lean_dec(v___x_5452_);
v___x_5456_ = lean_box(0);
v_isShared_5457_ = v_isSharedCheck_5461_;
goto v_resetjp_5455_;
}
v_resetjp_5455_:
{
lean_object* v___x_5459_; 
if (v_isShared_5457_ == 0)
{
v___x_5459_ = v___x_5456_;
goto v_reusejp_5458_;
}
else
{
lean_object* v_reuseFailAlloc_5460_; 
v_reuseFailAlloc_5460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5460_, 0, v_a_5453_);
lean_ctor_set(v_reuseFailAlloc_5460_, 1, v_a_5454_);
v___x_5459_ = v_reuseFailAlloc_5460_;
goto v_reusejp_5458_;
}
v_reusejp_5458_:
{
return v___x_5459_;
}
}
}
else
{
lean_object* v_a_5462_; lean_object* v_a_5463_; lean_object* v___x_5465_; uint8_t v_isShared_5466_; uint8_t v_isSharedCheck_5470_; 
v_a_5462_ = lean_ctor_get(v___x_5452_, 0);
v_a_5463_ = lean_ctor_get(v___x_5452_, 1);
v_isSharedCheck_5470_ = !lean_is_exclusive(v___x_5452_);
if (v_isSharedCheck_5470_ == 0)
{
v___x_5465_ = v___x_5452_;
v_isShared_5466_ = v_isSharedCheck_5470_;
goto v_resetjp_5464_;
}
else
{
lean_inc(v_a_5463_);
lean_inc(v_a_5462_);
lean_dec(v___x_5452_);
v___x_5465_ = lean_box(0);
v_isShared_5466_ = v_isSharedCheck_5470_;
goto v_resetjp_5464_;
}
v_resetjp_5464_:
{
lean_object* v___x_5468_; 
if (v_isShared_5466_ == 0)
{
v___x_5468_ = v___x_5465_;
goto v_reusejp_5467_;
}
else
{
lean_object* v_reuseFailAlloc_5469_; 
v_reuseFailAlloc_5469_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5469_, 0, v_a_5462_);
lean_ctor_set(v_reuseFailAlloc_5469_, 1, v_a_5463_);
v___x_5468_ = v_reuseFailAlloc_5469_;
goto v_reusejp_5467_;
}
v_reusejp_5467_:
{
return v___x_5468_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg___boxed(lean_object* v_f_5471_, lean_object* v_formatterName_5472_, lean_object* v_sepArray_5473_, lean_object* v_a_5474_, lean_object* v_a_5475_){
_start:
{
lean_object* v_res_5476_; 
v_res_5476_ = l_Lean_Fmt_fmtTSepArrayWith___redArg(v_f_5471_, v_formatterName_5472_, v_sepArray_5473_, v_a_5474_, v_a_5475_);
lean_dec_ref(v_a_5474_);
return v_res_5476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith(lean_object* v_ks_5477_, lean_object* v_sep_5478_, lean_object* v_f_5479_, lean_object* v_formatterName_5480_, lean_object* v_sepArray_5481_, lean_object* v_a_5482_, lean_object* v_a_5483_){
_start:
{
lean_object* v___x_5484_; 
v___x_5484_ = l_Lean_Fmt_fmtTSepArrayWith___redArg(v_f_5479_, v_formatterName_5480_, v_sepArray_5481_, v_a_5482_, v_a_5483_);
return v___x_5484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___boxed(lean_object* v_ks_5485_, lean_object* v_sep_5486_, lean_object* v_f_5487_, lean_object* v_formatterName_5488_, lean_object* v_sepArray_5489_, lean_object* v_a_5490_, lean_object* v_a_5491_){
_start:
{
lean_object* v_res_5492_; 
v_res_5492_ = l_Lean_Fmt_fmtTSepArrayWith(v_ks_5485_, v_sep_5486_, v_f_5487_, v_formatterName_5488_, v_sepArray_5489_, v_a_5490_, v_a_5491_);
lean_dec_ref(v_a_5490_);
lean_dec_ref(v_sep_5486_);
lean_dec(v_ks_5485_);
return v_res_5492_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(uint8_t v___x_5493_, lean_object* v___x_5494_, lean_object* v___x_5495_, lean_object* v___x_5496_, lean_object* v_a_5497_, lean_object* v_b_5498_){
_start:
{
lean_object* v___x_5499_; uint8_t v_decide_5500_; 
v___x_5499_ = lean_nat_sub(v___x_5494_, v___x_5495_);
v_decide_5500_ = lean_nat_dec_eq(v_a_5497_, v___x_5499_);
lean_dec(v___x_5499_);
if (v_decide_5500_ == 0)
{
uint32_t v___x_5501_; lean_object* v___x_5502_; uint32_t v___x_5503_; uint8_t v___x_5504_; 
v___x_5501_ = 10;
v___x_5502_ = lean_nat_add(v___x_5495_, v_a_5497_);
v___x_5503_ = lean_string_utf8_get_fast(v___x_5496_, v___x_5502_);
v___x_5504_ = lean_uint32_dec_eq(v___x_5503_, v___x_5501_);
if (v___x_5504_ == 0)
{
lean_object* v___x_5505_; lean_object* v___x_5506_; 
lean_dec(v_a_5497_);
v___x_5505_ = lean_string_utf8_next_fast(v___x_5496_, v___x_5502_);
lean_dec(v___x_5502_);
v___x_5506_ = lean_nat_sub(v___x_5505_, v___x_5495_);
v_a_5497_ = v___x_5506_;
goto _start;
}
else
{
lean_object* v___x_5508_; lean_object* v___x_5509_; lean_object* v___x_5510_; 
v___x_5508_ = lean_string_utf8_next_fast(v___x_5496_, v___x_5502_);
v___x_5509_ = lean_nat_sub(v___x_5508_, v___x_5502_);
lean_dec(v___x_5502_);
v___x_5510_ = lean_nat_add(v_a_5497_, v___x_5509_);
lean_dec(v___x_5509_);
lean_dec(v_a_5497_);
if (v___x_5493_ == 0)
{
v_a_5497_ = v___x_5510_;
goto _start;
}
else
{
lean_object* v___x_5512_; lean_object* v___x_5513_; 
v___x_5512_ = lean_unsigned_to_nat(1u);
v___x_5513_ = lean_nat_add(v_b_5498_, v___x_5512_);
lean_dec(v_b_5498_);
v_a_5497_ = v___x_5510_;
v_b_5498_ = v___x_5513_;
goto _start;
}
}
}
else
{
lean_dec(v_a_5497_);
return v_b_5498_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg___boxed(lean_object* v___x_5515_, lean_object* v___x_5516_, lean_object* v___x_5517_, lean_object* v___x_5518_, lean_object* v_a_5519_, lean_object* v_b_5520_){
_start:
{
uint8_t v___x_2013__boxed_5521_; lean_object* v_res_5522_; 
v___x_2013__boxed_5521_ = lean_unbox(v___x_5515_);
v_res_5522_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_2013__boxed_5521_, v___x_5516_, v___x_5517_, v___x_5518_, v_a_5519_, v_b_5520_);
lean_dec_ref(v___x_5518_);
lean_dec(v___x_5517_);
lean_dec(v___x_5516_);
return v_res_5522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0(lean_object* v_maxNewlines_5525_, lean_object* v_minNewlines_5526_, lean_object* v_leadingTk_5527_, lean_object* v_leading_5528_, lean_object* v___y_5529_, lean_object* v___y_5530_){
_start:
{
lean_object* v___y_5538_; lean_object* v___y_5549_; lean_object* v_str_5551_; lean_object* v_startPos_5552_; lean_object* v_stopPos_5553_; uint8_t v___x_5554_; 
v_str_5551_ = lean_ctor_get(v_leading_5528_, 0);
v_startPos_5552_ = lean_ctor_get(v_leading_5528_, 1);
v_stopPos_5553_ = lean_ctor_get(v_leading_5528_, 2);
v___x_5554_ = lean_string_is_valid_pos(v_str_5551_, v_startPos_5552_);
if (v___x_5554_ == 0)
{
lean_dec(v_minNewlines_5526_);
lean_dec(v_maxNewlines_5525_);
goto v___jp_5531_;
}
else
{
uint8_t v___x_5555_; 
v___x_5555_ = lean_string_is_valid_pos(v_str_5551_, v_stopPos_5553_);
if (v___x_5555_ == 0)
{
lean_dec(v_minNewlines_5526_);
lean_dec(v_maxNewlines_5525_);
goto v___jp_5531_;
}
else
{
uint8_t v___x_5556_; 
v___x_5556_ = lean_nat_dec_le(v_startPos_5552_, v_stopPos_5553_);
if (v___x_5556_ == 0)
{
lean_dec(v_minNewlines_5526_);
lean_dec(v_maxNewlines_5525_);
goto v___jp_5531_;
}
else
{
lean_object* v_searcher_5557_; lean_object* v_numNewlines_5558_; uint8_t v___x_5559_; 
lean_dec(v_leadingTk_5527_);
v_searcher_5557_ = lean_unsigned_to_nat(0u);
v_numNewlines_5558_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5556_, v_stopPos_5553_, v_startPos_5552_, v_str_5551_, v_searcher_5557_, v_searcher_5557_);
v___x_5559_ = lean_nat_dec_le(v_numNewlines_5558_, v_minNewlines_5526_);
if (v___x_5559_ == 0)
{
lean_dec(v_minNewlines_5526_);
v___y_5549_ = v_numNewlines_5558_;
goto v___jp_5548_;
}
else
{
lean_dec(v_numNewlines_5558_);
v___y_5549_ = v_minNewlines_5526_;
goto v___jp_5548_;
}
}
}
}
v___jp_5531_:
{
lean_object* v___x_5532_; lean_object* v___x_5533_; lean_object* v___x_5534_; lean_object* v___x_5535_; lean_object* v___x_5536_; 
v___x_5532_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_5533_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_5534_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5534_, 0, v_leadingTk_5527_);
lean_ctor_set(v___x_5534_, 1, v___x_5532_);
lean_ctor_set(v___x_5534_, 2, v___x_5533_);
v___x_5535_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5535_, 0, v___x_5534_);
v___x_5536_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5536_, 0, v___x_5535_);
lean_ctor_set(v___x_5536_, 1, v___y_5530_);
return v___x_5536_;
}
v___jp_5537_:
{
lean_object* v___x_5539_; lean_object* v_nls_5540_; lean_object* v___x_5541_; lean_object* v___x_5542_; lean_object* v___x_5543_; lean_object* v___x_5544_; lean_object* v___x_5545_; lean_object* v___x_5546_; lean_object* v___x_5547_; 
v___x_5539_ = l_Lean_Fmt_TaggedDoc_hardNl;
v_nls_5540_ = lean_mk_array(v___y_5538_, v___x_5539_);
v___x_5541_ = l_Lean_Fmt_TaggedDoc_join(v_nls_5540_);
v___x_5542_ = lean_box(0);
v___x_5543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5543_, 0, v___x_5541_);
lean_ctor_set(v___x_5543_, 1, v___x_5542_);
v___x_5544_ = lean_unsigned_to_nat(1u);
v___x_5545_ = lean_mk_empty_array_with_capacity(v___x_5544_);
v___x_5546_ = lean_array_push(v___x_5545_, v___x_5543_);
v___x_5547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5547_, 0, v___x_5546_);
lean_ctor_set(v___x_5547_, 1, v___y_5530_);
return v___x_5547_;
}
v___jp_5548_:
{
uint8_t v___x_5550_; 
v___x_5550_ = lean_nat_dec_le(v___y_5549_, v_maxNewlines_5525_);
if (v___x_5550_ == 0)
{
lean_dec(v___y_5549_);
v___y_5538_ = v_maxNewlines_5525_;
goto v___jp_5537_;
}
else
{
lean_dec(v_maxNewlines_5525_);
v___y_5538_ = v___y_5549_;
goto v___jp_5537_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___boxed(lean_object* v_maxNewlines_5560_, lean_object* v_minNewlines_5561_, lean_object* v_leadingTk_5562_, lean_object* v_leading_5563_, lean_object* v___y_5564_, lean_object* v___y_5565_){
_start:
{
lean_object* v_res_5566_; 
v_res_5566_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0(v_maxNewlines_5560_, v_minNewlines_5561_, v_leadingTk_5562_, v_leading_5563_, v___y_5564_, v___y_5565_);
lean_dec_ref(v___y_5564_);
lean_dec_ref(v_leading_5563_);
return v_res_5566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines(lean_object* v_stx_5567_, lean_object* v_minNewlines_5568_, lean_object* v_maxNewlines_5569_, lean_object* v_a_5570_, lean_object* v_a_5571_){
_start:
{
lean_object* v___f_5572_; lean_object* v___x_5573_; 
v___f_5572_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___boxed), 6, 2);
lean_closure_set(v___f_5572_, 0, v_maxNewlines_5569_);
lean_closure_set(v___f_5572_, 1, v_minNewlines_5568_);
v___x_5573_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_5567_, v___f_5572_, v_a_5570_, v_a_5571_);
return v___x_5573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___boxed(lean_object* v_stx_5574_, lean_object* v_minNewlines_5575_, lean_object* v_maxNewlines_5576_, lean_object* v_a_5577_, lean_object* v_a_5578_){
_start:
{
lean_object* v_res_5579_; 
v_res_5579_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlines(v_stx_5574_, v_minNewlines_5575_, v_maxNewlines_5576_, v_a_5577_, v_a_5578_);
lean_dec_ref(v_a_5577_);
return v_res_5579_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0(uint8_t v___x_5580_, lean_object* v___x_5581_, lean_object* v___x_5582_, lean_object* v___x_5583_, lean_object* v___x_5584_, lean_object* v_inst_5585_, lean_object* v_R_5586_, lean_object* v_a_5587_, lean_object* v_b_5588_, lean_object* v_c_5589_){
_start:
{
lean_object* v___x_5590_; 
v___x_5590_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5580_, v___x_5581_, v___x_5582_, v___x_5584_, v_a_5587_, v_b_5588_);
return v___x_5590_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___boxed(lean_object* v___x_5591_, lean_object* v___x_5592_, lean_object* v___x_5593_, lean_object* v___x_5594_, lean_object* v___x_5595_, lean_object* v_inst_5596_, lean_object* v_R_5597_, lean_object* v_a_5598_, lean_object* v_b_5599_, lean_object* v_c_5600_){
_start:
{
uint8_t v___x_2122__boxed_5601_; lean_object* v_res_5602_; 
v___x_2122__boxed_5601_ = lean_unbox(v___x_5591_);
v_res_5602_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0(v___x_2122__boxed_5601_, v___x_5592_, v___x_5593_, v___x_5594_, v___x_5595_, v_inst_5596_, v_R_5597_, v_a_5598_, v_b_5599_, v_c_5600_);
lean_dec_ref(v___x_5595_);
lean_dec_ref(v___x_5594_);
lean_dec(v___x_5593_);
lean_dec(v___x_5592_);
return v_res_5602_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0(lean_object* v_maxNewlines_5603_, lean_object* v_minNewlines_5604_, lean_object* v_trailingTk_5605_, lean_object* v_trailing_5606_, lean_object* v___y_5607_, lean_object* v___y_5608_){
_start:
{
lean_object* v___y_5616_; lean_object* v___y_5627_; lean_object* v_str_5629_; lean_object* v_startPos_5630_; lean_object* v_stopPos_5631_; uint8_t v___x_5632_; 
v_str_5629_ = lean_ctor_get(v_trailing_5606_, 0);
v_startPos_5630_ = lean_ctor_get(v_trailing_5606_, 1);
v_stopPos_5631_ = lean_ctor_get(v_trailing_5606_, 2);
v___x_5632_ = lean_string_is_valid_pos(v_str_5629_, v_startPos_5630_);
if (v___x_5632_ == 0)
{
lean_dec(v_minNewlines_5604_);
lean_dec(v_maxNewlines_5603_);
goto v___jp_5609_;
}
else
{
uint8_t v___x_5633_; 
v___x_5633_ = lean_string_is_valid_pos(v_str_5629_, v_stopPos_5631_);
if (v___x_5633_ == 0)
{
lean_dec(v_minNewlines_5604_);
lean_dec(v_maxNewlines_5603_);
goto v___jp_5609_;
}
else
{
uint8_t v___x_5634_; 
v___x_5634_ = lean_nat_dec_le(v_startPos_5630_, v_stopPos_5631_);
if (v___x_5634_ == 0)
{
lean_dec(v_minNewlines_5604_);
lean_dec(v_maxNewlines_5603_);
goto v___jp_5609_;
}
else
{
lean_object* v_searcher_5635_; lean_object* v_numNewlines_5636_; uint8_t v___x_5637_; 
lean_dec(v_trailingTk_5605_);
v_searcher_5635_ = lean_unsigned_to_nat(0u);
v_numNewlines_5636_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5634_, v_stopPos_5631_, v_startPos_5630_, v_str_5629_, v_searcher_5635_, v_searcher_5635_);
v___x_5637_ = lean_nat_dec_le(v_numNewlines_5636_, v_minNewlines_5604_);
if (v___x_5637_ == 0)
{
lean_dec(v_minNewlines_5604_);
v___y_5627_ = v_numNewlines_5636_;
goto v___jp_5626_;
}
else
{
lean_dec(v_numNewlines_5636_);
v___y_5627_ = v_minNewlines_5604_;
goto v___jp_5626_;
}
}
}
}
v___jp_5609_:
{
lean_object* v___x_5610_; lean_object* v___x_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; lean_object* v___x_5614_; 
v___x_5610_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_5611_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_5612_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5612_, 0, v_trailingTk_5605_);
lean_ctor_set(v___x_5612_, 1, v___x_5610_);
lean_ctor_set(v___x_5612_, 2, v___x_5611_);
v___x_5613_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5613_, 0, v___x_5612_);
v___x_5614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5614_, 0, v___x_5613_);
lean_ctor_set(v___x_5614_, 1, v___y_5608_);
return v___x_5614_;
}
v___jp_5615_:
{
lean_object* v___x_5617_; lean_object* v_nls_5618_; lean_object* v___x_5619_; lean_object* v___x_5620_; lean_object* v___x_5621_; lean_object* v___x_5622_; lean_object* v___x_5623_; lean_object* v___x_5624_; lean_object* v___x_5625_; 
v___x_5617_ = l_Lean_Fmt_TaggedDoc_hardNl;
v_nls_5618_ = lean_mk_array(v___y_5616_, v___x_5617_);
v___x_5619_ = l_Lean_Fmt_TaggedDoc_join(v_nls_5618_);
v___x_5620_ = lean_box(0);
v___x_5621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5621_, 0, v___x_5619_);
lean_ctor_set(v___x_5621_, 1, v___x_5620_);
v___x_5622_ = lean_unsigned_to_nat(1u);
v___x_5623_ = lean_mk_empty_array_with_capacity(v___x_5622_);
v___x_5624_ = lean_array_push(v___x_5623_, v___x_5621_);
v___x_5625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5625_, 0, v___x_5624_);
lean_ctor_set(v___x_5625_, 1, v___y_5608_);
return v___x_5625_;
}
v___jp_5626_:
{
uint8_t v___x_5628_; 
v___x_5628_ = lean_nat_dec_le(v___y_5627_, v_maxNewlines_5603_);
if (v___x_5628_ == 0)
{
lean_dec(v___y_5627_);
v___y_5616_ = v_maxNewlines_5603_;
goto v___jp_5615_;
}
else
{
lean_dec(v_maxNewlines_5603_);
v___y_5616_ = v___y_5627_;
goto v___jp_5615_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0___boxed(lean_object* v_maxNewlines_5638_, lean_object* v_minNewlines_5639_, lean_object* v_trailingTk_5640_, lean_object* v_trailing_5641_, lean_object* v___y_5642_, lean_object* v___y_5643_){
_start:
{
lean_object* v_res_5644_; 
v_res_5644_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0(v_maxNewlines_5638_, v_minNewlines_5639_, v_trailingTk_5640_, v_trailing_5641_, v___y_5642_, v___y_5643_);
lean_dec_ref(v___y_5642_);
lean_dec_ref(v_trailing_5641_);
return v_res_5644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines(lean_object* v_stx_5645_, lean_object* v_minNewlines_5646_, lean_object* v_maxNewlines_5647_, lean_object* v_a_5648_, lean_object* v_a_5649_){
_start:
{
lean_object* v___f_5650_; lean_object* v___x_5651_; 
v___f_5650_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0___boxed), 6, 2);
lean_closure_set(v___f_5650_, 0, v_maxNewlines_5647_);
lean_closure_set(v___f_5650_, 1, v_minNewlines_5646_);
v___x_5651_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_5645_, v___f_5650_, v_a_5648_, v_a_5649_);
return v___x_5651_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___boxed(lean_object* v_stx_5652_, lean_object* v_minNewlines_5653_, lean_object* v_maxNewlines_5654_, lean_object* v_a_5655_, lean_object* v_a_5656_){
_start:
{
lean_object* v_res_5657_; 
v_res_5657_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines(v_stx_5652_, v_minNewlines_5653_, v_maxNewlines_5654_, v_a_5655_, v_a_5656_);
lean_dec_ref(v_a_5655_);
return v_res_5657_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(lean_object* v_b_5658_, lean_object* v_a_5659_, lean_object* v_trailingDoc_5660_, lean_object* v___y_5661_, lean_object* v___y_5662_){
_start:
{
lean_object* v___y_5664_; uint8_t v___x_5668_; 
v___x_5668_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_5659_);
if (v___x_5668_ == 0)
{
uint8_t v___x_5669_; 
v___x_5669_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_trailingDoc_5660_);
if (v___x_5669_ == 0)
{
lean_object* v_doc_5670_; lean_object* v_doc_5671_; uint8_t v___x_5672_; 
v_doc_5670_ = lean_ctor_get(v_a_5659_, 0);
lean_inc(v_doc_5670_);
lean_dec_ref(v_a_5659_);
v_doc_5671_ = lean_ctor_get(v_trailingDoc_5660_, 0);
lean_inc(v_doc_5671_);
lean_dec_ref(v_trailingDoc_5660_);
v___x_5672_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_5670_);
if (v___x_5672_ == 0)
{
uint8_t v___x_5673_; 
v___x_5673_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_5671_);
if (v___x_5673_ == 0)
{
lean_object* v___x_5674_; lean_object* v___x_5675_; 
v___x_5674_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_5670_, v_doc_5671_);
v___x_5675_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_5674_);
v___y_5664_ = v___x_5675_;
goto v___jp_5663_;
}
else
{
lean_object* v___x_5676_; 
lean_dec(v_doc_5671_);
v___x_5676_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_5670_);
v___y_5664_ = v___x_5676_;
goto v___jp_5663_;
}
}
else
{
lean_object* v___x_5677_; 
lean_dec(v_doc_5670_);
v___x_5677_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_5671_);
v___y_5664_ = v___x_5677_;
goto v___jp_5663_;
}
}
else
{
lean_dec_ref(v_trailingDoc_5660_);
v___y_5664_ = v_a_5659_;
goto v___jp_5663_;
}
}
else
{
lean_dec_ref(v_a_5659_);
v___y_5664_ = v_trailingDoc_5660_;
goto v___jp_5663_;
}
v___jp_5663_:
{
lean_object* v___x_5665_; lean_object* v___x_5666_; lean_object* v___x_5667_; 
v___x_5665_ = lean_array_push(v_b_5658_, v___y_5664_);
v___x_5666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5666_, 0, v___x_5665_);
v___x_5667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5667_, 0, v___x_5666_);
lean_ctor_set(v___x_5667_, 1, v___y_5662_);
return v___x_5667_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0___boxed(lean_object* v_b_5678_, lean_object* v_a_5679_, lean_object* v_trailingDoc_5680_, lean_object* v___y_5681_, lean_object* v___y_5682_){
_start:
{
lean_object* v_res_5683_; 
v_res_5683_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5678_, v_a_5679_, v_trailingDoc_5680_, v___y_5681_, v___y_5682_);
lean_dec_ref(v___y_5681_);
return v_res_5683_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(lean_object* v_upperBound_5684_, lean_object* v_stxs_5685_, lean_object* v___x_5686_, lean_object* v_a_5687_, lean_object* v_b_5688_, lean_object* v___y_5689_, lean_object* v___y_5690_){
_start:
{
uint8_t v___x_5691_; 
v___x_5691_ = lean_nat_dec_lt(v_a_5687_, v_upperBound_5684_);
if (v___x_5691_ == 0)
{
lean_object* v___x_5692_; 
lean_dec(v_a_5687_);
v___x_5692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5692_, 0, v_b_5688_);
lean_ctor_set(v___x_5692_, 1, v___y_5690_);
return v___x_5692_;
}
else
{
lean_object* v___x_5693_; lean_object* v___x_5694_; 
v___x_5693_ = lean_array_fget_borrowed(v_stxs_5685_, v_a_5687_);
lean_inc(v___x_5693_);
v___x_5694_ = l_Lean_Fmt_fmt(v___x_5693_, v___y_5689_, v___y_5690_);
if (lean_obj_tag(v___x_5694_) == 0)
{
lean_object* v_a_5695_; lean_object* v_a_5696_; lean_object* v___x_5697_; lean_object* v___y_5699_; lean_object* v___x_5724_; uint8_t v___x_5725_; 
v_a_5695_ = lean_ctor_get(v___x_5694_, 0);
lean_inc(v_a_5695_);
v_a_5696_ = lean_ctor_get(v___x_5694_, 1);
lean_inc(v_a_5696_);
lean_dec_ref_known(v___x_5694_, 2);
v___x_5697_ = lean_unsigned_to_nat(1u);
v___x_5724_ = lean_nat_sub(v___x_5686_, v___x_5697_);
v___x_5725_ = lean_nat_dec_lt(v_a_5687_, v___x_5724_);
lean_dec(v___x_5724_);
if (v___x_5725_ == 0)
{
lean_object* v___x_5726_; lean_object* v___x_5727_; 
v___x_5726_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5727_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5688_, v_a_5695_, v___x_5726_, v___y_5689_, v_a_5696_);
v___y_5699_ = v___x_5727_;
goto v___jp_5698_;
}
else
{
lean_object* v___x_5728_; lean_object* v___x_5729_; 
v___x_5728_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_5693_);
v___x_5729_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines(v___x_5693_, v___x_5697_, v___x_5728_, v___y_5689_, v_a_5696_);
if (lean_obj_tag(v___x_5729_) == 0)
{
lean_object* v_a_5730_; lean_object* v_a_5731_; lean_object* v___x_5732_; 
v_a_5730_ = lean_ctor_get(v___x_5729_, 0);
lean_inc(v_a_5730_);
v_a_5731_ = lean_ctor_get(v___x_5729_, 1);
lean_inc(v_a_5731_);
lean_dec_ref_known(v___x_5729_, 2);
v___x_5732_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5688_, v_a_5695_, v_a_5730_, v___y_5689_, v_a_5731_);
v___y_5699_ = v___x_5732_;
goto v___jp_5698_;
}
else
{
lean_object* v_a_5733_; lean_object* v_a_5734_; lean_object* v___x_5736_; uint8_t v_isShared_5737_; uint8_t v_isSharedCheck_5741_; 
lean_dec(v_a_5695_);
lean_dec_ref(v_b_5688_);
lean_dec(v_a_5687_);
v_a_5733_ = lean_ctor_get(v___x_5729_, 0);
v_a_5734_ = lean_ctor_get(v___x_5729_, 1);
v_isSharedCheck_5741_ = !lean_is_exclusive(v___x_5729_);
if (v_isSharedCheck_5741_ == 0)
{
v___x_5736_ = v___x_5729_;
v_isShared_5737_ = v_isSharedCheck_5741_;
goto v_resetjp_5735_;
}
else
{
lean_inc(v_a_5734_);
lean_inc(v_a_5733_);
lean_dec(v___x_5729_);
v___x_5736_ = lean_box(0);
v_isShared_5737_ = v_isSharedCheck_5741_;
goto v_resetjp_5735_;
}
v_resetjp_5735_:
{
lean_object* v___x_5739_; 
if (v_isShared_5737_ == 0)
{
v___x_5739_ = v___x_5736_;
goto v_reusejp_5738_;
}
else
{
lean_object* v_reuseFailAlloc_5740_; 
v_reuseFailAlloc_5740_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5740_, 0, v_a_5733_);
lean_ctor_set(v_reuseFailAlloc_5740_, 1, v_a_5734_);
v___x_5739_ = v_reuseFailAlloc_5740_;
goto v_reusejp_5738_;
}
v_reusejp_5738_:
{
return v___x_5739_;
}
}
}
}
v___jp_5698_:
{
if (lean_obj_tag(v___y_5699_) == 0)
{
lean_object* v_a_5700_; 
v_a_5700_ = lean_ctor_get(v___y_5699_, 0);
lean_inc(v_a_5700_);
if (lean_obj_tag(v_a_5700_) == 0)
{
lean_object* v_a_5701_; lean_object* v___x_5703_; uint8_t v_isShared_5704_; uint8_t v_isSharedCheck_5709_; 
lean_dec(v_a_5687_);
v_a_5701_ = lean_ctor_get(v___y_5699_, 1);
v_isSharedCheck_5709_ = !lean_is_exclusive(v___y_5699_);
if (v_isSharedCheck_5709_ == 0)
{
lean_object* v_unused_5710_; 
v_unused_5710_ = lean_ctor_get(v___y_5699_, 0);
lean_dec(v_unused_5710_);
v___x_5703_ = v___y_5699_;
v_isShared_5704_ = v_isSharedCheck_5709_;
goto v_resetjp_5702_;
}
else
{
lean_inc(v_a_5701_);
lean_dec(v___y_5699_);
v___x_5703_ = lean_box(0);
v_isShared_5704_ = v_isSharedCheck_5709_;
goto v_resetjp_5702_;
}
v_resetjp_5702_:
{
lean_object* v_a_5705_; lean_object* v___x_5707_; 
v_a_5705_ = lean_ctor_get(v_a_5700_, 0);
lean_inc(v_a_5705_);
lean_dec_ref_known(v_a_5700_, 1);
if (v_isShared_5704_ == 0)
{
lean_ctor_set(v___x_5703_, 0, v_a_5705_);
v___x_5707_ = v___x_5703_;
goto v_reusejp_5706_;
}
else
{
lean_object* v_reuseFailAlloc_5708_; 
v_reuseFailAlloc_5708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5708_, 0, v_a_5705_);
lean_ctor_set(v_reuseFailAlloc_5708_, 1, v_a_5701_);
v___x_5707_ = v_reuseFailAlloc_5708_;
goto v_reusejp_5706_;
}
v_reusejp_5706_:
{
return v___x_5707_;
}
}
}
else
{
lean_object* v_a_5711_; lean_object* v_a_5712_; lean_object* v___x_5713_; 
v_a_5711_ = lean_ctor_get(v___y_5699_, 1);
lean_inc(v_a_5711_);
lean_dec_ref_known(v___y_5699_, 2);
v_a_5712_ = lean_ctor_get(v_a_5700_, 0);
lean_inc(v_a_5712_);
lean_dec_ref_known(v_a_5700_, 1);
v___x_5713_ = lean_nat_add(v_a_5687_, v___x_5697_);
lean_dec(v_a_5687_);
v_a_5687_ = v___x_5713_;
v_b_5688_ = v_a_5712_;
v___y_5690_ = v_a_5711_;
goto _start;
}
}
else
{
lean_object* v_a_5715_; lean_object* v_a_5716_; lean_object* v___x_5718_; uint8_t v_isShared_5719_; uint8_t v_isSharedCheck_5723_; 
lean_dec(v_a_5687_);
v_a_5715_ = lean_ctor_get(v___y_5699_, 0);
v_a_5716_ = lean_ctor_get(v___y_5699_, 1);
v_isSharedCheck_5723_ = !lean_is_exclusive(v___y_5699_);
if (v_isSharedCheck_5723_ == 0)
{
v___x_5718_ = v___y_5699_;
v_isShared_5719_ = v_isSharedCheck_5723_;
goto v_resetjp_5717_;
}
else
{
lean_inc(v_a_5716_);
lean_inc(v_a_5715_);
lean_dec(v___y_5699_);
v___x_5718_ = lean_box(0);
v_isShared_5719_ = v_isSharedCheck_5723_;
goto v_resetjp_5717_;
}
v_resetjp_5717_:
{
lean_object* v___x_5721_; 
if (v_isShared_5719_ == 0)
{
v___x_5721_ = v___x_5718_;
goto v_reusejp_5720_;
}
else
{
lean_object* v_reuseFailAlloc_5722_; 
v_reuseFailAlloc_5722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5722_, 0, v_a_5715_);
lean_ctor_set(v_reuseFailAlloc_5722_, 1, v_a_5716_);
v___x_5721_ = v_reuseFailAlloc_5722_;
goto v_reusejp_5720_;
}
v_reusejp_5720_:
{
return v___x_5721_;
}
}
}
}
}
else
{
lean_object* v_a_5742_; lean_object* v_a_5743_; lean_object* v___x_5745_; uint8_t v_isShared_5746_; uint8_t v_isSharedCheck_5750_; 
lean_dec_ref(v_b_5688_);
lean_dec(v_a_5687_);
v_a_5742_ = lean_ctor_get(v___x_5694_, 0);
v_a_5743_ = lean_ctor_get(v___x_5694_, 1);
v_isSharedCheck_5750_ = !lean_is_exclusive(v___x_5694_);
if (v_isSharedCheck_5750_ == 0)
{
v___x_5745_ = v___x_5694_;
v_isShared_5746_ = v_isSharedCheck_5750_;
goto v_resetjp_5744_;
}
else
{
lean_inc(v_a_5743_);
lean_inc(v_a_5742_);
lean_dec(v___x_5694_);
v___x_5745_ = lean_box(0);
v_isShared_5746_ = v_isSharedCheck_5750_;
goto v_resetjp_5744_;
}
v_resetjp_5744_:
{
lean_object* v___x_5748_; 
if (v_isShared_5746_ == 0)
{
v___x_5748_ = v___x_5745_;
goto v_reusejp_5747_;
}
else
{
lean_object* v_reuseFailAlloc_5749_; 
v_reuseFailAlloc_5749_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5749_, 0, v_a_5742_);
lean_ctor_set(v_reuseFailAlloc_5749_, 1, v_a_5743_);
v___x_5748_ = v_reuseFailAlloc_5749_;
goto v_reusejp_5747_;
}
v_reusejp_5747_:
{
return v___x_5748_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___boxed(lean_object* v_upperBound_5751_, lean_object* v_stxs_5752_, lean_object* v___x_5753_, lean_object* v_a_5754_, lean_object* v_b_5755_, lean_object* v___y_5756_, lean_object* v___y_5757_){
_start:
{
lean_object* v_res_5758_; 
v_res_5758_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v_upperBound_5751_, v_stxs_5752_, v___x_5753_, v_a_5754_, v_b_5755_, v___y_5756_, v___y_5757_);
lean_dec_ref(v___y_5756_);
lean_dec(v___x_5753_);
lean_dec_ref(v_stxs_5752_);
lean_dec(v_upperBound_5751_);
return v_res_5758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines(lean_object* v_stxs_5761_, lean_object* v_a_5762_, lean_object* v_a_5763_){
_start:
{
lean_object* v___x_5764_; lean_object* v___x_5765_; uint8_t v___x_5766_; 
v___x_5764_ = lean_array_get_size(v_stxs_5761_);
v___x_5765_ = lean_unsigned_to_nat(1u);
v___x_5766_ = lean_nat_dec_eq(v___x_5764_, v___x_5765_);
if (v___x_5766_ == 0)
{
lean_object* v___x_5767_; lean_object* v_acc_5768_; lean_object* v___x_5769_; 
v___x_5767_ = lean_unsigned_to_nat(0u);
v_acc_5768_ = ((lean_object*)(l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0));
v___x_5769_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v___x_5764_, v_stxs_5761_, v___x_5764_, v___x_5767_, v_acc_5768_, v_a_5762_, v_a_5763_);
if (lean_obj_tag(v___x_5769_) == 0)
{
lean_object* v_a_5770_; lean_object* v_a_5771_; lean_object* v___x_5773_; uint8_t v_isShared_5774_; uint8_t v_isSharedCheck_5779_; 
v_a_5770_ = lean_ctor_get(v___x_5769_, 0);
v_a_5771_ = lean_ctor_get(v___x_5769_, 1);
v_isSharedCheck_5779_ = !lean_is_exclusive(v___x_5769_);
if (v_isSharedCheck_5779_ == 0)
{
v___x_5773_ = v___x_5769_;
v_isShared_5774_ = v_isSharedCheck_5779_;
goto v_resetjp_5772_;
}
else
{
lean_inc(v_a_5771_);
lean_inc(v_a_5770_);
lean_dec(v___x_5769_);
v___x_5773_ = lean_box(0);
v_isShared_5774_ = v_isSharedCheck_5779_;
goto v_resetjp_5772_;
}
v_resetjp_5772_:
{
lean_object* v___x_5775_; lean_object* v___x_5777_; 
v___x_5775_ = l_Lean_Fmt_TaggedDoc_join(v_a_5770_);
if (v_isShared_5774_ == 0)
{
lean_ctor_set(v___x_5773_, 0, v___x_5775_);
v___x_5777_ = v___x_5773_;
goto v_reusejp_5776_;
}
else
{
lean_object* v_reuseFailAlloc_5778_; 
v_reuseFailAlloc_5778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5778_, 0, v___x_5775_);
lean_ctor_set(v_reuseFailAlloc_5778_, 1, v_a_5771_);
v___x_5777_ = v_reuseFailAlloc_5778_;
goto v_reusejp_5776_;
}
v_reusejp_5776_:
{
return v___x_5777_;
}
}
}
else
{
lean_object* v_a_5780_; lean_object* v_a_5781_; lean_object* v___x_5783_; uint8_t v_isShared_5784_; uint8_t v_isSharedCheck_5788_; 
v_a_5780_ = lean_ctor_get(v___x_5769_, 0);
v_a_5781_ = lean_ctor_get(v___x_5769_, 1);
v_isSharedCheck_5788_ = !lean_is_exclusive(v___x_5769_);
if (v_isSharedCheck_5788_ == 0)
{
v___x_5783_ = v___x_5769_;
v_isShared_5784_ = v_isSharedCheck_5788_;
goto v_resetjp_5782_;
}
else
{
lean_inc(v_a_5781_);
lean_inc(v_a_5780_);
lean_dec(v___x_5769_);
v___x_5783_ = lean_box(0);
v_isShared_5784_ = v_isSharedCheck_5788_;
goto v_resetjp_5782_;
}
v_resetjp_5782_:
{
lean_object* v___x_5786_; 
if (v_isShared_5784_ == 0)
{
v___x_5786_ = v___x_5783_;
goto v_reusejp_5785_;
}
else
{
lean_object* v_reuseFailAlloc_5787_; 
v_reuseFailAlloc_5787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5787_, 0, v_a_5780_);
lean_ctor_set(v_reuseFailAlloc_5787_, 1, v_a_5781_);
v___x_5786_ = v_reuseFailAlloc_5787_;
goto v_reusejp_5785_;
}
v_reusejp_5785_:
{
return v___x_5786_;
}
}
}
}
else
{
lean_object* v___x_5789_; lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; 
v___x_5789_ = lean_box(0);
v___x_5790_ = lean_unsigned_to_nat(0u);
v___x_5791_ = lean_array_get_borrowed(v___x_5789_, v_stxs_5761_, v___x_5790_);
lean_inc(v___x_5791_);
v___x_5792_ = l_Lean_Fmt_fmt(v___x_5791_, v_a_5762_, v_a_5763_);
return v___x_5792_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___boxed(lean_object* v_stxs_5793_, lean_object* v_a_5794_, lean_object* v_a_5795_){
_start:
{
lean_object* v_res_5796_; 
v_res_5796_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines(v_stxs_5793_, v_a_5794_, v_a_5795_);
lean_dec_ref(v_a_5794_);
lean_dec_ref(v_stxs_5793_);
return v_res_5796_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0(lean_object* v_upperBound_5797_, lean_object* v_stxs_5798_, lean_object* v___x_5799_, lean_object* v_inst_5800_, lean_object* v_R_5801_, lean_object* v_a_5802_, lean_object* v_b_5803_, lean_object* v_c_5804_, lean_object* v___y_5805_, lean_object* v___y_5806_){
_start:
{
lean_object* v___x_5807_; 
v___x_5807_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v_upperBound_5797_, v_stxs_5798_, v___x_5799_, v_a_5802_, v_b_5803_, v___y_5805_, v___y_5806_);
return v___x_5807_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___boxed(lean_object* v_upperBound_5808_, lean_object* v_stxs_5809_, lean_object* v___x_5810_, lean_object* v_inst_5811_, lean_object* v_R_5812_, lean_object* v_a_5813_, lean_object* v_b_5814_, lean_object* v_c_5815_, lean_object* v___y_5816_, lean_object* v___y_5817_){
_start:
{
lean_object* v_res_5818_; 
v_res_5818_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0(v_upperBound_5808_, v_stxs_5809_, v___x_5810_, v_inst_5811_, v_R_5812_, v_a_5813_, v_b_5814_, v_c_5815_, v___y_5816_, v___y_5817_);
lean_dec_ref(v___y_5816_);
lean_dec(v___x_5810_);
lean_dec_ref(v_stxs_5809_);
lean_dec(v_upperBound_5808_);
return v_res_5818_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(lean_object* v_comments_5819_, lean_object* v_out_5820_, lean_object* v_a_5821_){
_start:
{
lean_object* v___x_5822_; uint8_t v___x_5823_; 
v___x_5822_ = lean_array_get_size(v_comments_5819_);
v___x_5823_ = lean_nat_dec_lt(v_a_5821_, v___x_5822_);
if (v___x_5823_ == 0)
{
return v_a_5821_;
}
else
{
lean_object* v___x_5824_; lean_object* v_originalWhitespaceRange_5825_; lean_object* v_stop_5826_; lean_object* v___x_5827_; lean_object* v___x_5828_; uint8_t v___x_5829_; 
v___x_5824_ = lean_array_fget_borrowed(v_comments_5819_, v_a_5821_);
v_originalWhitespaceRange_5825_ = lean_ctor_get(v___x_5824_, 1);
v_stop_5826_ = lean_ctor_get(v_originalWhitespaceRange_5825_, 1);
v___x_5827_ = lean_unsigned_to_nat(1u);
v___x_5828_ = lean_nat_add(v_out_5820_, v___x_5827_);
v___x_5829_ = lean_nat_dec_le(v___x_5828_, v_stop_5826_);
lean_dec(v___x_5828_);
if (v___x_5829_ == 0)
{
lean_object* v___x_5830_; 
v___x_5830_ = lean_nat_add(v_a_5821_, v___x_5827_);
lean_dec(v_a_5821_);
v_a_5821_ = v___x_5830_;
goto _start;
}
else
{
return v_a_5821_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg___boxed(lean_object* v_comments_5832_, lean_object* v_out_5833_, lean_object* v_a_5834_){
_start:
{
lean_object* v_res_5835_; 
v_res_5835_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_5832_, v_out_5833_, v_a_5834_);
lean_dec(v_out_5833_);
lean_dec_ref(v_comments_5832_);
return v_res_5835_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_5836_, lean_object* v_x_5837_){
_start:
{
if (lean_obj_tag(v_x_5837_) == 0)
{
return v_x_5836_;
}
else
{
lean_object* v_key_5838_; lean_object* v_value_5839_; lean_object* v_tail_5840_; lean_object* v___x_5842_; uint8_t v_isShared_5843_; uint8_t v_isSharedCheck_5863_; 
v_key_5838_ = lean_ctor_get(v_x_5837_, 0);
v_value_5839_ = lean_ctor_get(v_x_5837_, 1);
v_tail_5840_ = lean_ctor_get(v_x_5837_, 2);
v_isSharedCheck_5863_ = !lean_is_exclusive(v_x_5837_);
if (v_isSharedCheck_5863_ == 0)
{
v___x_5842_ = v_x_5837_;
v_isShared_5843_ = v_isSharedCheck_5863_;
goto v_resetjp_5841_;
}
else
{
lean_inc(v_tail_5840_);
lean_inc(v_value_5839_);
lean_inc(v_key_5838_);
lean_dec(v_x_5837_);
v___x_5842_ = lean_box(0);
v_isShared_5843_ = v_isSharedCheck_5863_;
goto v_resetjp_5841_;
}
v_resetjp_5841_:
{
lean_object* v___x_5844_; uint64_t v___x_5845_; uint64_t v___x_5846_; uint64_t v___x_5847_; uint64_t v_fold_5848_; uint64_t v___x_5849_; uint64_t v___x_5850_; uint64_t v___x_5851_; size_t v___x_5852_; size_t v___x_5853_; size_t v___x_5854_; size_t v___x_5855_; size_t v___x_5856_; lean_object* v___x_5857_; lean_object* v___x_5859_; 
v___x_5844_ = lean_array_get_size(v_x_5836_);
v___x_5845_ = lean_uint64_of_nat(v_key_5838_);
v___x_5846_ = 32ULL;
v___x_5847_ = lean_uint64_shift_right(v___x_5845_, v___x_5846_);
v_fold_5848_ = lean_uint64_xor(v___x_5845_, v___x_5847_);
v___x_5849_ = 16ULL;
v___x_5850_ = lean_uint64_shift_right(v_fold_5848_, v___x_5849_);
v___x_5851_ = lean_uint64_xor(v_fold_5848_, v___x_5850_);
v___x_5852_ = lean_uint64_to_usize(v___x_5851_);
v___x_5853_ = lean_usize_of_nat(v___x_5844_);
v___x_5854_ = ((size_t)1ULL);
v___x_5855_ = lean_usize_sub(v___x_5853_, v___x_5854_);
v___x_5856_ = lean_usize_land(v___x_5852_, v___x_5855_);
v___x_5857_ = lean_array_uget_borrowed(v_x_5836_, v___x_5856_);
lean_inc(v___x_5857_);
if (v_isShared_5843_ == 0)
{
lean_ctor_set(v___x_5842_, 2, v___x_5857_);
v___x_5859_ = v___x_5842_;
goto v_reusejp_5858_;
}
else
{
lean_object* v_reuseFailAlloc_5862_; 
v_reuseFailAlloc_5862_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5862_, 0, v_key_5838_);
lean_ctor_set(v_reuseFailAlloc_5862_, 1, v_value_5839_);
lean_ctor_set(v_reuseFailAlloc_5862_, 2, v___x_5857_);
v___x_5859_ = v_reuseFailAlloc_5862_;
goto v_reusejp_5858_;
}
v_reusejp_5858_:
{
lean_object* v___x_5860_; 
v___x_5860_ = lean_array_uset(v_x_5836_, v___x_5856_, v___x_5859_);
v_x_5836_ = v___x_5860_;
v_x_5837_ = v_tail_5840_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(lean_object* v_i_5864_, lean_object* v_source_5865_, lean_object* v_target_5866_){
_start:
{
lean_object* v___x_5867_; uint8_t v___x_5868_; 
v___x_5867_ = lean_array_get_size(v_source_5865_);
v___x_5868_ = lean_nat_dec_lt(v_i_5864_, v___x_5867_);
if (v___x_5868_ == 0)
{
lean_dec_ref(v_source_5865_);
lean_dec(v_i_5864_);
return v_target_5866_;
}
else
{
lean_object* v_es_5869_; lean_object* v___x_5870_; lean_object* v_source_5871_; lean_object* v_target_5872_; lean_object* v___x_5873_; lean_object* v___x_5874_; 
v_es_5869_ = lean_array_fget(v_source_5865_, v_i_5864_);
v___x_5870_ = lean_box(0);
v_source_5871_ = lean_array_fset(v_source_5865_, v_i_5864_, v___x_5870_);
v_target_5872_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(v_target_5866_, v_es_5869_);
v___x_5873_ = lean_unsigned_to_nat(1u);
v___x_5874_ = lean_nat_add(v_i_5864_, v___x_5873_);
lean_dec(v_i_5864_);
v_i_5864_ = v___x_5874_;
v_source_5865_ = v_source_5871_;
v_target_5866_ = v_target_5872_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(lean_object* v_data_5876_){
_start:
{
lean_object* v___x_5877_; lean_object* v___x_5878_; lean_object* v_nbuckets_5879_; lean_object* v___x_5880_; lean_object* v___x_5881_; lean_object* v___x_5882_; lean_object* v___x_5883_; lean_object* v___x_5884_; 
v___x_5877_ = lean_array_get_size(v_data_5876_);
v___x_5878_ = lean_unsigned_to_nat(2u);
v_nbuckets_5879_ = lean_nat_mul(v___x_5877_, v___x_5878_);
v___x_5880_ = lean_unsigned_to_nat(0u);
v___x_5881_ = lean_box(0);
v___x_5882_ = lean_mk_array(v_nbuckets_5879_, v___x_5881_);
v___x_5883_ = lean_array_propagate_mark(v_data_5876_, v___x_5882_);
v___x_5884_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(v___x_5880_, v_data_5876_, v___x_5883_);
return v___x_5884_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(lean_object* v_a_5885_, lean_object* v_x_5886_){
_start:
{
if (lean_obj_tag(v_x_5886_) == 0)
{
uint8_t v___x_5887_; 
v___x_5887_ = 0;
return v___x_5887_;
}
else
{
lean_object* v_key_5888_; lean_object* v_tail_5889_; uint8_t v___x_5890_; 
v_key_5888_ = lean_ctor_get(v_x_5886_, 0);
v_tail_5889_ = lean_ctor_get(v_x_5886_, 2);
v___x_5890_ = lean_nat_dec_eq(v_key_5888_, v_a_5885_);
if (v___x_5890_ == 0)
{
v_x_5886_ = v_tail_5889_;
goto _start;
}
else
{
return v___x_5890_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg___boxed(lean_object* v_a_5892_, lean_object* v_x_5893_){
_start:
{
uint8_t v_res_5894_; lean_object* v_r_5895_; 
v_res_5894_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5892_, v_x_5893_);
lean_dec(v_x_5893_);
lean_dec(v_a_5892_);
v_r_5895_ = lean_box(v_res_5894_);
return v_r_5895_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(lean_object* v_x_5898_){
_start:
{
if (lean_obj_tag(v_x_5898_) == 0)
{
lean_object* v___x_5899_; 
v___x_5899_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0___closed__0));
return v___x_5899_;
}
else
{
lean_object* v_val_5900_; lean_object* v___x_5902_; uint8_t v_isShared_5903_; uint8_t v_isSharedCheck_5909_; 
v_val_5900_ = lean_ctor_get(v_x_5898_, 0);
v_isSharedCheck_5909_ = !lean_is_exclusive(v_x_5898_);
if (v_isSharedCheck_5909_ == 0)
{
v___x_5902_ = v_x_5898_;
v_isShared_5903_ = v_isSharedCheck_5909_;
goto v_resetjp_5901_;
}
else
{
lean_inc(v_val_5900_);
lean_dec(v_x_5898_);
v___x_5902_ = lean_box(0);
v_isShared_5903_ = v_isSharedCheck_5909_;
goto v_resetjp_5901_;
}
v_resetjp_5901_:
{
lean_object* v___x_5904_; lean_object* v___x_5905_; lean_object* v___x_5907_; 
v___x_5904_ = lean_unsigned_to_nat(1u);
v___x_5905_ = lean_nat_add(v_val_5900_, v___x_5904_);
lean_dec(v_val_5900_);
if (v_isShared_5903_ == 0)
{
lean_ctor_set(v___x_5902_, 0, v___x_5905_);
v___x_5907_ = v___x_5902_;
goto v_reusejp_5906_;
}
else
{
lean_object* v_reuseFailAlloc_5908_; 
v_reuseFailAlloc_5908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5908_, 0, v___x_5905_);
v___x_5907_ = v_reuseFailAlloc_5908_;
goto v_reusejp_5906_;
}
v_reusejp_5906_:
{
return v___x_5907_;
}
}
}
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0(void){
_start:
{
lean_object* v___x_5910_; lean_object* v___x_5911_; 
v___x_5910_ = lean_box(0);
v___x_5911_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(v___x_5910_);
return v___x_5911_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(lean_object* v_a_5912_, lean_object* v_x_5913_){
_start:
{
if (lean_obj_tag(v_x_5913_) == 0)
{
lean_object* v___x_5914_; lean_object* v_val_5915_; lean_object* v___x_5916_; 
v___x_5914_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0, &l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0_once, _init_l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0);
v_val_5915_ = lean_ctor_get(v___x_5914_, 0);
lean_inc(v_val_5915_);
v___x_5916_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5916_, 0, v_a_5912_);
lean_ctor_set(v___x_5916_, 1, v_val_5915_);
lean_ctor_set(v___x_5916_, 2, v_x_5913_);
return v___x_5916_;
}
else
{
lean_object* v_key_5917_; lean_object* v_value_5918_; lean_object* v_tail_5919_; lean_object* v___x_5921_; uint8_t v_isShared_5922_; uint8_t v_isSharedCheck_5934_; 
v_key_5917_ = lean_ctor_get(v_x_5913_, 0);
v_value_5918_ = lean_ctor_get(v_x_5913_, 1);
v_tail_5919_ = lean_ctor_get(v_x_5913_, 2);
v_isSharedCheck_5934_ = !lean_is_exclusive(v_x_5913_);
if (v_isSharedCheck_5934_ == 0)
{
v___x_5921_ = v_x_5913_;
v_isShared_5922_ = v_isSharedCheck_5934_;
goto v_resetjp_5920_;
}
else
{
lean_inc(v_tail_5919_);
lean_inc(v_value_5918_);
lean_inc(v_key_5917_);
lean_dec(v_x_5913_);
v___x_5921_ = lean_box(0);
v_isShared_5922_ = v_isSharedCheck_5934_;
goto v_resetjp_5920_;
}
v_resetjp_5920_:
{
uint8_t v___x_5923_; 
v___x_5923_ = lean_nat_dec_eq(v_key_5917_, v_a_5912_);
if (v___x_5923_ == 0)
{
lean_object* v_tail_5924_; lean_object* v___x_5926_; 
v_tail_5924_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(v_a_5912_, v_tail_5919_);
if (v_isShared_5922_ == 0)
{
lean_ctor_set(v___x_5921_, 2, v_tail_5924_);
v___x_5926_ = v___x_5921_;
goto v_reusejp_5925_;
}
else
{
lean_object* v_reuseFailAlloc_5927_; 
v_reuseFailAlloc_5927_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5927_, 0, v_key_5917_);
lean_ctor_set(v_reuseFailAlloc_5927_, 1, v_value_5918_);
lean_ctor_set(v_reuseFailAlloc_5927_, 2, v_tail_5924_);
v___x_5926_ = v_reuseFailAlloc_5927_;
goto v_reusejp_5925_;
}
v_reusejp_5925_:
{
return v___x_5926_;
}
}
else
{
lean_object* v___x_5928_; lean_object* v___x_5929_; lean_object* v_val_5930_; lean_object* v___x_5932_; 
lean_dec(v_key_5917_);
v___x_5928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5928_, 0, v_value_5918_);
v___x_5929_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(v___x_5928_);
v_val_5930_ = lean_ctor_get(v___x_5929_, 0);
lean_inc(v_val_5930_);
lean_dec(v___x_5929_);
if (v_isShared_5922_ == 0)
{
lean_ctor_set(v___x_5921_, 1, v_val_5930_);
lean_ctor_set(v___x_5921_, 0, v_a_5912_);
v___x_5932_ = v___x_5921_;
goto v_reusejp_5931_;
}
else
{
lean_object* v_reuseFailAlloc_5933_; 
v_reuseFailAlloc_5933_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5933_, 0, v_a_5912_);
lean_ctor_set(v_reuseFailAlloc_5933_, 1, v_val_5930_);
lean_ctor_set(v_reuseFailAlloc_5933_, 2, v_tail_5919_);
v___x_5932_ = v_reuseFailAlloc_5933_;
goto v_reusejp_5931_;
}
v_reusejp_5931_:
{
return v___x_5932_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1(lean_object* v_m_5935_, lean_object* v_a_5936_){
_start:
{
lean_object* v_size_5937_; lean_object* v_buckets_5938_; lean_object* v___x_5940_; uint8_t v_isShared_5941_; uint8_t v_isSharedCheck_5986_; 
v_size_5937_ = lean_ctor_get(v_m_5935_, 0);
v_buckets_5938_ = lean_ctor_get(v_m_5935_, 1);
v_isSharedCheck_5986_ = !lean_is_exclusive(v_m_5935_);
if (v_isSharedCheck_5986_ == 0)
{
v___x_5940_ = v_m_5935_;
v_isShared_5941_ = v_isSharedCheck_5986_;
goto v_resetjp_5939_;
}
else
{
lean_inc(v_buckets_5938_);
lean_inc(v_size_5937_);
lean_dec(v_m_5935_);
v___x_5940_ = lean_box(0);
v_isShared_5941_ = v_isSharedCheck_5986_;
goto v_resetjp_5939_;
}
v_resetjp_5939_:
{
lean_object* v___x_5942_; uint64_t v___x_5943_; uint64_t v___x_5944_; uint64_t v___x_5945_; uint64_t v_fold_5946_; uint64_t v___x_5947_; uint64_t v___x_5948_; uint64_t v___x_5949_; size_t v___x_5950_; size_t v___x_5951_; size_t v___x_5952_; size_t v___x_5953_; size_t v___x_5954_; lean_object* v_bkt_5955_; uint8_t v___x_5956_; 
v___x_5942_ = lean_array_get_size(v_buckets_5938_);
v___x_5943_ = lean_uint64_of_nat(v_a_5936_);
v___x_5944_ = 32ULL;
v___x_5945_ = lean_uint64_shift_right(v___x_5943_, v___x_5944_);
v_fold_5946_ = lean_uint64_xor(v___x_5943_, v___x_5945_);
v___x_5947_ = 16ULL;
v___x_5948_ = lean_uint64_shift_right(v_fold_5946_, v___x_5947_);
v___x_5949_ = lean_uint64_xor(v_fold_5946_, v___x_5948_);
v___x_5950_ = lean_uint64_to_usize(v___x_5949_);
v___x_5951_ = lean_usize_of_nat(v___x_5942_);
v___x_5952_ = ((size_t)1ULL);
v___x_5953_ = lean_usize_sub(v___x_5951_, v___x_5952_);
v___x_5954_ = lean_usize_land(v___x_5950_, v___x_5953_);
v_bkt_5955_ = lean_array_uget_borrowed(v_buckets_5938_, v___x_5954_);
v___x_5956_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5936_, v_bkt_5955_);
if (v___x_5956_ == 0)
{
lean_object* v___x_5957_; lean_object* v_size_x27_5958_; lean_object* v___x_5959_; lean_object* v_buckets_x27_5960_; lean_object* v___x_5961_; lean_object* v___x_5962_; lean_object* v___x_5963_; lean_object* v___x_5964_; lean_object* v___x_5965_; uint8_t v___x_5966_; 
v___x_5957_ = lean_unsigned_to_nat(1u);
v_size_x27_5958_ = lean_nat_add(v_size_5937_, v___x_5957_);
lean_dec(v_size_5937_);
lean_inc(v_bkt_5955_);
v___x_5959_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5959_, 0, v_a_5936_);
lean_ctor_set(v___x_5959_, 1, v___x_5957_);
lean_ctor_set(v___x_5959_, 2, v_bkt_5955_);
v_buckets_x27_5960_ = lean_array_uset(v_buckets_5938_, v___x_5954_, v___x_5959_);
v___x_5961_ = lean_unsigned_to_nat(4u);
v___x_5962_ = lean_nat_mul(v_size_x27_5958_, v___x_5961_);
v___x_5963_ = lean_unsigned_to_nat(3u);
v___x_5964_ = lean_nat_div(v___x_5962_, v___x_5963_);
lean_dec(v___x_5962_);
v___x_5965_ = lean_array_get_size(v_buckets_x27_5960_);
v___x_5966_ = lean_nat_dec_le(v___x_5964_, v___x_5965_);
lean_dec(v___x_5964_);
if (v___x_5966_ == 0)
{
lean_object* v_val_5967_; lean_object* v___x_5969_; 
v_val_5967_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(v_buckets_x27_5960_);
if (v_isShared_5941_ == 0)
{
lean_ctor_set(v___x_5940_, 1, v_val_5967_);
lean_ctor_set(v___x_5940_, 0, v_size_x27_5958_);
v___x_5969_ = v___x_5940_;
goto v_reusejp_5968_;
}
else
{
lean_object* v_reuseFailAlloc_5970_; 
v_reuseFailAlloc_5970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5970_, 0, v_size_x27_5958_);
lean_ctor_set(v_reuseFailAlloc_5970_, 1, v_val_5967_);
v___x_5969_ = v_reuseFailAlloc_5970_;
goto v_reusejp_5968_;
}
v_reusejp_5968_:
{
return v___x_5969_;
}
}
else
{
lean_object* v___x_5972_; 
if (v_isShared_5941_ == 0)
{
lean_ctor_set(v___x_5940_, 1, v_buckets_x27_5960_);
lean_ctor_set(v___x_5940_, 0, v_size_x27_5958_);
v___x_5972_ = v___x_5940_;
goto v_reusejp_5971_;
}
else
{
lean_object* v_reuseFailAlloc_5973_; 
v_reuseFailAlloc_5973_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5973_, 0, v_size_x27_5958_);
lean_ctor_set(v_reuseFailAlloc_5973_, 1, v_buckets_x27_5960_);
v___x_5972_ = v_reuseFailAlloc_5973_;
goto v_reusejp_5971_;
}
v_reusejp_5971_:
{
return v___x_5972_;
}
}
}
else
{
lean_object* v___x_5974_; lean_object* v_buckets_x27_5975_; lean_object* v_bkt_x27_5976_; lean_object* v___y_5978_; uint8_t v___x_5983_; 
lean_inc(v_bkt_5955_);
v___x_5974_ = lean_box(0);
v_buckets_x27_5975_ = lean_array_uset(v_buckets_5938_, v___x_5954_, v___x_5974_);
lean_inc(v_a_5936_);
v_bkt_x27_5976_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(v_a_5936_, v_bkt_5955_);
v___x_5983_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5936_, v_bkt_x27_5976_);
lean_dec(v_a_5936_);
if (v___x_5983_ == 0)
{
lean_object* v___x_5984_; lean_object* v___x_5985_; 
v___x_5984_ = lean_unsigned_to_nat(1u);
v___x_5985_ = lean_nat_sub(v_size_5937_, v___x_5984_);
lean_dec(v_size_5937_);
v___y_5978_ = v___x_5985_;
goto v___jp_5977_;
}
else
{
v___y_5978_ = v_size_5937_;
goto v___jp_5977_;
}
v___jp_5977_:
{
lean_object* v___x_5979_; lean_object* v___x_5981_; 
v___x_5979_ = lean_array_uset(v_buckets_x27_5975_, v___x_5954_, v_bkt_x27_5976_);
if (v_isShared_5941_ == 0)
{
lean_ctor_set(v___x_5940_, 1, v___x_5979_);
lean_ctor_set(v___x_5940_, 0, v___y_5978_);
v___x_5981_ = v___x_5940_;
goto v_reusejp_5980_;
}
else
{
lean_object* v_reuseFailAlloc_5982_; 
v_reuseFailAlloc_5982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5982_, 0, v___y_5978_);
lean_ctor_set(v_reuseFailAlloc_5982_, 1, v___x_5979_);
v___x_5981_ = v_reuseFailAlloc_5982_;
goto v_reusejp_5980_;
}
v_reusejp_5980_:
{
return v___x_5981_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(lean_object* v_fst_5987_, lean_object* v___x_5988_, lean_object* v_____r_5989_){
_start:
{
lean_object* v___x_5990_; lean_object* v___x_5991_; lean_object* v___x_5992_; 
lean_inc(v___x_5988_);
v___x_5990_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1(v_fst_5987_, v___x_5988_);
v___x_5991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5991_, 0, v___x_5990_);
lean_ctor_set(v___x_5991_, 1, v___x_5988_);
v___x_5992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5992_, 0, v___x_5991_);
return v___x_5992_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(lean_object* v_comments_5993_, lean_object* v_whitespace_5994_, lean_object* v_a_5995_, lean_object* v_b_5996_){
_start:
{
lean_object* v_str_5997_; lean_object* v_startInclusive_5998_; lean_object* v_endExclusive_5999_; lean_object* v___x_6000_; uint8_t v_decide_6001_; 
v_str_5997_ = lean_ctor_get(v_whitespace_5994_, 0);
v_startInclusive_5998_ = lean_ctor_get(v_whitespace_5994_, 1);
v_endExclusive_5999_ = lean_ctor_get(v_whitespace_5994_, 2);
v___x_6000_ = lean_nat_sub(v_endExclusive_5999_, v_startInclusive_5998_);
v_decide_6001_ = lean_nat_dec_eq(v_a_5995_, v___x_6000_);
lean_dec(v___x_6000_);
if (v_decide_6001_ == 0)
{
uint32_t v___x_6002_; lean_object* v___x_6003_; uint32_t v___x_6004_; uint8_t v___x_6005_; 
v___x_6002_ = 10;
v___x_6003_ = lean_nat_add(v_startInclusive_5998_, v_a_5995_);
v___x_6004_ = lean_string_utf8_get_fast(v_str_5997_, v___x_6003_);
v___x_6005_ = lean_uint32_dec_eq(v___x_6004_, v___x_6002_);
if (v___x_6005_ == 0)
{
lean_object* v___x_6006_; lean_object* v___x_6007_; 
lean_dec(v_a_5995_);
v___x_6006_ = lean_string_utf8_next_fast(v_str_5997_, v___x_6003_);
lean_dec(v___x_6003_);
v___x_6007_ = lean_nat_sub(v___x_6006_, v_startInclusive_5998_);
v_a_5995_ = v___x_6007_;
goto _start;
}
else
{
lean_object* v_fst_6009_; lean_object* v_snd_6010_; lean_object* v___x_6012_; uint8_t v_isShared_6013_; uint8_t v_isSharedCheck_6036_; 
v_fst_6009_ = lean_ctor_get(v_b_5996_, 0);
v_snd_6010_ = lean_ctor_get(v_b_5996_, 1);
v_isSharedCheck_6036_ = !lean_is_exclusive(v_b_5996_);
if (v_isSharedCheck_6036_ == 0)
{
v___x_6012_ = v_b_5996_;
v_isShared_6013_ = v_isSharedCheck_6036_;
goto v_resetjp_6011_;
}
else
{
lean_inc(v_snd_6010_);
lean_inc(v_fst_6009_);
lean_dec(v_b_5996_);
v___x_6012_ = lean_box(0);
v_isShared_6013_ = v_isSharedCheck_6036_;
goto v_resetjp_6011_;
}
v_resetjp_6011_:
{
lean_object* v___x_6014_; lean_object* v___x_6015_; lean_object* v___x_6016_; lean_object* v_val_6018_; lean_object* v___x_6022_; lean_object* v___x_6023_; uint8_t v___x_6024_; 
v___x_6014_ = lean_string_utf8_next_fast(v_str_5997_, v___x_6003_);
v___x_6015_ = lean_nat_sub(v___x_6014_, v___x_6003_);
v___x_6016_ = lean_nat_add(v_a_5995_, v___x_6015_);
lean_dec(v___x_6015_);
lean_dec(v_a_5995_);
v___x_6022_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_5993_, v___x_6003_, v_snd_6010_);
v___x_6023_ = lean_array_get_size(v_comments_5993_);
v___x_6024_ = lean_nat_dec_lt(v___x_6022_, v___x_6023_);
if (v___x_6024_ == 0)
{
lean_object* v___x_6025_; lean_object* v___x_6026_; 
lean_del_object(v___x_6012_);
lean_dec(v___x_6003_);
v___x_6025_ = lean_box(0);
v___x_6026_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(v_fst_6009_, v___x_6022_, v___x_6025_);
v_val_6018_ = v___x_6026_;
goto v___jp_6017_;
}
else
{
lean_object* v___x_6027_; lean_object* v_originalWhitespaceRange_6028_; uint8_t v___x_6029_; 
v___x_6027_ = lean_array_fget_borrowed(v_comments_5993_, v___x_6022_);
v_originalWhitespaceRange_6028_ = lean_ctor_get(v___x_6027_, 1);
v___x_6029_ = l_Lean_Syntax_Range_contains(v_originalWhitespaceRange_6028_, v___x_6003_, v_decide_6001_);
lean_dec(v___x_6003_);
if (v___x_6029_ == 0)
{
lean_object* v___x_6030_; lean_object* v___x_6031_; 
lean_del_object(v___x_6012_);
v___x_6030_ = lean_box(0);
v___x_6031_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(v_fst_6009_, v___x_6022_, v___x_6030_);
v_val_6018_ = v___x_6031_;
goto v___jp_6017_;
}
else
{
lean_object* v___x_6033_; 
if (v_isShared_6013_ == 0)
{
lean_ctor_set(v___x_6012_, 1, v___x_6022_);
v___x_6033_ = v___x_6012_;
goto v_reusejp_6032_;
}
else
{
lean_object* v_reuseFailAlloc_6035_; 
v_reuseFailAlloc_6035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6035_, 0, v_fst_6009_);
lean_ctor_set(v_reuseFailAlloc_6035_, 1, v___x_6022_);
v___x_6033_ = v_reuseFailAlloc_6035_;
goto v_reusejp_6032_;
}
v_reusejp_6032_:
{
v_a_5995_ = v___x_6016_;
v_b_5996_ = v___x_6033_;
goto _start;
}
}
}
v___jp_6017_:
{
if (lean_obj_tag(v_val_6018_) == 0)
{
lean_object* v_a_6019_; 
lean_dec(v___x_6016_);
v_a_6019_ = lean_ctor_get(v_val_6018_, 0);
lean_inc(v_a_6019_);
lean_dec_ref_known(v_val_6018_, 1);
return v_a_6019_;
}
else
{
lean_object* v_a_6020_; 
v_a_6020_ = lean_ctor_get(v_val_6018_, 0);
lean_inc(v_a_6020_);
lean_dec_ref_known(v_val_6018_, 1);
v_a_5995_ = v___x_6016_;
v_b_5996_ = v_a_6020_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_a_5995_);
return v_b_5996_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___boxed(lean_object* v_comments_6037_, lean_object* v_whitespace_6038_, lean_object* v_a_6039_, lean_object* v_b_6040_){
_start:
{
lean_object* v_res_6041_; 
v_res_6041_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6037_, v_whitespace_6038_, v_a_6039_, v_b_6040_);
lean_dec_ref(v_whitespace_6038_);
lean_dec_ref(v_comments_6037_);
return v_res_6041_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0(void){
_start:
{
lean_object* v___x_6042_; lean_object* v___x_6043_; lean_object* v___x_6044_; 
v___x_6042_ = lean_box(0);
v___x_6043_ = lean_unsigned_to_nat(16u);
v___x_6044_ = lean_mk_array(v___x_6043_, v___x_6042_);
return v___x_6044_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1(void){
_start:
{
lean_object* v___x_6045_; lean_object* v_newlinePositions_6046_; lean_object* v_newlinesBeforeComment_6047_; 
v___x_6045_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0);
v_newlinePositions_6046_ = lean_unsigned_to_nat(0u);
v_newlinesBeforeComment_6047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_newlinesBeforeComment_6047_, 0, v_newlinePositions_6046_);
lean_ctor_set(v_newlinesBeforeComment_6047_, 1, v___x_6045_);
return v_newlinesBeforeComment_6047_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2(void){
_start:
{
lean_object* v_newlinePositions_6048_; lean_object* v_newlinesBeforeComment_6049_; lean_object* v___x_6050_; 
v_newlinePositions_6048_ = lean_unsigned_to_nat(0u);
v_newlinesBeforeComment_6049_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1);
v___x_6050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6050_, 0, v_newlinesBeforeComment_6049_);
lean_ctor_set(v___x_6050_, 1, v_newlinePositions_6048_);
return v___x_6050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(lean_object* v_comments_6051_, lean_object* v_whitespace_6052_){
_start:
{
lean_object* v_newlinePositions_6053_; lean_object* v___x_6054_; lean_object* v___x_6055_; lean_object* v_fst_6056_; 
v_newlinePositions_6053_ = lean_unsigned_to_nat(0u);
v___x_6054_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2);
v___x_6055_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6051_, v_whitespace_6052_, v_newlinePositions_6053_, v___x_6054_);
v_fst_6056_ = lean_ctor_get(v___x_6055_, 0);
lean_inc(v_fst_6056_);
lean_dec_ref(v___x_6055_);
return v_fst_6056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___boxed(lean_object* v_comments_6057_, lean_object* v_whitespace_6058_){
_start:
{
lean_object* v_res_6059_; 
v_res_6059_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(v_comments_6057_, v_whitespace_6058_);
lean_dec_ref(v_whitespace_6058_);
lean_dec_ref(v_comments_6057_);
return v_res_6059_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0(lean_object* v_comments_6060_, lean_object* v_out_6061_, lean_object* v_inst_6062_, lean_object* v_a_6063_){
_start:
{
lean_object* v___x_6064_; 
v___x_6064_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_6060_, v_out_6061_, v_a_6063_);
return v___x_6064_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___boxed(lean_object* v_comments_6065_, lean_object* v_out_6066_, lean_object* v_inst_6067_, lean_object* v_a_6068_){
_start:
{
lean_object* v_res_6069_; 
v_res_6069_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0(v_comments_6065_, v_out_6066_, v_inst_6067_, v_a_6068_);
lean_dec(v_out_6066_);
lean_dec_ref(v_comments_6065_);
return v_res_6069_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2(lean_object* v_comments_6070_, lean_object* v_whitespace_6071_, lean_object* v_inst_6072_, lean_object* v_R_6073_, lean_object* v_a_6074_, lean_object* v_b_6075_, lean_object* v_c_6076_){
_start:
{
lean_object* v___x_6077_; 
v___x_6077_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6070_, v_whitespace_6071_, v_a_6074_, v_b_6075_);
return v___x_6077_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___boxed(lean_object* v_comments_6078_, lean_object* v_whitespace_6079_, lean_object* v_inst_6080_, lean_object* v_R_6081_, lean_object* v_a_6082_, lean_object* v_b_6083_, lean_object* v_c_6084_){
_start:
{
lean_object* v_res_6085_; 
v_res_6085_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2(v_comments_6078_, v_whitespace_6079_, v_inst_6080_, v_R_6081_, v_a_6082_, v_b_6083_, v_c_6084_);
lean_dec_ref(v_whitespace_6079_);
lean_dec_ref(v_comments_6078_);
return v_res_6085_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1(lean_object* v_00_u03b2_6086_, lean_object* v_a_6087_, lean_object* v_x_6088_){
_start:
{
uint8_t v___x_6089_; 
v___x_6089_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_6087_, v_x_6088_);
return v___x_6089_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___boxed(lean_object* v_00_u03b2_6090_, lean_object* v_a_6091_, lean_object* v_x_6092_){
_start:
{
uint8_t v_res_6093_; lean_object* v_r_6094_; 
v_res_6093_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1(v_00_u03b2_6090_, v_a_6091_, v_x_6092_);
lean_dec(v_x_6092_);
lean_dec(v_a_6091_);
v_r_6094_ = lean_box(v_res_6093_);
return v_r_6094_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2(lean_object* v_00_u03b2_6095_, lean_object* v_data_6096_){
_start:
{
lean_object* v___x_6097_; 
v___x_6097_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(v_data_6096_);
return v___x_6097_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_6098_, lean_object* v_i_6099_, lean_object* v_source_6100_, lean_object* v_target_6101_){
_start:
{
lean_object* v___x_6102_; 
v___x_6102_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(v_i_6099_, v_source_6100_, v_target_6101_);
return v___x_6102_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_6103_, lean_object* v_x_6104_, lean_object* v_x_6105_){
_start:
{
lean_object* v___x_6106_; 
v___x_6106_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(v_x_6104_, v_x_6105_);
return v___x_6106_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg(){
_start:
{
lean_object* v___x_6110_; 
v___x_6110_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___closed__0));
return v___x_6110_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___boxed(lean_object* v___dummy_6111_){
_start:
{
lean_object* v_res_6112_; 
v_res_6112_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg();
return v_res_6112_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0(void){
_start:
{
lean_object* v___x_6113_; 
v___x_6113_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg();
return v___x_6113_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0(lean_object* v_s_6114_){
_start:
{
lean_object* v___x_6115_; 
v___x_6115_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0);
return v___x_6115_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___boxed(lean_object* v_s_6116_){
_start:
{
lean_object* v_res_6117_; 
v_res_6117_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0(v_s_6116_);
lean_dec_ref(v_s_6116_);
return v_res_6117_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(size_t v_sz_6118_, size_t v_i_6119_, lean_object* v_bs_6120_){
_start:
{
uint8_t v___x_6121_; 
v___x_6121_ = lean_usize_dec_lt(v_i_6119_, v_sz_6118_);
if (v___x_6121_ == 0)
{
return v_bs_6120_;
}
else
{
lean_object* v_v_6122_; lean_object* v_rendered_6123_; lean_object* v___x_6124_; lean_object* v_bs_x27_6125_; size_t v___x_6126_; size_t v___x_6127_; lean_object* v___x_6128_; 
v_v_6122_ = lean_array_uget_borrowed(v_bs_6120_, v_i_6119_);
v_rendered_6123_ = lean_ctor_get(v_v_6122_, 0);
lean_inc_ref(v_rendered_6123_);
v___x_6124_ = lean_unsigned_to_nat(0u);
v_bs_x27_6125_ = lean_array_uset(v_bs_6120_, v_i_6119_, v___x_6124_);
v___x_6126_ = ((size_t)1ULL);
v___x_6127_ = lean_usize_add(v_i_6119_, v___x_6126_);
v___x_6128_ = lean_array_uset(v_bs_x27_6125_, v_i_6119_, v_rendered_6123_);
v_i_6119_ = v___x_6127_;
v_bs_6120_ = v___x_6128_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2___boxed(lean_object* v_sz_6130_, lean_object* v_i_6131_, lean_object* v_bs_6132_){
_start:
{
size_t v_sz_boxed_6133_; size_t v_i_boxed_6134_; lean_object* v_res_6135_; 
v_sz_boxed_6133_ = lean_unbox_usize(v_sz_6130_);
lean_dec(v_sz_6130_);
v_i_boxed_6134_ = lean_unbox_usize(v_i_6131_);
lean_dec(v_i_6131_);
v_res_6135_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(v_sz_boxed_6133_, v_i_boxed_6134_, v_bs_6132_);
return v_res_6135_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_6136_; lean_object* v___x_6137_; lean_object* v___x_6138_; 
v___x_6136_ = lean_box(0);
v___x_6137_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6138_, 0, v___x_6137_);
lean_ctor_set(v___x_6138_, 1, v___x_6136_);
return v___x_6138_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(lean_object* v_upperBound_6139_, lean_object* v_next_6140_, lean_object* v_upperBound_6141_, lean_object* v_a_6142_, lean_object* v_b_6143_){
_start:
{
uint8_t v___x_6144_; 
v___x_6144_ = lean_nat_dec_lt(v_a_6142_, v_upperBound_6139_);
if (v___x_6144_ == 0)
{
lean_dec(v_a_6142_);
return v_b_6143_;
}
else
{
lean_object* v_fst_6145_; lean_object* v___x_6147_; uint8_t v_isShared_6148_; uint8_t v_isSharedCheck_6159_; 
v_fst_6145_ = lean_ctor_get(v_b_6143_, 0);
v_isSharedCheck_6159_ = !lean_is_exclusive(v_b_6143_);
if (v_isSharedCheck_6159_ == 0)
{
lean_object* v_unused_6160_; 
v_unused_6160_ = lean_ctor_get(v_b_6143_, 1);
lean_dec(v_unused_6160_);
v___x_6147_ = v_b_6143_;
v_isShared_6148_ = v_isSharedCheck_6159_;
goto v_resetjp_6146_;
}
else
{
lean_inc(v_fst_6145_);
lean_dec(v_b_6143_);
v___x_6147_ = lean_box(0);
v_isShared_6148_ = v_isSharedCheck_6159_;
goto v_resetjp_6146_;
}
v_resetjp_6146_:
{
uint8_t v___x_6149_; lean_object* v___x_6150_; lean_object* v___x_6151_; lean_object* v___x_6152_; lean_object* v___x_6154_; 
v___x_6149_ = lean_nat_dec_lt(v_next_6140_, v_upperBound_6141_);
v___x_6150_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6151_ = lean_array_push(v_fst_6145_, v___x_6150_);
v___x_6152_ = lean_box(v___x_6149_);
if (v_isShared_6148_ == 0)
{
lean_ctor_set(v___x_6147_, 1, v___x_6152_);
lean_ctor_set(v___x_6147_, 0, v___x_6151_);
v___x_6154_ = v___x_6147_;
goto v_reusejp_6153_;
}
else
{
lean_object* v_reuseFailAlloc_6158_; 
v_reuseFailAlloc_6158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6158_, 0, v___x_6151_);
lean_ctor_set(v_reuseFailAlloc_6158_, 1, v___x_6152_);
v___x_6154_ = v_reuseFailAlloc_6158_;
goto v_reusejp_6153_;
}
v_reusejp_6153_:
{
lean_object* v___x_6155_; lean_object* v___x_6156_; 
v___x_6155_ = lean_unsigned_to_nat(1u);
v___x_6156_ = lean_nat_add(v_a_6142_, v___x_6155_);
lean_dec(v_a_6142_);
v_a_6142_ = v___x_6156_;
v_b_6143_ = v___x_6154_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___boxed(lean_object* v_upperBound_6161_, lean_object* v_next_6162_, lean_object* v_upperBound_6163_, lean_object* v_a_6164_, lean_object* v_b_6165_){
_start:
{
lean_object* v_res_6166_; 
v_res_6166_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v_upperBound_6161_, v_next_6162_, v_upperBound_6163_, v_a_6164_, v_b_6165_);
lean_dec(v_upperBound_6163_);
lean_dec(v_next_6162_);
lean_dec(v_upperBound_6161_);
return v_res_6166_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(lean_object* v_originalWhitespaceRange_6167_, lean_object* v_fst_6168_, lean_object* v_____r_6169_, uint8_t v_insertedAnyNewlines_6170_, lean_object* v_d_6171_){
_start:
{
lean_object* v___x_6172_; lean_object* v___x_6173_; lean_object* v___x_6174_; lean_object* v___x_6175_; lean_object* v___x_6176_; lean_object* v___x_6177_; 
v___x_6172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6172_, 0, v_originalWhitespaceRange_6167_);
v___x_6173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6173_, 0, v_d_6171_);
lean_ctor_set(v___x_6173_, 1, v___x_6172_);
v___x_6174_ = lean_array_push(v_fst_6168_, v___x_6173_);
v___x_6175_ = lean_box(v_insertedAnyNewlines_6170_);
v___x_6176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6176_, 0, v___x_6174_);
lean_ctor_set(v___x_6176_, 1, v___x_6175_);
v___x_6177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6177_, 0, v___x_6176_);
return v___x_6177_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0___boxed(lean_object* v_originalWhitespaceRange_6178_, lean_object* v_fst_6179_, lean_object* v_____r_6180_, lean_object* v_insertedAnyNewlines_6181_, lean_object* v_d_6182_){
_start:
{
uint8_t v_insertedAnyNewlines_boxed_6183_; lean_object* v_res_6184_; 
v_insertedAnyNewlines_boxed_6183_ = lean_unbox(v_insertedAnyNewlines_6181_);
v_res_6184_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(v_originalWhitespaceRange_6178_, v_fst_6179_, v_____r_6180_, v_insertedAnyNewlines_boxed_6183_, v_d_6182_);
return v_res_6184_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(lean_object* v_a_6185_, lean_object* v___x_6186_, lean_object* v___x_6187_, lean_object* v_a_6188_, lean_object* v_b_6189_){
_start:
{
lean_object* v_it_6191_; lean_object* v_startInclusive_6192_; lean_object* v_endExclusive_6193_; 
if (lean_obj_tag(v_a_6188_) == 0)
{
lean_object* v_currPos_6199_; lean_object* v_searcher_6200_; lean_object* v___x_6202_; uint8_t v_isShared_6203_; uint8_t v_isSharedCheck_6223_; 
v_currPos_6199_ = lean_ctor_get(v_a_6188_, 0);
v_searcher_6200_ = lean_ctor_get(v_a_6188_, 1);
v_isSharedCheck_6223_ = !lean_is_exclusive(v_a_6188_);
if (v_isSharedCheck_6223_ == 0)
{
v___x_6202_ = v_a_6188_;
v_isShared_6203_ = v_isSharedCheck_6223_;
goto v_resetjp_6201_;
}
else
{
lean_inc(v_searcher_6200_);
lean_inc(v_currPos_6199_);
lean_dec(v_a_6188_);
v___x_6202_ = lean_box(0);
v_isShared_6203_ = v_isSharedCheck_6223_;
goto v_resetjp_6201_;
}
v_resetjp_6201_:
{
uint8_t v_decide_6204_; 
v_decide_6204_ = lean_nat_dec_eq(v_searcher_6200_, v___x_6187_);
if (v_decide_6204_ == 0)
{
uint32_t v___x_6205_; uint32_t v___x_6206_; uint8_t v___x_6207_; 
v___x_6205_ = 10;
v___x_6206_ = lean_string_utf8_get_fast(v_a_6185_, v_searcher_6200_);
v___x_6207_ = lean_uint32_dec_eq(v___x_6206_, v___x_6205_);
if (v___x_6207_ == 0)
{
lean_object* v___x_6208_; lean_object* v___x_6210_; 
v___x_6208_ = lean_string_utf8_next_fast(v_a_6185_, v_searcher_6200_);
lean_dec(v_searcher_6200_);
if (v_isShared_6203_ == 0)
{
lean_ctor_set(v___x_6202_, 1, v___x_6208_);
v___x_6210_ = v___x_6202_;
goto v_reusejp_6209_;
}
else
{
lean_object* v_reuseFailAlloc_6212_; 
v_reuseFailAlloc_6212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6212_, 0, v_currPos_6199_);
lean_ctor_set(v_reuseFailAlloc_6212_, 1, v___x_6208_);
v___x_6210_ = v_reuseFailAlloc_6212_;
goto v_reusejp_6209_;
}
v_reusejp_6209_:
{
v_a_6188_ = v___x_6210_;
goto _start;
}
}
else
{
lean_object* v___x_6213_; lean_object* v___x_6214_; lean_object* v___x_6215_; lean_object* v_slice_6216_; lean_object* v_nextIt_6218_; 
v___x_6213_ = lean_string_utf8_next_fast(v_a_6185_, v_searcher_6200_);
v___x_6214_ = lean_nat_sub(v___x_6213_, v_searcher_6200_);
v___x_6215_ = lean_nat_add(v_searcher_6200_, v___x_6214_);
lean_dec(v___x_6214_);
v_slice_6216_ = l_String_Slice_subslice_x21(v___x_6186_, v_currPos_6199_, v_searcher_6200_);
lean_inc(v___x_6215_);
if (v_isShared_6203_ == 0)
{
lean_ctor_set(v___x_6202_, 1, v___x_6215_);
lean_ctor_set(v___x_6202_, 0, v___x_6215_);
v_nextIt_6218_ = v___x_6202_;
goto v_reusejp_6217_;
}
else
{
lean_object* v_reuseFailAlloc_6221_; 
v_reuseFailAlloc_6221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6221_, 0, v___x_6215_);
lean_ctor_set(v_reuseFailAlloc_6221_, 1, v___x_6215_);
v_nextIt_6218_ = v_reuseFailAlloc_6221_;
goto v_reusejp_6217_;
}
v_reusejp_6217_:
{
lean_object* v_startInclusive_6219_; lean_object* v_endExclusive_6220_; 
v_startInclusive_6219_ = lean_ctor_get(v_slice_6216_, 0);
lean_inc(v_startInclusive_6219_);
v_endExclusive_6220_ = lean_ctor_get(v_slice_6216_, 1);
lean_inc(v_endExclusive_6220_);
lean_dec_ref(v_slice_6216_);
v_it_6191_ = v_nextIt_6218_;
v_startInclusive_6192_ = v_startInclusive_6219_;
v_endExclusive_6193_ = v_endExclusive_6220_;
goto v___jp_6190_;
}
}
}
else
{
lean_object* v___x_6222_; 
lean_del_object(v___x_6202_);
lean_dec(v_searcher_6200_);
v___x_6222_ = lean_box(1);
lean_inc(v___x_6187_);
v_it_6191_ = v___x_6222_;
v_startInclusive_6192_ = v_currPos_6199_;
v_endExclusive_6193_ = v___x_6187_;
goto v___jp_6190_;
}
}
}
else
{
lean_dec(v___x_6187_);
lean_dec_ref(v_a_6185_);
return v_b_6189_;
}
v___jp_6190_:
{
lean_object* v___x_6194_; lean_object* v___x_6195_; lean_object* v___x_6196_; lean_object* v___x_6197_; 
lean_inc_ref(v_a_6185_);
v___x_6194_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6194_, 0, v_a_6185_);
lean_ctor_set(v___x_6194_, 1, v_startInclusive_6192_);
lean_ctor_set(v___x_6194_, 2, v_endExclusive_6193_);
v___x_6195_ = l_String_Slice_toString(v___x_6194_);
lean_dec_ref_known(v___x_6194_, 3);
v___x_6196_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_6195_);
v___x_6197_ = lean_array_push(v_b_6189_, v___x_6196_);
v_a_6188_ = v_it_6191_;
v_b_6189_ = v___x_6197_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg___boxed(lean_object* v_a_6224_, lean_object* v___x_6225_, lean_object* v___x_6226_, lean_object* v_a_6227_, lean_object* v_b_6228_){
_start:
{
lean_object* v_res_6229_; 
v_res_6229_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_a_6224_, v___x_6225_, v___x_6226_, v_a_6227_, v_b_6228_);
lean_dec_ref(v___x_6225_);
return v_res_6229_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(size_t v_sz_6230_, size_t v_i_6231_, lean_object* v_bs_6232_){
_start:
{
uint8_t v___x_6233_; 
v___x_6233_ = lean_usize_dec_lt(v_i_6231_, v_sz_6230_);
if (v___x_6233_ == 0)
{
return v_bs_6232_;
}
else
{
lean_object* v_v_6234_; lean_object* v___x_6235_; lean_object* v_bs_x27_6236_; lean_object* v___x_6237_; lean_object* v___x_6238_; lean_object* v___x_6239_; lean_object* v___x_6240_; lean_object* v___x_6241_; lean_object* v___x_6242_; lean_object* v___x_6243_; lean_object* v___x_6244_; size_t v___x_6245_; size_t v___x_6246_; lean_object* v___x_6247_; 
v_v_6234_ = lean_array_uget(v_bs_6232_, v_i_6231_);
v___x_6235_ = lean_unsigned_to_nat(0u);
v_bs_x27_6236_ = lean_array_uset(v_bs_6232_, v_i_6231_, v___x_6235_);
v___x_6237_ = lean_string_utf8_byte_size(v_v_6234_);
lean_inc(v_v_6234_);
v___x_6238_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6238_, 0, v_v_6234_);
lean_ctor_set(v___x_6238_, 1, v___x_6235_);
lean_ctor_set(v___x_6238_, 2, v___x_6237_);
v___x_6239_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0);
v___x_6240_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v___x_6241_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_v_6234_, v___x_6238_, v___x_6237_, v___x_6239_, v___x_6240_);
lean_dec_ref_known(v___x_6238_, 3);
v___x_6242_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_6243_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_6242_, v___x_6241_);
v___x_6244_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_6243_);
v___x_6245_ = ((size_t)1ULL);
v___x_6246_ = lean_usize_add(v_i_6231_, v___x_6245_);
v___x_6247_ = lean_array_uset(v_bs_x27_6236_, v_i_6231_, v___x_6244_);
v_i_6231_ = v___x_6246_;
v_bs_6232_ = v___x_6247_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg___boxed(lean_object* v_sz_6249_, lean_object* v_i_6250_, lean_object* v_bs_6251_){
_start:
{
size_t v_sz_boxed_6252_; size_t v_i_boxed_6253_; lean_object* v_res_6254_; 
v_sz_boxed_6252_ = lean_unbox_usize(v_sz_6249_);
lean_dec(v_sz_6249_);
v_i_boxed_6253_ = lean_unbox_usize(v_i_6250_);
lean_dec(v_i_6250_);
v_res_6254_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_boxed_6252_, v_i_boxed_6253_, v_bs_6251_);
return v_res_6254_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(lean_object* v_a_6255_, lean_object* v_x_6256_){
_start:
{
if (lean_obj_tag(v_x_6256_) == 0)
{
lean_object* v___x_6257_; 
v___x_6257_ = lean_box(0);
return v___x_6257_;
}
else
{
lean_object* v_key_6258_; lean_object* v_value_6259_; lean_object* v_tail_6260_; uint8_t v___x_6261_; 
v_key_6258_ = lean_ctor_get(v_x_6256_, 0);
v_value_6259_ = lean_ctor_get(v_x_6256_, 1);
v_tail_6260_ = lean_ctor_get(v_x_6256_, 2);
v___x_6261_ = lean_nat_dec_eq(v_key_6258_, v_a_6255_);
if (v___x_6261_ == 0)
{
v_x_6256_ = v_tail_6260_;
goto _start;
}
else
{
lean_object* v___x_6263_; 
lean_inc(v_value_6259_);
v___x_6263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6263_, 0, v_value_6259_);
return v___x_6263_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg___boxed(lean_object* v_a_6264_, lean_object* v_x_6265_){
_start:
{
lean_object* v_res_6266_; 
v_res_6266_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6264_, v_x_6265_);
lean_dec(v_x_6265_);
lean_dec(v_a_6264_);
return v_res_6266_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(lean_object* v_m_6267_, lean_object* v_a_6268_){
_start:
{
lean_object* v_buckets_6269_; lean_object* v___x_6270_; uint64_t v___x_6271_; uint64_t v___x_6272_; uint64_t v___x_6273_; uint64_t v_fold_6274_; uint64_t v___x_6275_; uint64_t v___x_6276_; uint64_t v___x_6277_; size_t v___x_6278_; size_t v___x_6279_; size_t v___x_6280_; size_t v___x_6281_; size_t v___x_6282_; lean_object* v___x_6283_; lean_object* v___x_6284_; 
v_buckets_6269_ = lean_ctor_get(v_m_6267_, 1);
v___x_6270_ = lean_array_get_size(v_buckets_6269_);
v___x_6271_ = lean_uint64_of_nat(v_a_6268_);
v___x_6272_ = 32ULL;
v___x_6273_ = lean_uint64_shift_right(v___x_6271_, v___x_6272_);
v_fold_6274_ = lean_uint64_xor(v___x_6271_, v___x_6273_);
v___x_6275_ = 16ULL;
v___x_6276_ = lean_uint64_shift_right(v_fold_6274_, v___x_6275_);
v___x_6277_ = lean_uint64_xor(v_fold_6274_, v___x_6276_);
v___x_6278_ = lean_uint64_to_usize(v___x_6277_);
v___x_6279_ = lean_usize_of_nat(v___x_6270_);
v___x_6280_ = ((size_t)1ULL);
v___x_6281_ = lean_usize_sub(v___x_6279_, v___x_6280_);
v___x_6282_ = lean_usize_land(v___x_6278_, v___x_6281_);
v___x_6283_ = lean_array_uget_borrowed(v_buckets_6269_, v___x_6282_);
v___x_6284_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6268_, v___x_6283_);
return v___x_6284_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg___boxed(lean_object* v_m_6285_, lean_object* v_a_6286_){
_start:
{
lean_object* v_res_6287_; 
v_res_6287_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_m_6285_, v_a_6286_);
lean_dec(v_a_6286_);
lean_dec_ref(v_m_6285_);
return v_res_6287_;
}
}
static uint8_t _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_6288_; uint8_t v___x_6289_; 
v___x_6288_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6289_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_6288_);
return v___x_6289_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(lean_object* v_upperBound_6290_, lean_object* v_comments_6291_, lean_object* v_numNewlinesBeforeComments_6292_, lean_object* v_a_6293_, lean_object* v_b_6294_){
_start:
{
lean_object* v___y_6296_; uint8_t v___x_6302_; lean_object* v___y_6304_; lean_object* v___y_6305_; 
v___x_6302_ = lean_nat_dec_lt(v_a_6293_, v_upperBound_6290_);
if (v___x_6302_ == 0)
{
lean_dec(v_a_6293_);
return v_b_6294_;
}
else
{
lean_object* v_fst_6309_; lean_object* v_snd_6310_; lean_object* v___x_6312_; uint8_t v_isShared_6313_; uint8_t v_isSharedCheck_6376_; 
v_fst_6309_ = lean_ctor_get(v_b_6294_, 0);
v_snd_6310_ = lean_ctor_get(v_b_6294_, 1);
v_isSharedCheck_6376_ = !lean_is_exclusive(v_b_6294_);
if (v_isSharedCheck_6376_ == 0)
{
v___x_6312_ = v_b_6294_;
v_isShared_6313_ = v_isSharedCheck_6376_;
goto v_resetjp_6311_;
}
else
{
lean_inc(v_snd_6310_);
lean_inc(v_fst_6309_);
lean_dec(v_b_6294_);
v___x_6312_ = lean_box(0);
v_isShared_6313_ = v_isSharedCheck_6376_;
goto v_resetjp_6311_;
}
v_resetjp_6311_:
{
lean_object* v___x_6314_; lean_object* v___y_6316_; lean_object* v___y_6350_; lean_object* v___y_6351_; lean_object* v___y_6354_; uint8_t v___y_6357_; lean_object* v___y_6358_; uint8_t v___y_6362_; lean_object* v___y_6363_; uint8_t v___y_6367_; uint8_t v_insertedAnyNewlines_6370_; uint8_t v___x_6371_; 
v___x_6314_ = lean_unsigned_to_nat(0u);
v_insertedAnyNewlines_6370_ = 0;
v___x_6371_ = lean_nat_dec_eq(v_a_6293_, v___x_6314_);
if (v___x_6371_ == 0)
{
lean_object* v___x_6372_; lean_object* v___x_6373_; lean_object* v___x_6374_; uint8_t v_kind_6375_; 
v___x_6372_ = lean_unsigned_to_nat(1u);
v___x_6373_ = lean_nat_sub(v_a_6293_, v___x_6372_);
v___x_6374_ = lean_array_fget_borrowed(v_comments_6291_, v___x_6373_);
lean_dec(v___x_6373_);
v_kind_6375_ = lean_ctor_get_uint8(v___x_6374_, sizeof(void*)*3);
if (v_kind_6375_ == 1)
{
v___y_6367_ = v___x_6302_;
goto v___jp_6366_;
}
else
{
v___y_6367_ = v_insertedAnyNewlines_6370_;
goto v___jp_6366_;
}
}
else
{
v___y_6367_ = v_insertedAnyNewlines_6370_;
goto v___jp_6366_;
}
v___jp_6315_:
{
lean_object* v___x_6318_; 
if (v_isShared_6313_ == 0)
{
v___x_6318_ = v___x_6312_;
goto v_reusejp_6317_;
}
else
{
lean_object* v_reuseFailAlloc_6348_; 
v_reuseFailAlloc_6348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6348_, 0, v_fst_6309_);
lean_ctor_set(v_reuseFailAlloc_6348_, 1, v_snd_6310_);
v___x_6318_ = v_reuseFailAlloc_6348_;
goto v_reusejp_6317_;
}
v_reusejp_6317_:
{
lean_object* v___x_6319_; lean_object* v_fst_6320_; lean_object* v_snd_6321_; lean_object* v___x_6322_; lean_object* v___x_6323_; size_t v_sz_6324_; size_t v___x_6325_; lean_object* v___x_6326_; size_t v_sz_6327_; uint8_t v_kind_6328_; lean_object* v_originalWhitespaceRange_6329_; lean_object* v___x_6330_; lean_object* v___f_6331_; lean_object* v___x_6332_; lean_object* v___x_6333_; 
v___x_6319_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v___y_6316_, v_a_6293_, v_upperBound_6290_, v___x_6314_, v___x_6318_);
lean_dec(v___y_6316_);
v_fst_6320_ = lean_ctor_get(v___x_6319_, 0);
lean_inc_n(v_fst_6320_, 2);
v_snd_6321_ = lean_ctor_get(v___x_6319_, 1);
lean_inc(v_snd_6321_);
lean_dec_ref(v___x_6319_);
v___x_6322_ = lean_array_fget_borrowed(v_comments_6291_, v_a_6293_);
lean_inc(v___x_6322_);
v___x_6323_ = l_Lean_Fmt_Comment_render(v___x_6322_);
v_sz_6324_ = lean_array_size(v___x_6323_);
v___x_6325_ = ((size_t)0ULL);
v___x_6326_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(v_sz_6324_, v___x_6325_, v___x_6323_);
v_sz_6327_ = lean_array_size(v___x_6326_);
v_kind_6328_ = lean_ctor_get_uint8(v___x_6322_, sizeof(void*)*3);
v_originalWhitespaceRange_6329_ = lean_ctor_get(v___x_6322_, 1);
v___x_6330_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_6327_, v___x_6325_, v___x_6326_);
lean_inc_ref(v_originalWhitespaceRange_6329_);
v___f_6331_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_6331_, 0, v_originalWhitespaceRange_6329_);
lean_closure_set(v___f_6331_, 1, v_fst_6320_);
v___x_6332_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_6330_);
v___x_6333_ = l_Lean_Fmt_TaggedDoc_free(v___x_6332_);
if (v_kind_6328_ == 0)
{
lean_object* v___x_6334_; uint8_t v___x_6335_; 
lean_dec(v_snd_6321_);
lean_dec(v_fst_6320_);
v___x_6334_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6335_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_6333_);
if (v___x_6335_ == 0)
{
uint8_t v___x_6336_; 
v___x_6336_ = lean_uint8_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0);
if (v___x_6336_ == 0)
{
lean_object* v_doc_6337_; lean_object* v_doc_6338_; uint8_t v___x_6339_; 
v_doc_6337_ = lean_ctor_get(v___x_6333_, 0);
lean_inc(v_doc_6337_);
lean_dec_ref(v___x_6333_);
v_doc_6338_ = lean_ctor_get(v___x_6334_, 0);
v___x_6339_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_6337_);
if (v___x_6339_ == 0)
{
uint8_t v___x_6340_; 
v___x_6340_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_6338_);
if (v___x_6340_ == 0)
{
lean_object* v___x_6341_; lean_object* v___x_6342_; 
lean_inc(v_doc_6338_);
v___x_6341_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_6337_, v_doc_6338_);
v___x_6342_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_6341_);
v___y_6304_ = v___f_6331_;
v___y_6305_ = v___x_6342_;
goto v___jp_6303_;
}
else
{
lean_object* v___x_6343_; 
v___x_6343_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_6337_);
v___y_6304_ = v___f_6331_;
v___y_6305_ = v___x_6343_;
goto v___jp_6303_;
}
}
else
{
lean_object* v___x_6344_; 
lean_dec(v_doc_6337_);
lean_inc(v_doc_6338_);
v___x_6344_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_6338_);
v___y_6304_ = v___f_6331_;
v___y_6305_ = v___x_6344_;
goto v___jp_6303_;
}
}
else
{
v___y_6304_ = v___f_6331_;
v___y_6305_ = v___x_6333_;
goto v___jp_6303_;
}
}
else
{
lean_dec_ref(v___x_6333_);
v___y_6304_ = v___f_6331_;
v___y_6305_ = v___x_6334_;
goto v___jp_6303_;
}
}
else
{
lean_object* v___x_6345_; uint8_t v___x_6346_; lean_object* v___x_6347_; 
lean_dec_ref(v___f_6331_);
v___x_6345_ = lean_box(0);
v___x_6346_ = lean_unbox(v_snd_6321_);
lean_dec(v_snd_6321_);
lean_inc_ref(v_originalWhitespaceRange_6329_);
v___x_6347_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(v_originalWhitespaceRange_6329_, v_fst_6320_, v___x_6345_, v___x_6346_, v___x_6333_);
v___y_6296_ = v___x_6347_;
goto v___jp_6295_;
}
}
}
v___jp_6349_:
{
uint8_t v___x_6352_; 
v___x_6352_ = lean_nat_dec_le(v___y_6350_, v___y_6351_);
if (v___x_6352_ == 0)
{
lean_dec(v___y_6350_);
v___y_6316_ = v___y_6351_;
goto v___jp_6315_;
}
else
{
lean_dec(v___y_6351_);
v___y_6316_ = v___y_6350_;
goto v___jp_6315_;
}
}
v___jp_6353_:
{
lean_object* v___x_6355_; 
v___x_6355_ = lean_unsigned_to_nat(2u);
v___y_6350_ = v___y_6354_;
v___y_6351_ = v___x_6355_;
goto v___jp_6349_;
}
v___jp_6356_:
{
uint8_t v___x_6359_; 
v___x_6359_ = lean_nat_dec_eq(v_a_6293_, v___x_6314_);
if (v___x_6359_ == 0)
{
if (v___y_6357_ == 0)
{
lean_object* v___x_6360_; 
v___x_6360_ = lean_unsigned_to_nat(1u);
v___y_6350_ = v___y_6358_;
v___y_6351_ = v___x_6360_;
goto v___jp_6349_;
}
else
{
v___y_6354_ = v___y_6358_;
goto v___jp_6353_;
}
}
else
{
v___y_6354_ = v___y_6358_;
goto v___jp_6353_;
}
}
v___jp_6361_:
{
if (v___y_6362_ == 0)
{
v___y_6357_ = v___y_6362_;
v___y_6358_ = v___y_6363_;
goto v___jp_6356_;
}
else
{
lean_object* v___x_6364_; uint8_t v___x_6365_; 
v___x_6364_ = lean_unsigned_to_nat(1u);
v___x_6365_ = lean_nat_dec_le(v___y_6363_, v___x_6364_);
if (v___x_6365_ == 0)
{
v___y_6357_ = v___y_6362_;
v___y_6358_ = v___y_6363_;
goto v___jp_6356_;
}
else
{
lean_dec(v___y_6363_);
v___y_6357_ = v___y_6362_;
v___y_6358_ = v___x_6364_;
goto v___jp_6356_;
}
}
}
v___jp_6366_:
{
lean_object* v___x_6368_; 
v___x_6368_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_numNewlinesBeforeComments_6292_, v_a_6293_);
if (lean_obj_tag(v___x_6368_) == 0)
{
v___y_6362_ = v___y_6367_;
v___y_6363_ = v___x_6314_;
goto v___jp_6361_;
}
else
{
lean_object* v_val_6369_; 
v_val_6369_ = lean_ctor_get(v___x_6368_, 0);
lean_inc(v_val_6369_);
lean_dec_ref_known(v___x_6368_, 1);
v___y_6362_ = v___y_6367_;
v___y_6363_ = v_val_6369_;
goto v___jp_6361_;
}
}
}
}
v___jp_6295_:
{
if (lean_obj_tag(v___y_6296_) == 0)
{
lean_object* v_a_6297_; 
lean_dec(v_a_6293_);
v_a_6297_ = lean_ctor_get(v___y_6296_, 0);
lean_inc(v_a_6297_);
lean_dec_ref_known(v___y_6296_, 1);
return v_a_6297_;
}
else
{
lean_object* v_a_6298_; lean_object* v___x_6299_; lean_object* v___x_6300_; 
v_a_6298_ = lean_ctor_get(v___y_6296_, 0);
lean_inc(v_a_6298_);
lean_dec_ref_known(v___y_6296_, 1);
v___x_6299_ = lean_unsigned_to_nat(1u);
v___x_6300_ = lean_nat_add(v_a_6293_, v___x_6299_);
lean_dec(v_a_6293_);
v_a_6293_ = v___x_6300_;
v_b_6294_ = v_a_6298_;
goto _start;
}
}
v___jp_6303_:
{
lean_object* v___x_6306_; lean_object* v___x_6307_; lean_object* v___x_6308_; 
v___x_6306_ = lean_box(0);
v___x_6307_ = lean_box(v___x_6302_);
v___x_6308_ = lean_apply_3(v___y_6304_, v___x_6306_, v___x_6307_, v___y_6305_);
v___y_6296_ = v___x_6308_;
goto v___jp_6295_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___boxed(lean_object* v_upperBound_6377_, lean_object* v_comments_6378_, lean_object* v_numNewlinesBeforeComments_6379_, lean_object* v_a_6380_, lean_object* v_b_6381_){
_start:
{
lean_object* v_res_6382_; 
v_res_6382_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v_upperBound_6377_, v_comments_6378_, v_numNewlinesBeforeComments_6379_, v_a_6380_, v_b_6381_);
lean_dec_ref(v_numNewlinesBeforeComments_6379_);
lean_dec_ref(v_comments_6378_);
lean_dec(v_upperBound_6377_);
return v_res_6382_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(lean_object* v_upperBound_6383_, lean_object* v_a_6384_, lean_object* v_b_6385_){
_start:
{
uint8_t v___x_6386_; 
v___x_6386_ = lean_nat_dec_lt(v_a_6384_, v_upperBound_6383_);
if (v___x_6386_ == 0)
{
lean_dec(v_a_6384_);
return v_b_6385_;
}
else
{
lean_object* v_fst_6387_; lean_object* v___x_6389_; uint8_t v_isShared_6390_; uint8_t v_isSharedCheck_6400_; 
v_fst_6387_ = lean_ctor_get(v_b_6385_, 0);
v_isSharedCheck_6400_ = !lean_is_exclusive(v_b_6385_);
if (v_isSharedCheck_6400_ == 0)
{
lean_object* v_unused_6401_; 
v_unused_6401_ = lean_ctor_get(v_b_6385_, 1);
lean_dec(v_unused_6401_);
v___x_6389_ = v_b_6385_;
v_isShared_6390_ = v_isSharedCheck_6400_;
goto v_resetjp_6388_;
}
else
{
lean_inc(v_fst_6387_);
lean_dec(v_b_6385_);
v___x_6389_ = lean_box(0);
v_isShared_6390_ = v_isSharedCheck_6400_;
goto v_resetjp_6388_;
}
v_resetjp_6388_:
{
lean_object* v___x_6391_; lean_object* v___x_6392_; lean_object* v___x_6393_; lean_object* v___x_6395_; 
v___x_6391_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6392_ = lean_array_push(v_fst_6387_, v___x_6391_);
v___x_6393_ = lean_box(v___x_6386_);
if (v_isShared_6390_ == 0)
{
lean_ctor_set(v___x_6389_, 1, v___x_6393_);
lean_ctor_set(v___x_6389_, 0, v___x_6392_);
v___x_6395_ = v___x_6389_;
goto v_reusejp_6394_;
}
else
{
lean_object* v_reuseFailAlloc_6399_; 
v_reuseFailAlloc_6399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6399_, 0, v___x_6392_);
lean_ctor_set(v_reuseFailAlloc_6399_, 1, v___x_6393_);
v___x_6395_ = v_reuseFailAlloc_6399_;
goto v_reusejp_6394_;
}
v_reusejp_6394_:
{
lean_object* v___x_6396_; lean_object* v___x_6397_; 
v___x_6396_ = lean_unsigned_to_nat(1u);
v___x_6397_ = lean_nat_add(v_a_6384_, v___x_6396_);
lean_dec(v_a_6384_);
v_a_6384_ = v___x_6397_;
v_b_6385_ = v___x_6395_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg___boxed(lean_object* v_upperBound_6402_, lean_object* v_a_6403_, lean_object* v_b_6404_){
_start:
{
lean_object* v_res_6405_; 
v_res_6405_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v_upperBound_6402_, v_a_6403_, v_b_6404_);
lean_dec(v_upperBound_6402_);
return v_res_6405_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(lean_object* v_as_6406_, size_t v_i_6407_, size_t v_stop_6408_, lean_object* v_b_6409_){
_start:
{
lean_object* v___y_6411_; uint8_t v___x_6415_; 
v___x_6415_ = lean_usize_dec_eq(v_i_6407_, v_stop_6408_);
if (v___x_6415_ == 0)
{
lean_object* v___x_6416_; uint8_t v_placement_6417_; 
v___x_6416_ = lean_array_uget_borrowed(v_as_6406_, v_i_6407_);
v_placement_6417_ = lean_ctor_get_uint8(v___x_6416_, sizeof(void*)*3 + 1);
if (v_placement_6417_ == 0)
{
v___y_6411_ = v_b_6409_;
goto v___jp_6410_;
}
else
{
lean_object* v___x_6418_; 
lean_inc(v___x_6416_);
v___x_6418_ = lean_array_push(v_b_6409_, v___x_6416_);
v___y_6411_ = v___x_6418_;
goto v___jp_6410_;
}
}
else
{
return v_b_6409_;
}
v___jp_6410_:
{
size_t v___x_6412_; size_t v___x_6413_; 
v___x_6412_ = ((size_t)1ULL);
v___x_6413_ = lean_usize_add(v_i_6407_, v___x_6412_);
v_i_6407_ = v___x_6413_;
v_b_6409_ = v___y_6411_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8___boxed(lean_object* v_as_6419_, lean_object* v_i_6420_, lean_object* v_stop_6421_, lean_object* v_b_6422_){
_start:
{
size_t v_i_boxed_6423_; size_t v_stop_boxed_6424_; lean_object* v_res_6425_; 
v_i_boxed_6423_ = lean_unbox_usize(v_i_6420_);
lean_dec(v_i_6420_);
v_stop_boxed_6424_ = lean_unbox_usize(v_stop_6421_);
lean_dec(v_stop_6421_);
v_res_6425_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v_as_6419_, v_i_boxed_6423_, v_stop_boxed_6424_, v_b_6422_);
lean_dec_ref(v_as_6419_);
return v_res_6425_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(lean_object* v_comments_6432_, lean_object* v_whitespace_6433_, uint8_t v_isLeading_6434_){
_start:
{
lean_object* v___x_6435_; lean_object* v___x_6436_; lean_object* v___y_6438_; lean_object* v___y_6439_; lean_object* v___y_6440_; lean_object* v___y_6453_; lean_object* v___y_6454_; lean_object* v___y_6455_; lean_object* v___y_6456_; lean_object* v___x_6458_; lean_object* v___y_6460_; uint8_t v___y_6461_; lean_object* v___y_6462_; lean_object* v___y_6463_; lean_object* v___y_6469_; uint8_t v___y_6470_; lean_object* v___y_6471_; lean_object* v___y_6472_; lean_object* v___y_6476_; lean_object* v___y_6477_; lean_object* v___y_6478_; uint8_t v___y_6479_; lean_object* v___y_6483_; lean_object* v___x_6496_; uint8_t v___x_6497_; 
v___x_6435_ = l_Lean_Fmt_instInhabitedComment_default;
v___x_6436_ = lean_unsigned_to_nat(0u);
v___x_6458_ = lean_array_get_size(v_comments_6432_);
v___x_6496_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1));
v___x_6497_ = lean_nat_dec_lt(v___x_6436_, v___x_6458_);
if (v___x_6497_ == 0)
{
v___y_6483_ = v___x_6496_;
goto v___jp_6482_;
}
else
{
size_t v___x_6498_; size_t v___x_6499_; lean_object* v___x_6500_; 
v___x_6498_ = ((size_t)0ULL);
v___x_6499_ = lean_usize_of_nat(v___x_6458_);
v___x_6500_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v_comments_6432_, v___x_6498_, v___x_6499_, v___x_6496_);
v___y_6483_ = v___x_6500_;
goto v___jp_6482_;
}
v___jp_6437_:
{
lean_object* v___x_6441_; lean_object* v___x_6442_; lean_object* v_fst_6443_; lean_object* v_snd_6444_; lean_object* v___x_6446_; uint8_t v_isShared_6447_; uint8_t v_isSharedCheck_6451_; 
v___x_6441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6441_, 0, v___y_6438_);
lean_ctor_set(v___x_6441_, 1, v___y_6439_);
v___x_6442_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v___y_6440_, v___x_6436_, v___x_6441_);
lean_dec(v___y_6440_);
v_fst_6443_ = lean_ctor_get(v___x_6442_, 0);
v_snd_6444_ = lean_ctor_get(v___x_6442_, 1);
v_isSharedCheck_6451_ = !lean_is_exclusive(v___x_6442_);
if (v_isSharedCheck_6451_ == 0)
{
v___x_6446_ = v___x_6442_;
v_isShared_6447_ = v_isSharedCheck_6451_;
goto v_resetjp_6445_;
}
else
{
lean_inc(v_snd_6444_);
lean_inc(v_fst_6443_);
lean_dec(v___x_6442_);
v___x_6446_ = lean_box(0);
v_isShared_6447_ = v_isSharedCheck_6451_;
goto v_resetjp_6445_;
}
v_resetjp_6445_:
{
lean_object* v___x_6449_; 
if (v_isShared_6447_ == 0)
{
v___x_6449_ = v___x_6446_;
goto v_reusejp_6448_;
}
else
{
lean_object* v_reuseFailAlloc_6450_; 
v_reuseFailAlloc_6450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6450_, 0, v_fst_6443_);
lean_ctor_set(v_reuseFailAlloc_6450_, 1, v_snd_6444_);
v___x_6449_ = v_reuseFailAlloc_6450_;
goto v_reusejp_6448_;
}
v_reusejp_6448_:
{
return v___x_6449_;
}
}
}
v___jp_6452_:
{
uint8_t v___x_6457_; 
v___x_6457_ = lean_nat_dec_le(v___y_6454_, v___y_6456_);
if (v___x_6457_ == 0)
{
lean_dec(v___y_6454_);
v___y_6438_ = v___y_6453_;
v___y_6439_ = v___y_6455_;
v___y_6440_ = v___y_6456_;
goto v___jp_6437_;
}
else
{
lean_dec(v___y_6456_);
v___y_6438_ = v___y_6453_;
v___y_6439_ = v___y_6455_;
v___y_6440_ = v___y_6454_;
goto v___jp_6437_;
}
}
v___jp_6459_:
{
uint8_t v___x_6464_; 
v___x_6464_ = lean_nat_dec_eq(v___x_6458_, v___x_6436_);
if (v___x_6464_ == 0)
{
if (v___y_6461_ == 0)
{
lean_object* v___x_6465_; 
v___x_6465_ = lean_unsigned_to_nat(1u);
v___y_6453_ = v___y_6460_;
v___y_6454_ = v___y_6463_;
v___y_6455_ = v___y_6462_;
v___y_6456_ = v___x_6465_;
goto v___jp_6452_;
}
else
{
lean_object* v___x_6466_; 
v___x_6466_ = lean_unsigned_to_nat(2u);
v___y_6453_ = v___y_6460_;
v___y_6454_ = v___y_6463_;
v___y_6455_ = v___y_6462_;
v___y_6456_ = v___x_6466_;
goto v___jp_6452_;
}
}
else
{
if (v_isLeading_6434_ == 0)
{
lean_object* v___x_6467_; 
v___x_6467_ = lean_unsigned_to_nat(2u);
v___y_6453_ = v___y_6460_;
v___y_6454_ = v___y_6463_;
v___y_6455_ = v___y_6462_;
v___y_6456_ = v___x_6467_;
goto v___jp_6452_;
}
else
{
v___y_6453_ = v___y_6460_;
v___y_6454_ = v___y_6463_;
v___y_6455_ = v___y_6462_;
v___y_6456_ = v___x_6436_;
goto v___jp_6452_;
}
}
}
v___jp_6468_:
{
if (v___y_6470_ == 0)
{
v___y_6460_ = v___y_6469_;
v___y_6461_ = v___y_6470_;
v___y_6462_ = v___y_6471_;
v___y_6463_ = v___y_6472_;
goto v___jp_6459_;
}
else
{
lean_object* v___x_6473_; uint8_t v___x_6474_; 
v___x_6473_ = lean_unsigned_to_nat(1u);
v___x_6474_ = lean_nat_dec_le(v___y_6472_, v___x_6473_);
if (v___x_6474_ == 0)
{
v___y_6460_ = v___y_6469_;
v___y_6461_ = v___y_6470_;
v___y_6462_ = v___y_6471_;
v___y_6463_ = v___y_6472_;
goto v___jp_6459_;
}
else
{
lean_dec(v___y_6472_);
v___y_6460_ = v___y_6469_;
v___y_6461_ = v___y_6470_;
v___y_6462_ = v___y_6471_;
v___y_6463_ = v___x_6473_;
goto v___jp_6459_;
}
}
}
v___jp_6475_:
{
lean_object* v___x_6480_; 
v___x_6480_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v___y_6477_, v___x_6458_);
lean_dec_ref(v___y_6477_);
if (lean_obj_tag(v___x_6480_) == 0)
{
v___y_6469_ = v___y_6476_;
v___y_6470_ = v___y_6479_;
v___y_6471_ = v___y_6478_;
v___y_6472_ = v___x_6436_;
goto v___jp_6468_;
}
else
{
lean_object* v_val_6481_; 
v_val_6481_ = lean_ctor_get(v___x_6480_, 0);
lean_inc(v_val_6481_);
lean_dec_ref_known(v___x_6480_, 1);
v___y_6469_ = v___y_6476_;
v___y_6470_ = v___y_6479_;
v___y_6471_ = v___y_6478_;
v___y_6472_ = v_val_6481_;
goto v___jp_6468_;
}
}
v___jp_6482_:
{
lean_object* v_numNewlinesBeforeComments_6484_; uint8_t v_insertedAnyNewlines_6485_; lean_object* v___x_6486_; lean_object* v___x_6487_; lean_object* v_fst_6488_; lean_object* v_snd_6489_; uint8_t v___x_6490_; 
v_numNewlinesBeforeComments_6484_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(v___y_6483_, v_whitespace_6433_);
lean_dec_ref(v___y_6483_);
v_insertedAnyNewlines_6485_ = 0;
v___x_6486_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__0));
v___x_6487_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v___x_6458_, v_comments_6432_, v_numNewlinesBeforeComments_6484_, v___x_6436_, v___x_6486_);
v_fst_6488_ = lean_ctor_get(v___x_6487_, 0);
lean_inc(v_fst_6488_);
v_snd_6489_ = lean_ctor_get(v___x_6487_, 1);
lean_inc(v_snd_6489_);
lean_dec_ref(v___x_6487_);
v___x_6490_ = lean_nat_dec_eq(v___x_6458_, v___x_6436_);
if (v___x_6490_ == 0)
{
lean_object* v___x_6491_; lean_object* v___x_6492_; lean_object* v___x_6493_; uint8_t v_kind_6494_; 
v___x_6491_ = lean_unsigned_to_nat(1u);
v___x_6492_ = lean_nat_sub(v___x_6458_, v___x_6491_);
v___x_6493_ = lean_array_get_borrowed(v___x_6435_, v_comments_6432_, v___x_6492_);
lean_dec(v___x_6492_);
v_kind_6494_ = lean_ctor_get_uint8(v___x_6493_, sizeof(void*)*3);
if (v_kind_6494_ == 1)
{
uint8_t v___x_6495_; 
v___x_6495_ = 1;
v___y_6476_ = v_fst_6488_;
v___y_6477_ = v_numNewlinesBeforeComments_6484_;
v___y_6478_ = v_snd_6489_;
v___y_6479_ = v___x_6495_;
goto v___jp_6475_;
}
else
{
v___y_6476_ = v_fst_6488_;
v___y_6477_ = v_numNewlinesBeforeComments_6484_;
v___y_6478_ = v_snd_6489_;
v___y_6479_ = v_insertedAnyNewlines_6485_;
goto v___jp_6475_;
}
}
else
{
v___y_6476_ = v_fst_6488_;
v___y_6477_ = v_numNewlinesBeforeComments_6484_;
v___y_6478_ = v_snd_6489_;
v___y_6479_ = v_insertedAnyNewlines_6485_;
goto v___jp_6475_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___boxed(lean_object* v_comments_6501_, lean_object* v_whitespace_6502_, lean_object* v_isLeading_6503_){
_start:
{
uint8_t v_isLeading_boxed_6504_; lean_object* v_res_6505_; 
v_isLeading_boxed_6504_ = lean_unbox(v_isLeading_6503_);
v_res_6505_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v_comments_6501_, v_whitespace_6502_, v_isLeading_boxed_6504_);
lean_dec_ref(v_whitespace_6502_);
lean_dec_ref(v_comments_6501_);
return v_res_6505_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1(lean_object* v_a_6506_, lean_object* v___x_6507_, lean_object* v___x_6508_, lean_object* v_inst_6509_, lean_object* v_R_6510_, lean_object* v_a_6511_, lean_object* v_b_6512_){
_start:
{
lean_object* v___x_6513_; 
v___x_6513_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_a_6506_, v___x_6507_, v___x_6508_, v_a_6511_, v_b_6512_);
return v___x_6513_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___boxed(lean_object* v_a_6514_, lean_object* v___x_6515_, lean_object* v___x_6516_, lean_object* v_inst_6517_, lean_object* v_R_6518_, lean_object* v_a_6519_, lean_object* v_b_6520_){
_start:
{
lean_object* v_res_6521_; 
v_res_6521_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1(v_a_6514_, v___x_6515_, v___x_6516_, v_inst_6517_, v_R_6518_, v_a_6519_, v_b_6520_);
lean_dec_ref(v___x_6515_);
return v_res_6521_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3(lean_object* v_as_6522_, size_t v_sz_6523_, size_t v_i_6524_, lean_object* v_bs_6525_){
_start:
{
lean_object* v___x_6526_; 
v___x_6526_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_6523_, v_i_6524_, v_bs_6525_);
return v___x_6526_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___boxed(lean_object* v_as_6527_, lean_object* v_sz_6528_, lean_object* v_i_6529_, lean_object* v_bs_6530_){
_start:
{
size_t v_sz_boxed_6531_; size_t v_i_boxed_6532_; lean_object* v_res_6533_; 
v_sz_boxed_6531_ = lean_unbox_usize(v_sz_6528_);
lean_dec(v_sz_6528_);
v_i_boxed_6532_ = lean_unbox_usize(v_i_6529_);
lean_dec(v_i_6529_);
v_res_6533_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3(v_as_6527_, v_sz_boxed_6531_, v_i_boxed_6532_, v_bs_6530_);
lean_dec_ref(v_as_6527_);
return v_res_6533_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4(lean_object* v_upperBound_6534_, lean_object* v_next_6535_, lean_object* v_upperBound_6536_, lean_object* v_inst_6537_, lean_object* v_R_6538_, lean_object* v_a_6539_, lean_object* v_b_6540_, lean_object* v_c_6541_){
_start:
{
lean_object* v___x_6542_; 
v___x_6542_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v_upperBound_6534_, v_next_6535_, v_upperBound_6536_, v_a_6539_, v_b_6540_);
return v___x_6542_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___boxed(lean_object* v_upperBound_6543_, lean_object* v_next_6544_, lean_object* v_upperBound_6545_, lean_object* v_inst_6546_, lean_object* v_R_6547_, lean_object* v_a_6548_, lean_object* v_b_6549_, lean_object* v_c_6550_){
_start:
{
lean_object* v_res_6551_; 
v_res_6551_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4(v_upperBound_6543_, v_next_6544_, v_upperBound_6545_, v_inst_6546_, v_R_6547_, v_a_6548_, v_b_6549_, v_c_6550_);
lean_dec(v_upperBound_6545_);
lean_dec(v_next_6544_);
lean_dec(v_upperBound_6543_);
return v_res_6551_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5(lean_object* v_00_u03b2_6552_, lean_object* v_m_6553_, lean_object* v_a_6554_){
_start:
{
lean_object* v___x_6555_; 
v___x_6555_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_m_6553_, v_a_6554_);
return v___x_6555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___boxed(lean_object* v_00_u03b2_6556_, lean_object* v_m_6557_, lean_object* v_a_6558_){
_start:
{
lean_object* v_res_6559_; 
v_res_6559_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5(v_00_u03b2_6556_, v_m_6557_, v_a_6558_);
lean_dec(v_a_6558_);
lean_dec_ref(v_m_6557_);
return v_res_6559_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6(lean_object* v_upperBound_6560_, lean_object* v_inst_6561_, lean_object* v_R_6562_, lean_object* v_a_6563_, lean_object* v_b_6564_, lean_object* v_c_6565_){
_start:
{
lean_object* v___x_6566_; 
v___x_6566_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v_upperBound_6560_, v_a_6563_, v_b_6564_);
return v___x_6566_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___boxed(lean_object* v_upperBound_6567_, lean_object* v_inst_6568_, lean_object* v_R_6569_, lean_object* v_a_6570_, lean_object* v_b_6571_, lean_object* v_c_6572_){
_start:
{
lean_object* v_res_6573_; 
v_res_6573_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6(v_upperBound_6567_, v_inst_6568_, v_R_6569_, v_a_6570_, v_b_6571_, v_c_6572_);
lean_dec(v_upperBound_6567_);
return v_res_6573_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7(lean_object* v_upperBound_6574_, lean_object* v_comments_6575_, lean_object* v_numNewlinesBeforeComments_6576_, lean_object* v_inst_6577_, lean_object* v_R_6578_, lean_object* v_a_6579_, lean_object* v_b_6580_, lean_object* v_c_6581_){
_start:
{
lean_object* v___x_6582_; 
v___x_6582_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v_upperBound_6574_, v_comments_6575_, v_numNewlinesBeforeComments_6576_, v_a_6579_, v_b_6580_);
return v___x_6582_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___boxed(lean_object* v_upperBound_6583_, lean_object* v_comments_6584_, lean_object* v_numNewlinesBeforeComments_6585_, lean_object* v_inst_6586_, lean_object* v_R_6587_, lean_object* v_a_6588_, lean_object* v_b_6589_, lean_object* v_c_6590_){
_start:
{
lean_object* v_res_6591_; 
v_res_6591_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7(v_upperBound_6583_, v_comments_6584_, v_numNewlinesBeforeComments_6585_, v_inst_6586_, v_R_6587_, v_a_6588_, v_b_6589_, v_c_6590_);
lean_dec_ref(v_numNewlinesBeforeComments_6585_);
lean_dec_ref(v_comments_6584_);
lean_dec(v_upperBound_6583_);
return v_res_6591_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5(lean_object* v_00_u03b2_6592_, lean_object* v_a_6593_, lean_object* v_x_6594_){
_start:
{
lean_object* v___x_6595_; 
v___x_6595_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6593_, v_x_6594_);
return v___x_6595_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___boxed(lean_object* v_00_u03b2_6596_, lean_object* v_a_6597_, lean_object* v_x_6598_){
_start:
{
lean_object* v_res_6599_; 
v_res_6599_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5(v_00_u03b2_6596_, v_a_6597_, v_x_6598_);
lean_dec(v_x_6598_);
lean_dec(v_a_6597_);
return v_res_6599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0(lean_object* v_leadingTk_6602_, lean_object* v_leading_6603_, lean_object* v___y_6604_, lean_object* v___y_6605_){
_start:
{
uint8_t v___x_6612_; lean_object* v___x_6613_; 
v___x_6612_ = 0;
v___x_6613_ = l_Lean_Syntax_getRange_x3f(v_leadingTk_6602_, v___x_6612_);
if (lean_obj_tag(v___x_6613_) == 1)
{
lean_object* v_val_6614_; lean_object* v_str_6615_; lean_object* v_startPos_6616_; lean_object* v_stopPos_6617_; lean_object* v___x_6619_; uint8_t v_isShared_6620_; uint8_t v_isSharedCheck_6640_; 
v_val_6614_ = lean_ctor_get(v___x_6613_, 0);
lean_inc(v_val_6614_);
lean_dec_ref_known(v___x_6613_, 1);
v_str_6615_ = lean_ctor_get(v_leading_6603_, 0);
v_startPos_6616_ = lean_ctor_get(v_leading_6603_, 1);
v_stopPos_6617_ = lean_ctor_get(v_leading_6603_, 2);
v_isSharedCheck_6640_ = !lean_is_exclusive(v_leading_6603_);
if (v_isSharedCheck_6640_ == 0)
{
v___x_6619_ = v_leading_6603_;
v_isShared_6620_ = v_isSharedCheck_6640_;
goto v_resetjp_6618_;
}
else
{
lean_inc(v_stopPos_6617_);
lean_inc(v_startPos_6616_);
lean_inc(v_str_6615_);
lean_dec(v_leading_6603_);
v___x_6619_ = lean_box(0);
v_isShared_6620_ = v_isSharedCheck_6640_;
goto v_resetjp_6618_;
}
v_resetjp_6618_:
{
uint8_t v___x_6621_; 
v___x_6621_ = lean_string_is_valid_pos(v_str_6615_, v_startPos_6616_);
if (v___x_6621_ == 0)
{
lean_del_object(v___x_6619_);
lean_dec(v_stopPos_6617_);
lean_dec(v_startPos_6616_);
lean_dec_ref(v_str_6615_);
lean_dec(v_val_6614_);
goto v___jp_6606_;
}
else
{
uint8_t v___x_6622_; 
v___x_6622_ = lean_string_is_valid_pos(v_str_6615_, v_stopPos_6617_);
if (v___x_6622_ == 0)
{
lean_del_object(v___x_6619_);
lean_dec(v_stopPos_6617_);
lean_dec(v_startPos_6616_);
lean_dec_ref(v_str_6615_);
lean_dec(v_val_6614_);
goto v___jp_6606_;
}
else
{
uint8_t v___x_6623_; 
v___x_6623_ = lean_nat_dec_le(v_startPos_6616_, v_stopPos_6617_);
if (v___x_6623_ == 0)
{
lean_del_object(v___x_6619_);
lean_dec(v_stopPos_6617_);
lean_dec(v_startPos_6616_);
lean_dec_ref(v_str_6615_);
lean_dec(v_val_6614_);
goto v___jp_6606_;
}
else
{
lean_object* v_lineInfos_6624_; lean_object* v___x_6626_; 
lean_dec(v_leadingTk_6602_);
v_lineInfos_6624_ = lean_ctor_get(v___y_6604_, 4);
if (v_isShared_6620_ == 0)
{
v___x_6626_ = v___x_6619_;
goto v_reusejp_6625_;
}
else
{
lean_object* v_reuseFailAlloc_6639_; 
v_reuseFailAlloc_6639_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6639_, 0, v_str_6615_);
lean_ctor_set(v_reuseFailAlloc_6639_, 1, v_startPos_6616_);
lean_ctor_set(v_reuseFailAlloc_6639_, 2, v_stopPos_6617_);
v___x_6626_ = v_reuseFailAlloc_6639_;
goto v_reusejp_6625_;
}
v_reusejp_6625_:
{
uint8_t v___x_6627_; lean_object* v___x_6628_; lean_object* v___x_6629_; lean_object* v_fst_6630_; lean_object* v___x_6632_; uint8_t v_isShared_6633_; uint8_t v_isSharedCheck_6637_; 
v___x_6627_ = 0;
lean_inc_ref(v___x_6626_);
v___x_6628_ = l_Lean_Fmt_parseComments(v_lineInfos_6624_, v_val_6614_, v___x_6627_, v___x_6626_);
v___x_6629_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v___x_6628_, v___x_6626_, v___x_6623_);
lean_dec_ref(v___x_6626_);
lean_dec_ref(v___x_6628_);
v_fst_6630_ = lean_ctor_get(v___x_6629_, 0);
v_isSharedCheck_6637_ = !lean_is_exclusive(v___x_6629_);
if (v_isSharedCheck_6637_ == 0)
{
lean_object* v_unused_6638_; 
v_unused_6638_ = lean_ctor_get(v___x_6629_, 1);
lean_dec(v_unused_6638_);
v___x_6632_ = v___x_6629_;
v_isShared_6633_ = v_isSharedCheck_6637_;
goto v_resetjp_6631_;
}
else
{
lean_inc(v_fst_6630_);
lean_dec(v___x_6629_);
v___x_6632_ = lean_box(0);
v_isShared_6633_ = v_isSharedCheck_6637_;
goto v_resetjp_6631_;
}
v_resetjp_6631_:
{
lean_object* v___x_6635_; 
if (v_isShared_6633_ == 0)
{
lean_ctor_set(v___x_6632_, 1, v___y_6605_);
v___x_6635_ = v___x_6632_;
goto v_reusejp_6634_;
}
else
{
lean_object* v_reuseFailAlloc_6636_; 
v_reuseFailAlloc_6636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6636_, 0, v_fst_6630_);
lean_ctor_set(v_reuseFailAlloc_6636_, 1, v___y_6605_);
v___x_6635_ = v_reuseFailAlloc_6636_;
goto v_reusejp_6634_;
}
v_reusejp_6634_:
{
return v___x_6635_;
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
lean_object* v___x_6641_; lean_object* v___x_6642_; lean_object* v___x_6643_; lean_object* v___x_6644_; lean_object* v___x_6645_; 
lean_dec(v___x_6613_);
lean_dec_ref(v_leading_6603_);
v___x_6641_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0));
v___x_6642_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1));
v___x_6643_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6643_, 0, v_leadingTk_6602_);
lean_ctor_set(v___x_6643_, 1, v___x_6641_);
lean_ctor_set(v___x_6643_, 2, v___x_6642_);
v___x_6644_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6644_, 0, v___x_6643_);
v___x_6645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6645_, 0, v___x_6644_);
lean_ctor_set(v___x_6645_, 1, v___y_6605_);
return v___x_6645_;
}
v___jp_6606_:
{
lean_object* v___x_6607_; lean_object* v___x_6608_; lean_object* v___x_6609_; lean_object* v___x_6610_; lean_object* v___x_6611_; 
v___x_6607_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_6608_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_6609_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6609_, 0, v_leadingTk_6602_);
lean_ctor_set(v___x_6609_, 1, v___x_6607_);
lean_ctor_set(v___x_6609_, 2, v___x_6608_);
v___x_6610_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6610_, 0, v___x_6609_);
v___x_6611_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6611_, 0, v___x_6610_);
lean_ctor_set(v___x_6611_, 1, v___y_6605_);
return v___x_6611_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___boxed(lean_object* v_leadingTk_6646_, lean_object* v_leading_6647_, lean_object* v___y_6648_, lean_object* v___y_6649_){
_start:
{
lean_object* v_res_6650_; 
v_res_6650_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0(v_leadingTk_6646_, v_leading_6647_, v___y_6648_, v___y_6649_);
lean_dec_ref(v___y_6648_);
return v_res_6650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments(lean_object* v_stx_6652_, lean_object* v_a_6653_, lean_object* v_a_6654_){
_start:
{
lean_object* v___f_6655_; lean_object* v___x_6656_; 
v___f_6655_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___closed__0));
v___x_6656_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_6652_, v___f_6655_, v_a_6653_, v_a_6654_);
return v___x_6656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___boxed(lean_object* v_stx_6657_, lean_object* v_a_6658_, lean_object* v_a_6659_){
_start:
{
lean_object* v_res_6660_; 
v_res_6660_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments(v_stx_6657_, v_a_6658_, v_a_6659_);
lean_dec_ref(v_a_6658_);
return v_res_6660_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0(uint8_t v_atleastOneNewline_6661_, lean_object* v_trailingTk_6662_, lean_object* v_trailing_6663_, lean_object* v___y_6664_, lean_object* v___y_6665_){
_start:
{
uint8_t v___x_6672_; lean_object* v___x_6673_; 
v___x_6672_ = 0;
v___x_6673_ = l_Lean_Syntax_getRange_x3f(v_trailingTk_6662_, v___x_6672_);
if (lean_obj_tag(v___x_6673_) == 1)
{
lean_object* v_val_6674_; lean_object* v_str_6675_; lean_object* v_startPos_6676_; lean_object* v_stopPos_6677_; lean_object* v___x_6679_; uint8_t v_isShared_6680_; uint8_t v_isSharedCheck_6731_; 
v_val_6674_ = lean_ctor_get(v___x_6673_, 0);
lean_inc(v_val_6674_);
lean_dec_ref_known(v___x_6673_, 1);
v_str_6675_ = lean_ctor_get(v_trailing_6663_, 0);
v_startPos_6676_ = lean_ctor_get(v_trailing_6663_, 1);
v_stopPos_6677_ = lean_ctor_get(v_trailing_6663_, 2);
v_isSharedCheck_6731_ = !lean_is_exclusive(v_trailing_6663_);
if (v_isSharedCheck_6731_ == 0)
{
v___x_6679_ = v_trailing_6663_;
v_isShared_6680_ = v_isSharedCheck_6731_;
goto v_resetjp_6678_;
}
else
{
lean_inc(v_stopPos_6677_);
lean_inc(v_startPos_6676_);
lean_inc(v_str_6675_);
lean_dec(v_trailing_6663_);
v___x_6679_ = lean_box(0);
v_isShared_6680_ = v_isSharedCheck_6731_;
goto v_resetjp_6678_;
}
v_resetjp_6678_:
{
uint8_t v___x_6681_; 
v___x_6681_ = lean_string_is_valid_pos(v_str_6675_, v_startPos_6676_);
if (v___x_6681_ == 0)
{
lean_del_object(v___x_6679_);
lean_dec(v_stopPos_6677_);
lean_dec(v_startPos_6676_);
lean_dec_ref(v_str_6675_);
lean_dec(v_val_6674_);
goto v___jp_6666_;
}
else
{
uint8_t v___x_6682_; 
v___x_6682_ = lean_string_is_valid_pos(v_str_6675_, v_stopPos_6677_);
if (v___x_6682_ == 0)
{
lean_del_object(v___x_6679_);
lean_dec(v_stopPos_6677_);
lean_dec(v_startPos_6676_);
lean_dec_ref(v_str_6675_);
lean_dec(v_val_6674_);
goto v___jp_6666_;
}
else
{
uint8_t v___x_6683_; 
v___x_6683_ = lean_nat_dec_le(v_startPos_6676_, v_stopPos_6677_);
if (v___x_6683_ == 0)
{
lean_del_object(v___x_6679_);
lean_dec(v_stopPos_6677_);
lean_dec(v_startPos_6676_);
lean_dec_ref(v_str_6675_);
lean_dec(v_val_6674_);
goto v___jp_6666_;
}
else
{
lean_object* v_lineInfos_6684_; lean_object* v___x_6686_; 
lean_dec(v_trailingTk_6662_);
v_lineInfos_6684_ = lean_ctor_get(v___y_6664_, 4);
if (v_isShared_6680_ == 0)
{
v___x_6686_ = v___x_6679_;
goto v_reusejp_6685_;
}
else
{
lean_object* v_reuseFailAlloc_6730_; 
v_reuseFailAlloc_6730_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6730_, 0, v_str_6675_);
lean_ctor_set(v_reuseFailAlloc_6730_, 1, v_startPos_6676_);
lean_ctor_set(v_reuseFailAlloc_6730_, 2, v_stopPos_6677_);
v___x_6686_ = v_reuseFailAlloc_6730_;
goto v_reusejp_6685_;
}
v_reusejp_6685_:
{
lean_object* v___y_6688_; uint8_t v___x_6721_; lean_object* v___x_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; lean_object* v___x_6725_; uint8_t v___x_6726_; 
v___x_6721_ = 1;
lean_inc_ref(v___x_6686_);
v___x_6722_ = l_Lean_Fmt_parseComments(v_lineInfos_6684_, v_val_6674_, v___x_6721_, v___x_6686_);
v___x_6723_ = lean_unsigned_to_nat(0u);
v___x_6724_ = lean_array_get_size(v___x_6722_);
v___x_6725_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1));
v___x_6726_ = lean_nat_dec_lt(v___x_6723_, v___x_6724_);
if (v___x_6726_ == 0)
{
lean_dec_ref(v___x_6722_);
v___y_6688_ = v___x_6725_;
goto v___jp_6687_;
}
else
{
size_t v___x_6727_; size_t v___x_6728_; lean_object* v___x_6729_; 
v___x_6727_ = ((size_t)0ULL);
v___x_6728_ = lean_usize_of_nat(v___x_6724_);
v___x_6729_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v___x_6722_, v___x_6727_, v___x_6728_, v___x_6725_);
lean_dec_ref(v___x_6722_);
v___y_6688_ = v___x_6729_;
goto v___jp_6687_;
}
v___jp_6687_:
{
lean_object* v___x_6689_; lean_object* v_snd_6690_; uint8_t v___x_6691_; 
v___x_6689_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v___y_6688_, v___x_6686_, v___x_6672_);
lean_dec_ref(v___x_6686_);
lean_dec_ref(v___y_6688_);
v_snd_6690_ = lean_ctor_get(v___x_6689_, 1);
v___x_6691_ = lean_unbox(v_snd_6690_);
if (v___x_6691_ == 0)
{
if (v_atleastOneNewline_6661_ == 0)
{
lean_object* v_fst_6692_; lean_object* v___x_6694_; uint8_t v_isShared_6695_; uint8_t v_isSharedCheck_6699_; 
v_fst_6692_ = lean_ctor_get(v___x_6689_, 0);
v_isSharedCheck_6699_ = !lean_is_exclusive(v___x_6689_);
if (v_isSharedCheck_6699_ == 0)
{
lean_object* v_unused_6700_; 
v_unused_6700_ = lean_ctor_get(v___x_6689_, 1);
lean_dec(v_unused_6700_);
v___x_6694_ = v___x_6689_;
v_isShared_6695_ = v_isSharedCheck_6699_;
goto v_resetjp_6693_;
}
else
{
lean_inc(v_fst_6692_);
lean_dec(v___x_6689_);
v___x_6694_ = lean_box(0);
v_isShared_6695_ = v_isSharedCheck_6699_;
goto v_resetjp_6693_;
}
v_resetjp_6693_:
{
lean_object* v___x_6697_; 
if (v_isShared_6695_ == 0)
{
lean_ctor_set(v___x_6694_, 1, v___y_6665_);
v___x_6697_ = v___x_6694_;
goto v_reusejp_6696_;
}
else
{
lean_object* v_reuseFailAlloc_6698_; 
v_reuseFailAlloc_6698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6698_, 0, v_fst_6692_);
lean_ctor_set(v_reuseFailAlloc_6698_, 1, v___y_6665_);
v___x_6697_ = v_reuseFailAlloc_6698_;
goto v_reusejp_6696_;
}
v_reusejp_6696_:
{
return v___x_6697_;
}
}
}
else
{
lean_object* v_fst_6701_; lean_object* v___x_6703_; uint8_t v_isShared_6704_; uint8_t v_isSharedCheck_6710_; 
v_fst_6701_ = lean_ctor_get(v___x_6689_, 0);
v_isSharedCheck_6710_ = !lean_is_exclusive(v___x_6689_);
if (v_isSharedCheck_6710_ == 0)
{
lean_object* v_unused_6711_; 
v_unused_6711_ = lean_ctor_get(v___x_6689_, 1);
lean_dec(v_unused_6711_);
v___x_6703_ = v___x_6689_;
v_isShared_6704_ = v_isSharedCheck_6710_;
goto v_resetjp_6702_;
}
else
{
lean_inc(v_fst_6701_);
lean_dec(v___x_6689_);
v___x_6703_ = lean_box(0);
v_isShared_6704_ = v_isSharedCheck_6710_;
goto v_resetjp_6702_;
}
v_resetjp_6702_:
{
lean_object* v___x_6705_; lean_object* v___x_6706_; lean_object* v___x_6708_; 
v___x_6705_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6706_ = lean_array_push(v_fst_6701_, v___x_6705_);
if (v_isShared_6704_ == 0)
{
lean_ctor_set(v___x_6703_, 1, v___y_6665_);
lean_ctor_set(v___x_6703_, 0, v___x_6706_);
v___x_6708_ = v___x_6703_;
goto v_reusejp_6707_;
}
else
{
lean_object* v_reuseFailAlloc_6709_; 
v_reuseFailAlloc_6709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6709_, 0, v___x_6706_);
lean_ctor_set(v_reuseFailAlloc_6709_, 1, v___y_6665_);
v___x_6708_ = v_reuseFailAlloc_6709_;
goto v_reusejp_6707_;
}
v_reusejp_6707_:
{
return v___x_6708_;
}
}
}
}
else
{
lean_object* v_fst_6712_; lean_object* v___x_6714_; uint8_t v_isShared_6715_; uint8_t v_isSharedCheck_6719_; 
v_fst_6712_ = lean_ctor_get(v___x_6689_, 0);
v_isSharedCheck_6719_ = !lean_is_exclusive(v___x_6689_);
if (v_isSharedCheck_6719_ == 0)
{
lean_object* v_unused_6720_; 
v_unused_6720_ = lean_ctor_get(v___x_6689_, 1);
lean_dec(v_unused_6720_);
v___x_6714_ = v___x_6689_;
v_isShared_6715_ = v_isSharedCheck_6719_;
goto v_resetjp_6713_;
}
else
{
lean_inc(v_fst_6712_);
lean_dec(v___x_6689_);
v___x_6714_ = lean_box(0);
v_isShared_6715_ = v_isSharedCheck_6719_;
goto v_resetjp_6713_;
}
v_resetjp_6713_:
{
lean_object* v___x_6717_; 
if (v_isShared_6715_ == 0)
{
lean_ctor_set(v___x_6714_, 1, v___y_6665_);
v___x_6717_ = v___x_6714_;
goto v_reusejp_6716_;
}
else
{
lean_object* v_reuseFailAlloc_6718_; 
v_reuseFailAlloc_6718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6718_, 0, v_fst_6712_);
lean_ctor_set(v_reuseFailAlloc_6718_, 1, v___y_6665_);
v___x_6717_ = v_reuseFailAlloc_6718_;
goto v_reusejp_6716_;
}
v_reusejp_6716_:
{
return v___x_6717_;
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
lean_object* v___x_6732_; lean_object* v___x_6733_; lean_object* v___x_6734_; lean_object* v___x_6735_; lean_object* v___x_6736_; 
lean_dec(v___x_6673_);
lean_dec_ref(v_trailing_6663_);
v___x_6732_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0));
v___x_6733_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1));
v___x_6734_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6734_, 0, v_trailingTk_6662_);
lean_ctor_set(v___x_6734_, 1, v___x_6732_);
lean_ctor_set(v___x_6734_, 2, v___x_6733_);
v___x_6735_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6735_, 0, v___x_6734_);
v___x_6736_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6736_, 0, v___x_6735_);
lean_ctor_set(v___x_6736_, 1, v___y_6665_);
return v___x_6736_;
}
v___jp_6666_:
{
lean_object* v___x_6667_; lean_object* v___x_6668_; lean_object* v___x_6669_; lean_object* v___x_6670_; lean_object* v___x_6671_; 
v___x_6667_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_6668_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_6669_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6669_, 0, v_trailingTk_6662_);
lean_ctor_set(v___x_6669_, 1, v___x_6667_);
lean_ctor_set(v___x_6669_, 2, v___x_6668_);
v___x_6670_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6670_, 0, v___x_6669_);
v___x_6671_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6671_, 0, v___x_6670_);
lean_ctor_set(v___x_6671_, 1, v___y_6665_);
return v___x_6671_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0___boxed(lean_object* v_atleastOneNewline_6737_, lean_object* v_trailingTk_6738_, lean_object* v_trailing_6739_, lean_object* v___y_6740_, lean_object* v___y_6741_){
_start:
{
uint8_t v_atleastOneNewline_boxed_6742_; lean_object* v_res_6743_; 
v_atleastOneNewline_boxed_6742_ = lean_unbox(v_atleastOneNewline_6737_);
v_res_6743_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0(v_atleastOneNewline_boxed_6742_, v_trailingTk_6738_, v_trailing_6739_, v___y_6740_, v___y_6741_);
lean_dec_ref(v___y_6740_);
return v_res_6743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(lean_object* v_stx_6744_, uint8_t v_atleastOneNewline_6745_, lean_object* v_a_6746_, lean_object* v_a_6747_){
_start:
{
lean_object* v___x_6748_; lean_object* v___f_6749_; lean_object* v___x_6750_; 
v___x_6748_ = lean_box(v_atleastOneNewline_6745_);
v___f_6749_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0___boxed), 5, 1);
lean_closure_set(v___f_6749_, 0, v___x_6748_);
v___x_6750_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_6744_, v___f_6749_, v_a_6746_, v_a_6747_);
return v___x_6750_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___boxed(lean_object* v_stx_6751_, lean_object* v_atleastOneNewline_6752_, lean_object* v_a_6753_, lean_object* v_a_6754_){
_start:
{
uint8_t v_atleastOneNewline_boxed_6755_; lean_object* v_res_6756_; 
v_atleastOneNewline_boxed_6755_ = lean_unbox(v_atleastOneNewline_6752_);
v_res_6756_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v_stx_6751_, v_atleastOneNewline_boxed_6755_, v_a_6753_, v_a_6754_);
lean_dec_ref(v_a_6753_);
return v_res_6756_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(lean_object* v_upperBound_6757_, lean_object* v_stxs_6758_, lean_object* v_f_6759_, lean_object* v___x_6760_, lean_object* v_a_6761_, lean_object* v_b_6762_, lean_object* v___y_6763_, lean_object* v___y_6764_){
_start:
{
uint8_t v___x_6765_; 
v___x_6765_ = lean_nat_dec_lt(v_a_6761_, v_upperBound_6757_);
if (v___x_6765_ == 0)
{
lean_object* v___x_6766_; 
lean_dec(v_a_6761_);
lean_dec_ref(v_f_6759_);
v___x_6766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6766_, 0, v_b_6762_);
lean_ctor_set(v___x_6766_, 1, v___y_6764_);
return v___x_6766_;
}
else
{
lean_object* v___x_6767_; lean_object* v___x_6768_; 
v___x_6767_ = lean_array_fget_borrowed(v_stxs_6758_, v_a_6761_);
lean_inc_ref(v_f_6759_);
lean_inc_ref(v___y_6763_);
lean_inc(v___x_6767_);
v___x_6768_ = lean_apply_3(v_f_6759_, v___x_6767_, v___y_6763_, v___y_6764_);
if (lean_obj_tag(v___x_6768_) == 0)
{
lean_object* v_a_6769_; lean_object* v_a_6770_; lean_object* v___x_6771_; lean_object* v___y_6773_; lean_object* v___x_6798_; uint8_t v___x_6799_; 
v_a_6769_ = lean_ctor_get(v___x_6768_, 0);
lean_inc(v_a_6769_);
v_a_6770_ = lean_ctor_get(v___x_6768_, 1);
lean_inc(v_a_6770_);
lean_dec_ref_known(v___x_6768_, 2);
v___x_6771_ = lean_unsigned_to_nat(1u);
v___x_6798_ = lean_nat_sub(v___x_6760_, v___x_6771_);
v___x_6799_ = lean_nat_dec_lt(v_a_6761_, v___x_6798_);
lean_dec(v___x_6798_);
if (v___x_6799_ == 0)
{
lean_object* v___x_6800_; lean_object* v___x_6801_; 
v___x_6800_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_6801_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_6762_, v_a_6769_, v___x_6800_, v___y_6763_, v_a_6770_);
v___y_6773_ = v___x_6801_;
goto v___jp_6772_;
}
else
{
lean_object* v___x_6802_; 
lean_inc(v___x_6767_);
v___x_6802_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v___x_6767_, v___x_6799_, v___y_6763_, v_a_6770_);
if (lean_obj_tag(v___x_6802_) == 0)
{
lean_object* v_a_6803_; lean_object* v_a_6804_; lean_object* v___x_6805_; 
v_a_6803_ = lean_ctor_get(v___x_6802_, 0);
lean_inc(v_a_6803_);
v_a_6804_ = lean_ctor_get(v___x_6802_, 1);
lean_inc(v_a_6804_);
lean_dec_ref_known(v___x_6802_, 2);
v___x_6805_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_6762_, v_a_6769_, v_a_6803_, v___y_6763_, v_a_6804_);
v___y_6773_ = v___x_6805_;
goto v___jp_6772_;
}
else
{
lean_object* v_a_6806_; lean_object* v_a_6807_; lean_object* v___x_6809_; uint8_t v_isShared_6810_; uint8_t v_isSharedCheck_6814_; 
lean_dec(v_a_6769_);
lean_dec_ref(v_b_6762_);
lean_dec(v_a_6761_);
lean_dec_ref(v_f_6759_);
v_a_6806_ = lean_ctor_get(v___x_6802_, 0);
v_a_6807_ = lean_ctor_get(v___x_6802_, 1);
v_isSharedCheck_6814_ = !lean_is_exclusive(v___x_6802_);
if (v_isSharedCheck_6814_ == 0)
{
v___x_6809_ = v___x_6802_;
v_isShared_6810_ = v_isSharedCheck_6814_;
goto v_resetjp_6808_;
}
else
{
lean_inc(v_a_6807_);
lean_inc(v_a_6806_);
lean_dec(v___x_6802_);
v___x_6809_ = lean_box(0);
v_isShared_6810_ = v_isSharedCheck_6814_;
goto v_resetjp_6808_;
}
v_resetjp_6808_:
{
lean_object* v___x_6812_; 
if (v_isShared_6810_ == 0)
{
v___x_6812_ = v___x_6809_;
goto v_reusejp_6811_;
}
else
{
lean_object* v_reuseFailAlloc_6813_; 
v_reuseFailAlloc_6813_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6813_, 0, v_a_6806_);
lean_ctor_set(v_reuseFailAlloc_6813_, 1, v_a_6807_);
v___x_6812_ = v_reuseFailAlloc_6813_;
goto v_reusejp_6811_;
}
v_reusejp_6811_:
{
return v___x_6812_;
}
}
}
}
v___jp_6772_:
{
if (lean_obj_tag(v___y_6773_) == 0)
{
lean_object* v_a_6774_; 
v_a_6774_ = lean_ctor_get(v___y_6773_, 0);
lean_inc(v_a_6774_);
if (lean_obj_tag(v_a_6774_) == 0)
{
lean_object* v_a_6775_; lean_object* v___x_6777_; uint8_t v_isShared_6778_; uint8_t v_isSharedCheck_6783_; 
lean_dec(v_a_6761_);
lean_dec_ref(v_f_6759_);
v_a_6775_ = lean_ctor_get(v___y_6773_, 1);
v_isSharedCheck_6783_ = !lean_is_exclusive(v___y_6773_);
if (v_isSharedCheck_6783_ == 0)
{
lean_object* v_unused_6784_; 
v_unused_6784_ = lean_ctor_get(v___y_6773_, 0);
lean_dec(v_unused_6784_);
v___x_6777_ = v___y_6773_;
v_isShared_6778_ = v_isSharedCheck_6783_;
goto v_resetjp_6776_;
}
else
{
lean_inc(v_a_6775_);
lean_dec(v___y_6773_);
v___x_6777_ = lean_box(0);
v_isShared_6778_ = v_isSharedCheck_6783_;
goto v_resetjp_6776_;
}
v_resetjp_6776_:
{
lean_object* v_a_6779_; lean_object* v___x_6781_; 
v_a_6779_ = lean_ctor_get(v_a_6774_, 0);
lean_inc(v_a_6779_);
lean_dec_ref_known(v_a_6774_, 1);
if (v_isShared_6778_ == 0)
{
lean_ctor_set(v___x_6777_, 0, v_a_6779_);
v___x_6781_ = v___x_6777_;
goto v_reusejp_6780_;
}
else
{
lean_object* v_reuseFailAlloc_6782_; 
v_reuseFailAlloc_6782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6782_, 0, v_a_6779_);
lean_ctor_set(v_reuseFailAlloc_6782_, 1, v_a_6775_);
v___x_6781_ = v_reuseFailAlloc_6782_;
goto v_reusejp_6780_;
}
v_reusejp_6780_:
{
return v___x_6781_;
}
}
}
else
{
lean_object* v_a_6785_; lean_object* v_a_6786_; lean_object* v___x_6787_; 
v_a_6785_ = lean_ctor_get(v___y_6773_, 1);
lean_inc(v_a_6785_);
lean_dec_ref_known(v___y_6773_, 2);
v_a_6786_ = lean_ctor_get(v_a_6774_, 0);
lean_inc(v_a_6786_);
lean_dec_ref_known(v_a_6774_, 1);
v___x_6787_ = lean_nat_add(v_a_6761_, v___x_6771_);
lean_dec(v_a_6761_);
v_a_6761_ = v___x_6787_;
v_b_6762_ = v_a_6786_;
v___y_6764_ = v_a_6785_;
goto _start;
}
}
else
{
lean_object* v_a_6789_; lean_object* v_a_6790_; lean_object* v___x_6792_; uint8_t v_isShared_6793_; uint8_t v_isSharedCheck_6797_; 
lean_dec(v_a_6761_);
lean_dec_ref(v_f_6759_);
v_a_6789_ = lean_ctor_get(v___y_6773_, 0);
v_a_6790_ = lean_ctor_get(v___y_6773_, 1);
v_isSharedCheck_6797_ = !lean_is_exclusive(v___y_6773_);
if (v_isSharedCheck_6797_ == 0)
{
v___x_6792_ = v___y_6773_;
v_isShared_6793_ = v_isSharedCheck_6797_;
goto v_resetjp_6791_;
}
else
{
lean_inc(v_a_6790_);
lean_inc(v_a_6789_);
lean_dec(v___y_6773_);
v___x_6792_ = lean_box(0);
v_isShared_6793_ = v_isSharedCheck_6797_;
goto v_resetjp_6791_;
}
v_resetjp_6791_:
{
lean_object* v___x_6795_; 
if (v_isShared_6793_ == 0)
{
v___x_6795_ = v___x_6792_;
goto v_reusejp_6794_;
}
else
{
lean_object* v_reuseFailAlloc_6796_; 
v_reuseFailAlloc_6796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6796_, 0, v_a_6789_);
lean_ctor_set(v_reuseFailAlloc_6796_, 1, v_a_6790_);
v___x_6795_ = v_reuseFailAlloc_6796_;
goto v_reusejp_6794_;
}
v_reusejp_6794_:
{
return v___x_6795_;
}
}
}
}
}
else
{
lean_object* v_a_6815_; lean_object* v_a_6816_; lean_object* v___x_6818_; uint8_t v_isShared_6819_; uint8_t v_isSharedCheck_6823_; 
lean_dec_ref(v_b_6762_);
lean_dec(v_a_6761_);
lean_dec_ref(v_f_6759_);
v_a_6815_ = lean_ctor_get(v___x_6768_, 0);
v_a_6816_ = lean_ctor_get(v___x_6768_, 1);
v_isSharedCheck_6823_ = !lean_is_exclusive(v___x_6768_);
if (v_isSharedCheck_6823_ == 0)
{
v___x_6818_ = v___x_6768_;
v_isShared_6819_ = v_isSharedCheck_6823_;
goto v_resetjp_6817_;
}
else
{
lean_inc(v_a_6816_);
lean_inc(v_a_6815_);
lean_dec(v___x_6768_);
v___x_6818_ = lean_box(0);
v_isShared_6819_ = v_isSharedCheck_6823_;
goto v_resetjp_6817_;
}
v_resetjp_6817_:
{
lean_object* v___x_6821_; 
if (v_isShared_6819_ == 0)
{
v___x_6821_ = v___x_6818_;
goto v_reusejp_6820_;
}
else
{
lean_object* v_reuseFailAlloc_6822_; 
v_reuseFailAlloc_6822_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6822_, 0, v_a_6815_);
lean_ctor_set(v_reuseFailAlloc_6822_, 1, v_a_6816_);
v___x_6821_ = v_reuseFailAlloc_6822_;
goto v_reusejp_6820_;
}
v_reusejp_6820_:
{
return v___x_6821_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg___boxed(lean_object* v_upperBound_6824_, lean_object* v_stxs_6825_, lean_object* v_f_6826_, lean_object* v___x_6827_, lean_object* v_a_6828_, lean_object* v_b_6829_, lean_object* v___y_6830_, lean_object* v___y_6831_){
_start:
{
lean_object* v_res_6832_; 
v_res_6832_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v_upperBound_6824_, v_stxs_6825_, v_f_6826_, v___x_6827_, v_a_6828_, v_b_6829_, v___y_6830_, v___y_6831_);
lean_dec_ref(v___y_6830_);
lean_dec(v___x_6827_);
lean_dec_ref(v_stxs_6825_);
lean_dec(v_upperBound_6824_);
return v_res_6832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(lean_object* v_f_6833_, lean_object* v_stxs_6834_, lean_object* v_a_6835_, lean_object* v_a_6836_){
_start:
{
lean_object* v___x_6837_; lean_object* v___x_6838_; uint8_t v___x_6839_; 
v___x_6837_ = lean_array_get_size(v_stxs_6834_);
v___x_6838_ = lean_unsigned_to_nat(1u);
v___x_6839_ = lean_nat_dec_eq(v___x_6837_, v___x_6838_);
if (v___x_6839_ == 0)
{
lean_object* v___x_6840_; lean_object* v_acc_6841_; lean_object* v___x_6842_; 
v___x_6840_ = lean_unsigned_to_nat(0u);
v_acc_6841_ = ((lean_object*)(l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0));
v___x_6842_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v___x_6837_, v_stxs_6834_, v_f_6833_, v___x_6837_, v___x_6840_, v_acc_6841_, v_a_6835_, v_a_6836_);
if (lean_obj_tag(v___x_6842_) == 0)
{
lean_object* v_a_6843_; lean_object* v_a_6844_; lean_object* v___x_6846_; uint8_t v_isShared_6847_; uint8_t v_isSharedCheck_6852_; 
v_a_6843_ = lean_ctor_get(v___x_6842_, 0);
v_a_6844_ = lean_ctor_get(v___x_6842_, 1);
v_isSharedCheck_6852_ = !lean_is_exclusive(v___x_6842_);
if (v_isSharedCheck_6852_ == 0)
{
v___x_6846_ = v___x_6842_;
v_isShared_6847_ = v_isSharedCheck_6852_;
goto v_resetjp_6845_;
}
else
{
lean_inc(v_a_6844_);
lean_inc(v_a_6843_);
lean_dec(v___x_6842_);
v___x_6846_ = lean_box(0);
v_isShared_6847_ = v_isSharedCheck_6852_;
goto v_resetjp_6845_;
}
v_resetjp_6845_:
{
lean_object* v___x_6848_; lean_object* v___x_6850_; 
v___x_6848_ = l_Lean_Fmt_TaggedDoc_join(v_a_6843_);
if (v_isShared_6847_ == 0)
{
lean_ctor_set(v___x_6846_, 0, v___x_6848_);
v___x_6850_ = v___x_6846_;
goto v_reusejp_6849_;
}
else
{
lean_object* v_reuseFailAlloc_6851_; 
v_reuseFailAlloc_6851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6851_, 0, v___x_6848_);
lean_ctor_set(v_reuseFailAlloc_6851_, 1, v_a_6844_);
v___x_6850_ = v_reuseFailAlloc_6851_;
goto v_reusejp_6849_;
}
v_reusejp_6849_:
{
return v___x_6850_;
}
}
}
else
{
lean_object* v_a_6853_; lean_object* v_a_6854_; lean_object* v___x_6856_; uint8_t v_isShared_6857_; uint8_t v_isSharedCheck_6861_; 
v_a_6853_ = lean_ctor_get(v___x_6842_, 0);
v_a_6854_ = lean_ctor_get(v___x_6842_, 1);
v_isSharedCheck_6861_ = !lean_is_exclusive(v___x_6842_);
if (v_isSharedCheck_6861_ == 0)
{
v___x_6856_ = v___x_6842_;
v_isShared_6857_ = v_isSharedCheck_6861_;
goto v_resetjp_6855_;
}
else
{
lean_inc(v_a_6854_);
lean_inc(v_a_6853_);
lean_dec(v___x_6842_);
v___x_6856_ = lean_box(0);
v_isShared_6857_ = v_isSharedCheck_6861_;
goto v_resetjp_6855_;
}
v_resetjp_6855_:
{
lean_object* v___x_6859_; 
if (v_isShared_6857_ == 0)
{
v___x_6859_ = v___x_6856_;
goto v_reusejp_6858_;
}
else
{
lean_object* v_reuseFailAlloc_6860_; 
v_reuseFailAlloc_6860_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6860_, 0, v_a_6853_);
lean_ctor_set(v_reuseFailAlloc_6860_, 1, v_a_6854_);
v___x_6859_ = v_reuseFailAlloc_6860_;
goto v_reusejp_6858_;
}
v_reusejp_6858_:
{
return v___x_6859_;
}
}
}
}
else
{
lean_object* v___x_6862_; lean_object* v___x_6863_; lean_object* v___x_6864_; lean_object* v___x_6865_; 
v___x_6862_ = lean_box(0);
v___x_6863_ = lean_unsigned_to_nat(0u);
v___x_6864_ = lean_array_get_borrowed(v___x_6862_, v_stxs_6834_, v___x_6863_);
lean_inc_ref(v_a_6835_);
lean_inc(v___x_6864_);
v___x_6865_ = lean_apply_3(v_f_6833_, v___x_6864_, v_a_6835_, v_a_6836_);
return v___x_6865_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith___boxed(lean_object* v_f_6866_, lean_object* v_stxs_6867_, lean_object* v_a_6868_, lean_object* v_a_6869_){
_start:
{
lean_object* v_res_6870_; 
v_res_6870_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(v_f_6866_, v_stxs_6867_, v_a_6868_, v_a_6869_);
lean_dec_ref(v_a_6868_);
lean_dec_ref(v_stxs_6867_);
return v_res_6870_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0(lean_object* v_upperBound_6871_, lean_object* v_stxs_6872_, lean_object* v_f_6873_, lean_object* v___x_6874_, lean_object* v_inst_6875_, lean_object* v_R_6876_, lean_object* v_a_6877_, lean_object* v_b_6878_, lean_object* v_c_6879_, lean_object* v___y_6880_, lean_object* v___y_6881_){
_start:
{
lean_object* v___x_6882_; 
v___x_6882_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v_upperBound_6871_, v_stxs_6872_, v_f_6873_, v___x_6874_, v_a_6877_, v_b_6878_, v___y_6880_, v___y_6881_);
return v___x_6882_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___boxed(lean_object* v_upperBound_6883_, lean_object* v_stxs_6884_, lean_object* v_f_6885_, lean_object* v___x_6886_, lean_object* v_inst_6887_, lean_object* v_R_6888_, lean_object* v_a_6889_, lean_object* v_b_6890_, lean_object* v_c_6891_, lean_object* v___y_6892_, lean_object* v___y_6893_){
_start:
{
lean_object* v_res_6894_; 
v_res_6894_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0(v_upperBound_6883_, v_stxs_6884_, v_f_6885_, v___x_6886_, v_inst_6887_, v_R_6888_, v_a_6889_, v_b_6890_, v_c_6891_, v___y_6892_, v___y_6893_);
lean_dec_ref(v___y_6892_);
lean_dec(v___x_6886_);
lean_dec_ref(v_stxs_6884_);
lean_dec(v_upperBound_6883_);
return v_res_6894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(lean_object* v_stxs_6895_, lean_object* v_a_6896_, lean_object* v_a_6897_){
_start:
{
lean_object* v___x_6898_; lean_object* v___x_6899_; 
v___x_6898_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmt___boxed), 3, 0);
v___x_6899_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(v___x_6898_, v_stxs_6895_, v_a_6896_, v_a_6897_);
return v___x_6899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments___boxed(lean_object* v_stxs_6900_, lean_object* v_a_6901_, lean_object* v_a_6902_){
_start:
{
lean_object* v_res_6903_; 
v_res_6903_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(v_stxs_6900_, v_a_6901_, v_a_6902_);
lean_dec_ref(v_a_6901_);
lean_dec_ref(v_stxs_6900_);
return v_res_6903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg(lean_object* v_x_6904_){
_start:
{
lean_object* v___x_6905_; 
v___x_6905_ = lean_obj_tag_nat(v_x_6904_);
return v___x_6905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg___boxed(lean_object* v_x_6906_){
_start:
{
lean_object* v_res_6907_; 
v_res_6907_ = l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg(v_x_6906_);
lean_dec_ref(v_x_6906_);
return v_res_6907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl(lean_object* v_sep_6908_, lean_object* v_x_6909_){
_start:
{
lean_object* v___x_6910_; 
v___x_6910_ = lean_obj_tag_nat(v_x_6909_);
return v___x_6910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___boxed(lean_object* v_sep_6911_, lean_object* v_x_6912_){
_start:
{
lean_object* v_res_6913_; 
v_res_6913_ = l_Lean_Fmt_TrailingGroup_ctorIdx___impl(v_sep_6911_, v_x_6912_);
lean_dec_ref(v_x_6912_);
lean_dec_ref(v_sep_6911_);
return v_res_6913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim___redArg(lean_object* v_t_6914_, lean_object* v_k_6915_){
_start:
{
lean_object* v_g_6916_; lean_object* v___x_6917_; 
v_g_6916_ = lean_ctor_get(v_t_6914_, 0);
lean_inc_ref(v_g_6916_);
lean_dec_ref(v_t_6914_);
v___x_6917_ = lean_apply_1(v_k_6915_, v_g_6916_);
return v___x_6917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim(lean_object* v_sep_6918_, lean_object* v_motive_6919_, lean_object* v_ctorIdx_6920_, lean_object* v_t_6921_, lean_object* v_h_6922_, lean_object* v_k_6923_){
_start:
{
lean_object* v___x_6924_; 
v___x_6924_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6921_, v_k_6923_);
return v___x_6924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim___boxed(lean_object* v_sep_6925_, lean_object* v_motive_6926_, lean_object* v_ctorIdx_6927_, lean_object* v_t_6928_, lean_object* v_h_6929_, lean_object* v_k_6930_){
_start:
{
lean_object* v_res_6931_; 
v_res_6931_ = l_Lean_Fmt_TrailingGroup_ctorElim(v_sep_6925_, v_motive_6926_, v_ctorIdx_6927_, v_t_6928_, v_h_6929_, v_k_6930_);
lean_dec(v_ctorIdx_6927_);
lean_dec_ref(v_sep_6925_);
return v_res_6931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim___redArg(lean_object* v_t_6932_, lean_object* v_group_6933_){
_start:
{
lean_object* v___x_6934_; 
v___x_6934_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6932_, v_group_6933_);
return v___x_6934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim(lean_object* v_sep_6935_, lean_object* v_motive_6936_, lean_object* v_t_6937_, lean_object* v_h_6938_, lean_object* v_group_6939_){
_start:
{
lean_object* v___x_6940_; 
v___x_6940_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6937_, v_group_6939_);
return v___x_6940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim___boxed(lean_object* v_sep_6941_, lean_object* v_motive_6942_, lean_object* v_t_6943_, lean_object* v_h_6944_, lean_object* v_group_6945_){
_start:
{
lean_object* v_res_6946_; 
v_res_6946_ = l_Lean_Fmt_TrailingGroup_group_elim(v_sep_6941_, v_motive_6942_, v_t_6943_, v_h_6944_, v_group_6945_);
lean_dec_ref(v_sep_6941_);
return v_res_6946_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim___redArg(lean_object* v_t_6947_, lean_object* v_trailing_6948_){
_start:
{
lean_object* v___x_6949_; 
v___x_6949_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6947_, v_trailing_6948_);
return v___x_6949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim(lean_object* v_sep_6950_, lean_object* v_motive_6951_, lean_object* v_t_6952_, lean_object* v_h_6953_, lean_object* v_trailing_6954_){
_start:
{
lean_object* v___x_6955_; 
v___x_6955_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6952_, v_trailing_6954_);
return v___x_6955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim___boxed(lean_object* v_sep_6956_, lean_object* v_motive_6957_, lean_object* v_t_6958_, lean_object* v_h_6959_, lean_object* v_trailing_6960_){
_start:
{
lean_object* v_res_6961_; 
v_res_6961_ = l_Lean_Fmt_TrailingGroup_trailing_elim(v_sep_6956_, v_motive_6957_, v_t_6958_, v_h_6959_, v_trailing_6960_);
lean_dec_ref(v_sep_6956_);
return v_res_6961_;
}
}
static lean_object* _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_6962_; lean_object* v___x_6963_; 
v___x_6962_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_6963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6963_, 0, v___x_6962_);
return v___x_6963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg(){
_start:
{
lean_object* v___x_6965_; 
v___x_6965_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0);
return v___x_6965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___boxed(lean_object* v___dummy_6966_){
_start:
{
lean_object* v_res_6967_; 
v_res_6967_ = l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg();
return v_res_6967_;
}
}
static lean_object* _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0(void){
_start:
{
lean_object* v___x_6968_; 
v___x_6968_ = l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg();
return v___x_6968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default(lean_object* v_sep_6969_){
_start:
{
lean_object* v___x_6970_; 
v___x_6970_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___boxed(lean_object* v_sep_6971_){
_start:
{
lean_object* v_res_6972_; 
v_res_6972_ = l_Lean_Fmt_instInhabitedTrailingGroup_default(v_sep_6971_);
lean_dec_ref(v_sep_6971_);
return v_res_6972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___redArg(){
_start:
{
lean_object* v___x_6974_; 
v___x_6974_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6974_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___redArg___boxed(lean_object* v___dummy_6975_){
_start:
{
lean_object* v_res_6976_; 
v_res_6976_ = l_Lean_Fmt_instInhabitedTrailingGroup___redArg();
return v_res_6976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup(lean_object* v_a_6977_){
_start:
{
lean_object* v___x_6978_; 
v___x_6978_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6978_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___boxed(lean_object* v_a_6979_){
_start:
{
lean_object* v_res_6980_; 
v_res_6980_ = l_Lean_Fmt_instInhabitedTrailingGroup(v_a_6979_);
lean_dec_ref(v_a_6979_);
return v_res_6980_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(lean_object* v_upperBound_6981_, lean_object* v_elemsAndSeps_6982_, lean_object* v_pendingGroup_6983_, lean_object* v___x_6984_, lean_object* v_a_6985_, lean_object* v_b_6986_, lean_object* v___y_6987_, lean_object* v___y_6988_){
_start:
{
lean_object* v_a_6990_; lean_object* v_a_6991_; uint8_t v___x_6995_; 
v___x_6995_ = lean_nat_dec_lt(v_a_6985_, v_upperBound_6981_);
if (v___x_6995_ == 0)
{
lean_object* v___x_6996_; 
lean_dec(v_a_6985_);
lean_dec_ref(v_pendingGroup_6983_);
v___x_6996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6996_, 0, v_b_6986_);
lean_ctor_set(v___x_6996_, 1, v___y_6988_);
return v___x_6996_;
}
else
{
lean_object* v___x_6997_; lean_object* v___x_6998_; 
v___x_6997_ = lean_array_fget_borrowed(v_elemsAndSeps_6982_, v_a_6985_);
lean_inc(v___x_6997_);
v___x_6998_ = l_Lean_Fmt_fmt(v___x_6997_, v___y_6987_, v___y_6988_);
if (lean_obj_tag(v___x_6998_) == 0)
{
lean_object* v_a_6999_; lean_object* v_a_7000_; lean_object* v_fst_7001_; lean_object* v_snd_7002_; lean_object* v___x_7004_; uint8_t v_isShared_7005_; uint8_t v_isSharedCheck_7049_; 
v_a_6999_ = lean_ctor_get(v___x_6998_, 0);
lean_inc(v_a_6999_);
v_a_7000_ = lean_ctor_get(v___x_6998_, 1);
lean_inc(v_a_7000_);
lean_dec_ref_known(v___x_6998_, 2);
v_fst_7001_ = lean_ctor_get(v_b_6986_, 0);
v_snd_7002_ = lean_ctor_get(v_b_6986_, 1);
v_isSharedCheck_7049_ = !lean_is_exclusive(v_b_6986_);
if (v_isSharedCheck_7049_ == 0)
{
v___x_7004_ = v_b_6986_;
v_isShared_7005_ = v_isSharedCheck_7049_;
goto v_resetjp_7003_;
}
else
{
lean_inc(v_snd_7002_);
lean_inc(v_fst_7001_);
lean_dec(v_b_6986_);
v___x_7004_ = lean_box(0);
v_isShared_7005_ = v_isSharedCheck_7049_;
goto v_resetjp_7003_;
}
v_resetjp_7003_:
{
lean_object* v___x_7006_; lean_object* v___x_7007_; lean_object* v___x_7008_; lean_object* v___y_7010_; uint8_t v___y_7038_; lean_object* v___x_7045_; lean_object* v___x_7046_; uint8_t v___x_7047_; 
v___x_7006_ = lean_unsigned_to_nat(0u);
v___x_7007_ = lean_box(0);
v___x_7008_ = lean_array_push(v_snd_7002_, v_a_6999_);
v___x_7045_ = lean_unsigned_to_nat(2u);
v___x_7046_ = lean_nat_mod(v_a_6985_, v___x_7045_);
v___x_7047_ = lean_nat_dec_eq(v___x_7046_, v___x_7006_);
lean_dec(v___x_7046_);
if (v___x_7047_ == 0)
{
v___y_7038_ = v___x_6995_;
goto v___jp_7037_;
}
else
{
uint8_t v___x_7048_; 
v___x_7048_ = 0;
v___y_7038_ = v___x_7048_;
goto v___jp_7037_;
}
v___jp_7009_:
{
uint8_t v___x_7011_; lean_object* v___x_7012_; 
v___x_7011_ = 0;
v___x_7012_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v___y_7010_, v___x_7011_, v___y_6987_, v_a_7000_);
if (lean_obj_tag(v___x_7012_) == 0)
{
lean_object* v_a_7013_; lean_object* v_a_7014_; uint8_t v___x_7015_; 
v_a_7013_ = lean_ctor_get(v___x_7012_, 0);
lean_inc(v_a_7013_);
v_a_7014_ = lean_ctor_get(v___x_7012_, 1);
lean_inc(v_a_7014_);
lean_dec_ref_known(v___x_7012_, 2);
v___x_7015_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_7013_);
if (v___x_7015_ == 0)
{
lean_object* v___x_7016_; lean_object* v___x_7017_; lean_object* v___x_7018_; lean_object* v___x_7019_; lean_object* v___x_7021_; 
v___x_7016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7016_, 0, v___x_7008_);
v___x_7017_ = lean_array_push(v_fst_7001_, v___x_7016_);
v___x_7018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7018_, 0, v_a_7013_);
v___x_7019_ = lean_array_push(v___x_7017_, v___x_7018_);
lean_inc_ref(v_pendingGroup_6983_);
if (v_isShared_7005_ == 0)
{
lean_ctor_set(v___x_7004_, 1, v_pendingGroup_6983_);
lean_ctor_set(v___x_7004_, 0, v___x_7019_);
v___x_7021_ = v___x_7004_;
goto v_reusejp_7020_;
}
else
{
lean_object* v_reuseFailAlloc_7022_; 
v_reuseFailAlloc_7022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7022_, 0, v___x_7019_);
lean_ctor_set(v_reuseFailAlloc_7022_, 1, v_pendingGroup_6983_);
v___x_7021_ = v_reuseFailAlloc_7022_;
goto v_reusejp_7020_;
}
v_reusejp_7020_:
{
v_a_6990_ = v___x_7021_;
v_a_6991_ = v_a_7014_;
goto v___jp_6989_;
}
}
else
{
lean_object* v___x_7024_; 
lean_dec(v_a_7013_);
if (v_isShared_7005_ == 0)
{
lean_ctor_set(v___x_7004_, 1, v___x_7008_);
v___x_7024_ = v___x_7004_;
goto v_reusejp_7023_;
}
else
{
lean_object* v_reuseFailAlloc_7025_; 
v_reuseFailAlloc_7025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7025_, 0, v_fst_7001_);
lean_ctor_set(v_reuseFailAlloc_7025_, 1, v___x_7008_);
v___x_7024_ = v_reuseFailAlloc_7025_;
goto v_reusejp_7023_;
}
v_reusejp_7023_:
{
v_a_6990_ = v___x_7024_;
v_a_6991_ = v_a_7014_;
goto v___jp_6989_;
}
}
}
else
{
lean_object* v_a_7026_; lean_object* v_a_7027_; lean_object* v___x_7029_; uint8_t v_isShared_7030_; uint8_t v_isSharedCheck_7034_; 
lean_dec_ref(v___x_7008_);
lean_del_object(v___x_7004_);
lean_dec(v_fst_7001_);
lean_dec(v_a_6985_);
lean_dec_ref(v_pendingGroup_6983_);
v_a_7026_ = lean_ctor_get(v___x_7012_, 0);
v_a_7027_ = lean_ctor_get(v___x_7012_, 1);
v_isSharedCheck_7034_ = !lean_is_exclusive(v___x_7012_);
if (v_isSharedCheck_7034_ == 0)
{
v___x_7029_ = v___x_7012_;
v_isShared_7030_ = v_isSharedCheck_7034_;
goto v_resetjp_7028_;
}
else
{
lean_inc(v_a_7027_);
lean_inc(v_a_7026_);
lean_dec(v___x_7012_);
v___x_7029_ = lean_box(0);
v_isShared_7030_ = v_isSharedCheck_7034_;
goto v_resetjp_7028_;
}
v_resetjp_7028_:
{
lean_object* v___x_7032_; 
if (v_isShared_7030_ == 0)
{
v___x_7032_ = v___x_7029_;
goto v_reusejp_7031_;
}
else
{
lean_object* v_reuseFailAlloc_7033_; 
v_reuseFailAlloc_7033_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7033_, 0, v_a_7026_);
lean_ctor_set(v_reuseFailAlloc_7033_, 1, v_a_7027_);
v___x_7032_ = v_reuseFailAlloc_7033_;
goto v_reusejp_7031_;
}
v_reusejp_7031_:
{
return v___x_7032_;
}
}
}
}
v___jp_7035_:
{
lean_object* v___x_7036_; 
v___x_7036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7036_, 0, v_fst_7001_);
lean_ctor_set(v___x_7036_, 1, v___x_7008_);
v_a_6990_ = v___x_7036_;
v_a_6991_ = v_a_7000_;
goto v___jp_6989_;
}
v___jp_7037_:
{
lean_object* v___x_7039_; lean_object* v___x_7040_; uint8_t v___x_7041_; 
v___x_7039_ = lean_unsigned_to_nat(1u);
v___x_7040_ = lean_nat_sub(v___x_6984_, v___x_7039_);
v___x_7041_ = lean_nat_dec_lt(v_a_6985_, v___x_7040_);
lean_dec(v___x_7040_);
if (v___x_7041_ == 0)
{
lean_del_object(v___x_7004_);
goto v___jp_7035_;
}
else
{
if (v___y_7038_ == 0)
{
lean_del_object(v___x_7004_);
goto v___jp_7035_;
}
else
{
uint8_t v___x_7042_; 
lean_inc(v___x_6997_);
v___x_7042_ = l_Lean_Syntax_matchesNull(v___x_6997_, v___x_7006_);
if (v___x_7042_ == 0)
{
lean_inc(v___x_6997_);
v___y_7010_ = v___x_6997_;
goto v___jp_7009_;
}
else
{
lean_object* v___x_7043_; lean_object* v___x_7044_; 
v___x_7043_ = lean_nat_sub(v_a_6985_, v___x_7039_);
v___x_7044_ = lean_array_get_borrowed(v___x_7007_, v_elemsAndSeps_6982_, v___x_7043_);
lean_dec(v___x_7043_);
lean_inc(v___x_7044_);
v___y_7010_ = v___x_7044_;
goto v___jp_7009_;
}
}
}
}
}
}
else
{
lean_object* v_a_7050_; lean_object* v_a_7051_; lean_object* v___x_7053_; uint8_t v_isShared_7054_; uint8_t v_isSharedCheck_7058_; 
lean_dec_ref(v_b_6986_);
lean_dec(v_a_6985_);
lean_dec_ref(v_pendingGroup_6983_);
v_a_7050_ = lean_ctor_get(v___x_6998_, 0);
v_a_7051_ = lean_ctor_get(v___x_6998_, 1);
v_isSharedCheck_7058_ = !lean_is_exclusive(v___x_6998_);
if (v_isSharedCheck_7058_ == 0)
{
v___x_7053_ = v___x_6998_;
v_isShared_7054_ = v_isSharedCheck_7058_;
goto v_resetjp_7052_;
}
else
{
lean_inc(v_a_7051_);
lean_inc(v_a_7050_);
lean_dec(v___x_6998_);
v___x_7053_ = lean_box(0);
v_isShared_7054_ = v_isSharedCheck_7058_;
goto v_resetjp_7052_;
}
v_resetjp_7052_:
{
lean_object* v___x_7056_; 
if (v_isShared_7054_ == 0)
{
v___x_7056_ = v___x_7053_;
goto v_reusejp_7055_;
}
else
{
lean_object* v_reuseFailAlloc_7057_; 
v_reuseFailAlloc_7057_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7057_, 0, v_a_7050_);
lean_ctor_set(v_reuseFailAlloc_7057_, 1, v_a_7051_);
v___x_7056_ = v_reuseFailAlloc_7057_;
goto v_reusejp_7055_;
}
v_reusejp_7055_:
{
return v___x_7056_;
}
}
}
}
v___jp_6989_:
{
lean_object* v___x_6992_; lean_object* v___x_6993_; 
v___x_6992_ = lean_unsigned_to_nat(1u);
v___x_6993_ = lean_nat_add(v_a_6985_, v___x_6992_);
lean_dec(v_a_6985_);
v_a_6985_ = v___x_6993_;
v_b_6986_ = v_a_6990_;
v___y_6988_ = v_a_6991_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg___boxed(lean_object* v_upperBound_7059_, lean_object* v_elemsAndSeps_7060_, lean_object* v_pendingGroup_7061_, lean_object* v___x_7062_, lean_object* v_a_7063_, lean_object* v_b_7064_, lean_object* v___y_7065_, lean_object* v___y_7066_){
_start:
{
lean_object* v_res_7067_; 
v_res_7067_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v_upperBound_7059_, v_elemsAndSeps_7060_, v_pendingGroup_7061_, v___x_7062_, v_a_7063_, v_b_7064_, v___y_7065_, v___y_7066_);
lean_dec_ref(v___y_7065_);
lean_dec(v___x_7062_);
lean_dec_ref(v_elemsAndSeps_7060_);
lean_dec(v_upperBound_7059_);
return v_res_7067_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(lean_object* v_sep_7072_, lean_object* v_stxs_7073_, lean_object* v_a_7074_, lean_object* v_a_7075_){
_start:
{
lean_object* v___x_7076_; lean_object* v___x_7077_; lean_object* v_acc_7078_; lean_object* v___x_7079_; lean_object* v___x_7080_; 
v___x_7076_ = lean_unsigned_to_nat(0u);
v___x_7077_ = lean_array_get_size(v_stxs_7073_);
v_acc_7078_ = ((lean_object*)(l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__0));
v___x_7079_ = ((lean_object*)(l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__1));
v___x_7080_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v___x_7077_, v_stxs_7073_, v_acc_7078_, v___x_7077_, v___x_7076_, v___x_7079_, v_a_7074_, v_a_7075_);
if (lean_obj_tag(v___x_7080_) == 0)
{
lean_object* v_a_7081_; lean_object* v_a_7082_; lean_object* v___x_7084_; uint8_t v_isShared_7085_; uint8_t v_isSharedCheck_7098_; 
v_a_7081_ = lean_ctor_get(v___x_7080_, 0);
v_a_7082_ = lean_ctor_get(v___x_7080_, 1);
v_isSharedCheck_7098_ = !lean_is_exclusive(v___x_7080_);
if (v_isSharedCheck_7098_ == 0)
{
v___x_7084_ = v___x_7080_;
v_isShared_7085_ = v_isSharedCheck_7098_;
goto v_resetjp_7083_;
}
else
{
lean_inc(v_a_7082_);
lean_inc(v_a_7081_);
lean_dec(v___x_7080_);
v___x_7084_ = lean_box(0);
v_isShared_7085_ = v_isSharedCheck_7098_;
goto v_resetjp_7083_;
}
v_resetjp_7083_:
{
lean_object* v_fst_7086_; lean_object* v_snd_7087_; lean_object* v___x_7088_; uint8_t v___x_7089_; 
v_fst_7086_ = lean_ctor_get(v_a_7081_, 0);
lean_inc(v_fst_7086_);
v_snd_7087_ = lean_ctor_get(v_a_7081_, 1);
lean_inc(v_snd_7087_);
lean_dec(v_a_7081_);
v___x_7088_ = lean_array_get_size(v_snd_7087_);
v___x_7089_ = lean_nat_dec_eq(v___x_7088_, v___x_7076_);
if (v___x_7089_ == 0)
{
lean_object* v___x_7090_; lean_object* v___x_7091_; lean_object* v___x_7093_; 
v___x_7090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7090_, 0, v_snd_7087_);
v___x_7091_ = lean_array_push(v_fst_7086_, v___x_7090_);
if (v_isShared_7085_ == 0)
{
lean_ctor_set(v___x_7084_, 0, v___x_7091_);
v___x_7093_ = v___x_7084_;
goto v_reusejp_7092_;
}
else
{
lean_object* v_reuseFailAlloc_7094_; 
v_reuseFailAlloc_7094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7094_, 0, v___x_7091_);
lean_ctor_set(v_reuseFailAlloc_7094_, 1, v_a_7082_);
v___x_7093_ = v_reuseFailAlloc_7094_;
goto v_reusejp_7092_;
}
v_reusejp_7092_:
{
return v___x_7093_;
}
}
else
{
lean_object* v___x_7096_; 
lean_dec(v_snd_7087_);
if (v_isShared_7085_ == 0)
{
lean_ctor_set(v___x_7084_, 0, v_fst_7086_);
v___x_7096_ = v___x_7084_;
goto v_reusejp_7095_;
}
else
{
lean_object* v_reuseFailAlloc_7097_; 
v_reuseFailAlloc_7097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7097_, 0, v_fst_7086_);
lean_ctor_set(v_reuseFailAlloc_7097_, 1, v_a_7082_);
v___x_7096_ = v_reuseFailAlloc_7097_;
goto v_reusejp_7095_;
}
v_reusejp_7095_:
{
return v___x_7096_;
}
}
}
}
else
{
lean_object* v_a_7099_; lean_object* v_a_7100_; lean_object* v___x_7102_; uint8_t v_isShared_7103_; uint8_t v_isSharedCheck_7107_; 
v_a_7099_ = lean_ctor_get(v___x_7080_, 0);
v_a_7100_ = lean_ctor_get(v___x_7080_, 1);
v_isSharedCheck_7107_ = !lean_is_exclusive(v___x_7080_);
if (v_isSharedCheck_7107_ == 0)
{
v___x_7102_ = v___x_7080_;
v_isShared_7103_ = v_isSharedCheck_7107_;
goto v_resetjp_7101_;
}
else
{
lean_inc(v_a_7100_);
lean_inc(v_a_7099_);
lean_dec(v___x_7080_);
v___x_7102_ = lean_box(0);
v_isShared_7103_ = v_isSharedCheck_7107_;
goto v_resetjp_7101_;
}
v_resetjp_7101_:
{
lean_object* v___x_7105_; 
if (v_isShared_7103_ == 0)
{
v___x_7105_ = v___x_7102_;
goto v_reusejp_7104_;
}
else
{
lean_object* v_reuseFailAlloc_7106_; 
v_reuseFailAlloc_7106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7106_, 0, v_a_7099_);
lean_ctor_set(v_reuseFailAlloc_7106_, 1, v_a_7100_);
v___x_7105_ = v_reuseFailAlloc_7106_;
goto v_reusejp_7104_;
}
v_reusejp_7104_:
{
return v___x_7105_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___boxed(lean_object* v_sep_7108_, lean_object* v_stxs_7109_, lean_object* v_a_7110_, lean_object* v_a_7111_){
_start:
{
lean_object* v_res_7112_; 
v_res_7112_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7108_, v_stxs_7109_, v_a_7110_, v_a_7111_);
lean_dec_ref(v_a_7110_);
lean_dec_ref(v_stxs_7109_);
lean_dec_ref(v_sep_7108_);
return v_res_7112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups(lean_object* v_ks_7113_, lean_object* v_sep_7114_, lean_object* v_stxs_7115_, lean_object* v_a_7116_, lean_object* v_a_7117_){
_start:
{
lean_object* v___x_7118_; 
v___x_7118_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7114_, v_stxs_7115_, v_a_7116_, v_a_7117_);
return v___x_7118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___boxed(lean_object* v_ks_7119_, lean_object* v_sep_7120_, lean_object* v_stxs_7121_, lean_object* v_a_7122_, lean_object* v_a_7123_){
_start:
{
lean_object* v_res_7124_; 
v_res_7124_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups(v_ks_7119_, v_sep_7120_, v_stxs_7121_, v_a_7122_, v_a_7123_);
lean_dec_ref(v_a_7122_);
lean_dec_ref(v_stxs_7121_);
lean_dec_ref(v_sep_7120_);
lean_dec(v_ks_7119_);
return v_res_7124_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0(lean_object* v_upperBound_7125_, lean_object* v_elemsAndSeps_7126_, lean_object* v_sep_7127_, lean_object* v_pendingGroup_7128_, lean_object* v___x_7129_, lean_object* v_inst_7130_, lean_object* v_R_7131_, lean_object* v_a_7132_, lean_object* v_b_7133_, lean_object* v_c_7134_, lean_object* v___y_7135_, lean_object* v___y_7136_){
_start:
{
lean_object* v___x_7137_; 
v___x_7137_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v_upperBound_7125_, v_elemsAndSeps_7126_, v_pendingGroup_7128_, v___x_7129_, v_a_7132_, v_b_7133_, v___y_7135_, v___y_7136_);
return v___x_7137_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___boxed(lean_object* v_upperBound_7138_, lean_object* v_elemsAndSeps_7139_, lean_object* v_sep_7140_, lean_object* v_pendingGroup_7141_, lean_object* v___x_7142_, lean_object* v_inst_7143_, lean_object* v_R_7144_, lean_object* v_a_7145_, lean_object* v_b_7146_, lean_object* v_c_7147_, lean_object* v___y_7148_, lean_object* v___y_7149_){
_start:
{
lean_object* v_res_7150_; 
v_res_7150_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0(v_upperBound_7138_, v_elemsAndSeps_7139_, v_sep_7140_, v_pendingGroup_7141_, v___x_7142_, v_inst_7143_, v_R_7144_, v_a_7145_, v_b_7146_, v_c_7147_, v___y_7148_, v___y_7149_);
lean_dec_ref(v___y_7148_);
lean_dec(v___x_7142_);
lean_dec_ref(v_sep_7140_);
lean_dec_ref(v_elemsAndSeps_7139_);
lean_dec(v_upperBound_7138_);
return v_res_7150_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(lean_object* v_sep_7154_, size_t v_sz_7155_, size_t v_i_7156_, lean_object* v_bs_7157_){
_start:
{
uint8_t v___x_7158_; 
v___x_7158_ = lean_usize_dec_lt(v_i_7156_, v_sz_7155_);
if (v___x_7158_ == 0)
{
lean_dec_ref(v_sep_7154_);
return v_bs_7157_;
}
else
{
lean_object* v_v_7159_; lean_object* v___x_7160_; lean_object* v_bs_x27_7161_; lean_object* v___y_7163_; 
v_v_7159_ = lean_array_uget(v_bs_7157_, v_i_7156_);
v___x_7160_ = lean_unsigned_to_nat(0u);
v_bs_x27_7161_ = lean_array_uset(v_bs_7157_, v_i_7156_, v___x_7160_);
if (lean_obj_tag(v_v_7159_) == 0)
{
lean_object* v_g_7168_; lean_object* v___x_7169_; lean_object* v___x_7170_; 
v_g_7168_ = lean_ctor_get(v_v_7159_, 0);
lean_inc_ref(v_g_7168_);
lean_dec_ref_known(v_v_7159_, 1);
v___x_7169_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___closed__0));
lean_inc_ref(v_sep_7154_);
v___x_7170_ = l_Lean_Fmt_Layouts_sepArray(v_sep_7154_, v_g_7168_, v___x_7169_);
lean_dec_ref(v_g_7168_);
v___y_7163_ = v___x_7170_;
goto v___jp_7162_;
}
else
{
lean_object* v_t_7171_; 
v_t_7171_ = lean_ctor_get(v_v_7159_, 0);
lean_inc_ref(v_t_7171_);
lean_dec_ref_known(v_v_7159_, 1);
v___y_7163_ = v_t_7171_;
goto v___jp_7162_;
}
v___jp_7162_:
{
size_t v___x_7164_; size_t v___x_7165_; lean_object* v___x_7166_; 
v___x_7164_ = ((size_t)1ULL);
v___x_7165_ = lean_usize_add(v_i_7156_, v___x_7164_);
v___x_7166_ = lean_array_uset(v_bs_x27_7161_, v_i_7156_, v___y_7163_);
v_i_7156_ = v___x_7165_;
v_bs_7157_ = v___x_7166_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___boxed(lean_object* v_sep_7172_, lean_object* v_sz_7173_, lean_object* v_i_7174_, lean_object* v_bs_7175_){
_start:
{
size_t v_sz_boxed_7176_; size_t v_i_boxed_7177_; lean_object* v_res_7178_; 
v_sz_boxed_7176_ = lean_unbox_usize(v_sz_7173_);
lean_dec(v_sz_7173_);
v_i_boxed_7177_ = lean_unbox_usize(v_i_7174_);
lean_dec(v_i_7174_);
v_res_7178_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(v_sep_7172_, v_sz_boxed_7176_, v_i_boxed_7177_, v_bs_7175_);
return v_res_7178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(lean_object* v_sep_7179_, lean_object* v_stxs_7180_, lean_object* v_a_7181_, lean_object* v_a_7182_){
_start:
{
lean_object* v___x_7183_; 
v___x_7183_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7179_, v_stxs_7180_, v_a_7181_, v_a_7182_);
if (lean_obj_tag(v___x_7183_) == 0)
{
lean_object* v_a_7184_; lean_object* v_a_7185_; lean_object* v___x_7187_; uint8_t v_isShared_7188_; uint8_t v_isSharedCheck_7196_; 
v_a_7184_ = lean_ctor_get(v___x_7183_, 0);
v_a_7185_ = lean_ctor_get(v___x_7183_, 1);
v_isSharedCheck_7196_ = !lean_is_exclusive(v___x_7183_);
if (v_isSharedCheck_7196_ == 0)
{
v___x_7187_ = v___x_7183_;
v_isShared_7188_ = v_isSharedCheck_7196_;
goto v_resetjp_7186_;
}
else
{
lean_inc(v_a_7185_);
lean_inc(v_a_7184_);
lean_dec(v___x_7183_);
v___x_7187_ = lean_box(0);
v_isShared_7188_ = v_isSharedCheck_7196_;
goto v_resetjp_7186_;
}
v_resetjp_7186_:
{
size_t v_sz_7189_; size_t v___x_7190_; lean_object* v___x_7191_; lean_object* v___x_7192_; lean_object* v___x_7194_; 
v_sz_7189_ = lean_array_size(v_a_7184_);
v___x_7190_ = ((size_t)0ULL);
v___x_7191_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(v_sep_7179_, v_sz_7189_, v___x_7190_, v_a_7184_);
v___x_7192_ = l_Lean_Fmt_TaggedDoc_join(v___x_7191_);
if (v_isShared_7188_ == 0)
{
lean_ctor_set(v___x_7187_, 0, v___x_7192_);
v___x_7194_ = v___x_7187_;
goto v_reusejp_7193_;
}
else
{
lean_object* v_reuseFailAlloc_7195_; 
v_reuseFailAlloc_7195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7195_, 0, v___x_7192_);
lean_ctor_set(v_reuseFailAlloc_7195_, 1, v_a_7185_);
v___x_7194_ = v_reuseFailAlloc_7195_;
goto v_reusejp_7193_;
}
v_reusejp_7193_:
{
return v___x_7194_;
}
}
}
else
{
lean_object* v_a_7197_; lean_object* v_a_7198_; lean_object* v___x_7200_; uint8_t v_isShared_7201_; uint8_t v_isSharedCheck_7205_; 
lean_dec_ref(v_sep_7179_);
v_a_7197_ = lean_ctor_get(v___x_7183_, 0);
v_a_7198_ = lean_ctor_get(v___x_7183_, 1);
v_isSharedCheck_7205_ = !lean_is_exclusive(v___x_7183_);
if (v_isSharedCheck_7205_ == 0)
{
v___x_7200_ = v___x_7183_;
v_isShared_7201_ = v_isSharedCheck_7205_;
goto v_resetjp_7199_;
}
else
{
lean_inc(v_a_7198_);
lean_inc(v_a_7197_);
lean_dec(v___x_7183_);
v___x_7200_ = lean_box(0);
v_isShared_7201_ = v_isSharedCheck_7205_;
goto v_resetjp_7199_;
}
v_resetjp_7199_:
{
lean_object* v___x_7203_; 
if (v_isShared_7201_ == 0)
{
v___x_7203_ = v___x_7200_;
goto v_reusejp_7202_;
}
else
{
lean_object* v_reuseFailAlloc_7204_; 
v_reuseFailAlloc_7204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7204_, 0, v_a_7197_);
lean_ctor_set(v_reuseFailAlloc_7204_, 1, v_a_7198_);
v___x_7203_ = v_reuseFailAlloc_7204_;
goto v_reusejp_7202_;
}
v_reusejp_7202_:
{
return v___x_7203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg___boxed(lean_object* v_sep_7206_, lean_object* v_stxs_7207_, lean_object* v_a_7208_, lean_object* v_a_7209_){
_start:
{
lean_object* v_res_7210_; 
v_res_7210_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(v_sep_7206_, v_stxs_7207_, v_a_7208_, v_a_7209_);
lean_dec_ref(v_a_7208_);
lean_dec_ref(v_stxs_7207_);
return v_res_7210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments(lean_object* v_ks_7211_, lean_object* v_sep_7212_, lean_object* v_stxs_7213_, lean_object* v_a_7214_, lean_object* v_a_7215_){
_start:
{
lean_object* v___x_7216_; 
v___x_7216_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(v_sep_7212_, v_stxs_7213_, v_a_7214_, v_a_7215_);
return v___x_7216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___boxed(lean_object* v_ks_7217_, lean_object* v_sep_7218_, lean_object* v_stxs_7219_, lean_object* v_a_7220_, lean_object* v_a_7221_){
_start:
{
lean_object* v_res_7222_; 
v_res_7222_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments(v_ks_7217_, v_sep_7218_, v_stxs_7219_, v_a_7220_, v_a_7221_);
lean_dec_ref(v_a_7220_);
lean_dec_ref(v_stxs_7219_);
lean_dec(v_ks_7217_);
return v_res_7222_;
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
