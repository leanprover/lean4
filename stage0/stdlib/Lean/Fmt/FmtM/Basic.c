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
LEAN_EXPORT lean_object* l_Lean_FmtM_run___redArg(lean_object* v_ctx_322_, lean_object* v_act_323_){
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
lean_object* v___x_333_; 
v___x_333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_333_, 0, v___x_332_);
return v___x_333_;
}
}
}
else
{
lean_object* v_a_336_; lean_object* v___x_337_; 
v_a_336_ = lean_ctor_get(v_r_325_, 0);
lean_inc(v_a_336_);
lean_dec_ref_known(v_r_325_, 2);
v___x_337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_337_, 0, v_a_336_);
return v___x_337_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_FmtM_run(lean_object* v_00_u03b1_338_, lean_object* v_ctx_339_, lean_object* v_act_340_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l_Lean_FmtM_run___redArg(v_ctx_339_, v_act_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0(lean_object* v_00_u03b1_342_, lean_object* v_v_343_, lean_object* v_x_344_, lean_object* v___y_345_){
_start:
{
lean_object* v_toBacktrackableState_346_; lean_object* v_shareCommonState_347_; lean_object* v_freshTagId_348_; lean_object* v_missingFormatters_349_; lean_object* v_partialFormatters_350_; lean_object* v_missingChoiceResolutions_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_369_; 
v_toBacktrackableState_346_ = lean_ctor_get(v___y_345_, 0);
v_shareCommonState_347_ = lean_ctor_get(v___y_345_, 1);
v_freshTagId_348_ = lean_ctor_get(v___y_345_, 2);
v_missingFormatters_349_ = lean_ctor_get(v___y_345_, 3);
v_partialFormatters_350_ = lean_ctor_get(v___y_345_, 4);
v_missingChoiceResolutions_351_ = lean_ctor_get(v___y_345_, 5);
v_isSharedCheck_369_ = !lean_is_exclusive(v___y_345_);
if (v_isSharedCheck_369_ == 0)
{
v___x_353_ = v___y_345_;
v_isShared_354_ = v_isSharedCheck_369_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_missingChoiceResolutions_351_);
lean_inc(v_partialFormatters_350_);
lean_inc(v_missingFormatters_349_);
lean_inc(v_freshTagId_348_);
lean_inc(v_shareCommonState_347_);
lean_inc(v_toBacktrackableState_346_);
lean_dec(v___y_345_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_369_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v_fst_357_; lean_object* v_snd_358_; lean_object* v___x_360_; uint8_t v_isShared_361_; uint8_t v_isSharedCheck_368_; 
v___x_355_ = l_Lean_ShareCommon_objectFactory;
v___x_356_ = lean_state_sharecommon(v___x_355_, v_shareCommonState_347_, v_v_343_);
v_fst_357_ = lean_ctor_get(v___x_356_, 0);
v_snd_358_ = lean_ctor_get(v___x_356_, 1);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_356_);
if (v_isSharedCheck_368_ == 0)
{
v___x_360_ = v___x_356_;
v_isShared_361_ = v_isSharedCheck_368_;
goto v_resetjp_359_;
}
else
{
lean_inc(v_snd_358_);
lean_inc(v_fst_357_);
lean_dec(v___x_356_);
v___x_360_ = lean_box(0);
v_isShared_361_ = v_isSharedCheck_368_;
goto v_resetjp_359_;
}
v_resetjp_359_:
{
lean_object* v___x_363_; 
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 1, v_snd_358_);
v___x_363_ = v___x_353_;
goto v_reusejp_362_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v_toBacktrackableState_346_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v_snd_358_);
lean_ctor_set(v_reuseFailAlloc_367_, 2, v_freshTagId_348_);
lean_ctor_set(v_reuseFailAlloc_367_, 3, v_missingFormatters_349_);
lean_ctor_set(v_reuseFailAlloc_367_, 4, v_partialFormatters_350_);
lean_ctor_set(v_reuseFailAlloc_367_, 5, v_missingChoiceResolutions_351_);
v___x_363_ = v_reuseFailAlloc_367_;
goto v_reusejp_362_;
}
v_reusejp_362_:
{
lean_object* v___x_365_; 
if (v_isShared_361_ == 0)
{
lean_ctor_set(v___x_360_, 1, v___x_363_);
v___x_365_ = v___x_360_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v_fst_357_);
lean_ctor_set(v_reuseFailAlloc_366_, 1, v___x_363_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0___boxed(lean_object* v_00_u03b1_370_, lean_object* v_v_371_, lean_object* v_x_372_, lean_object* v___y_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l___private_Lean_Fmt_FmtM_Basic_0__instMonadShareCommonFmtM___lam__0(v_00_u03b1_370_, v_v_371_, v_x_372_, v___y_373_);
lean_dec_ref(v_x_372_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_FormattedWhitespace_merge(lean_object* v_t1_377_, lean_object* v_t2_378_){
_start:
{
lean_object* v_formattedLeadingRanges_379_; lean_object* v_formattedTrailingRanges_380_; lean_object* v_formattedLeadingRanges_381_; lean_object* v_formattedTrailingRanges_382_; lean_object* v___x_384_; uint8_t v_isShared_385_; uint8_t v_isSharedCheck_391_; 
v_formattedLeadingRanges_379_ = lean_ctor_get(v_t1_377_, 0);
lean_inc_ref(v_formattedLeadingRanges_379_);
v_formattedTrailingRanges_380_ = lean_ctor_get(v_t1_377_, 1);
lean_inc_ref(v_formattedTrailingRanges_380_);
lean_dec_ref(v_t1_377_);
v_formattedLeadingRanges_381_ = lean_ctor_get(v_t2_378_, 0);
v_formattedTrailingRanges_382_ = lean_ctor_get(v_t2_378_, 1);
v_isSharedCheck_391_ = !lean_is_exclusive(v_t2_378_);
if (v_isSharedCheck_391_ == 0)
{
v___x_384_ = v_t2_378_;
v_isShared_385_ = v_isSharedCheck_391_;
goto v_resetjp_383_;
}
else
{
lean_inc(v_formattedTrailingRanges_382_);
lean_inc(v_formattedLeadingRanges_381_);
lean_dec(v_t2_378_);
v___x_384_ = lean_box(0);
v_isShared_385_ = v_isSharedCheck_391_;
goto v_resetjp_383_;
}
v_resetjp_383_:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_389_; 
v___x_386_ = l_Array_append___redArg(v_formattedLeadingRanges_379_, v_formattedLeadingRanges_381_);
lean_dec_ref(v_formattedLeadingRanges_381_);
v___x_387_ = l_Array_append___redArg(v_formattedTrailingRanges_380_, v_formattedTrailingRanges_382_);
lean_dec_ref(v_formattedTrailingRanges_382_);
if (v_isShared_385_ == 0)
{
lean_ctor_set(v___x_384_, 1, v___x_387_);
lean_ctor_set(v___x_384_, 0, v___x_386_);
v___x_389_ = v___x_384_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v___x_386_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v___x_387_);
v___x_389_ = v_reuseFailAlloc_390_;
goto v_reusejp_388_;
}
v_reusejp_388_:
{
return v___x_389_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___redArg(lean_object* v_stx_392_, lean_object* v_i_393_, lean_object* v_a_394_){
_start:
{
lean_object* v_arg_395_; uint8_t v___x_396_; 
v_arg_395_ = l_Lean_Syntax_getArg(v_stx_392_, v_i_393_);
v___x_396_ = l_Lean_Syntax_isMissing(v_arg_395_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; 
v___x_397_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_397_, 0, v_arg_395_);
lean_ctor_set(v___x_397_, 1, v_a_394_);
return v___x_397_;
}
else
{
lean_object* v___x_398_; lean_object* v___x_399_; 
lean_dec(v_arg_395_);
v___x_398_ = l_Lean_Fmt_Error_partialFormatter;
v___x_399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_399_, 0, v___x_398_);
lean_ctor_set(v___x_399_, 1, v_a_394_);
return v___x_399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___redArg___boxed(lean_object* v_stx_400_, lean_object* v_i_401_, lean_object* v_a_402_){
_start:
{
lean_object* v_res_403_; 
v_res_403_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_400_, v_i_401_, v_a_402_);
lean_dec(v_i_401_);
lean_dec(v_stx_400_);
return v_res_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21(lean_object* v_stx_404_, lean_object* v_i_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_404_, v_i_405_, v_a_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getStxArg_x21___boxed(lean_object* v_stx_409_, lean_object* v_i_410_, lean_object* v_a_411_, lean_object* v_a_412_){
_start:
{
lean_object* v_res_413_; 
v_res_413_ = l_Lean_Fmt_getStxArg_x21(v_stx_409_, v_i_410_, v_a_411_, v_a_412_);
lean_dec_ref(v_a_411_);
lean_dec(v_i_410_);
lean_dec(v_stx_409_);
return v_res_413_;
}
}
static lean_object* _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0(void){
_start:
{
lean_object* v___x_414_; lean_object* v___f_415_; 
v___x_414_ = l_Lean_Fmt_instInhabitedError_default;
v___f_415_ = lean_alloc_closure((void*)(l_EStateM_instInhabited___redArg___lam__0), 2, 1);
lean_closure_set(v___f_415_, 0, v___x_414_);
return v___f_415_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(lean_object* v_msg_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v___f_419_; lean_object* v___f_420_; lean_object* v___x_435__overap_421_; lean_object* v___x_422_; 
v___f_419_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0);
v___f_420_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_420_, 0, v___f_419_);
v___x_435__overap_421_ = lean_panic_fn_borrowed(v___f_420_, v_msg_416_);
lean_dec_ref(v___f_420_);
lean_inc_ref(v___y_417_);
v___x_422_ = lean_apply_2(v___x_435__overap_421_, v___y_417_, v___y_418_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___boxed(lean_object* v_msg_423_, lean_object* v___y_424_, lean_object* v___y_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(v_msg_423_, v___y_424_, v___y_425_);
lean_dec_ref(v___y_424_);
return v_res_426_;
}
}
static lean_object* _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_427_ = l_Lean_Fmt_instInhabitedSyntaxLineInfo_default;
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_429_, 0, v___x_428_);
lean_ctor_set(v___x_429_, 1, v___x_427_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(lean_object* v_msg_430_){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; 
v___x_431_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1___closed__0);
v___x_432_ = lean_panic_fn_borrowed(v___x_431_, v_msg_430_);
return v___x_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__0(lean_object* v_x_433_){
_start:
{
lean_object* v_startPos_434_; 
v_startPos_434_ = lean_ctor_get(v_x_433_, 4);
lean_inc(v_startPos_434_);
return v_startPos_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___lam__0___boxed(lean_object* v_x_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Lean_Fmt_getLineInfo_x21___lam__0(v_x_435_);
lean_dec_ref(v_x_435_);
return v_res_436_;
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfo_x21___closed__3(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_440_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__2));
v___x_441_ = lean_unsigned_to_nat(2u);
v___x_442_ = lean_unsigned_to_nat(87u);
v___x_443_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__1));
v___x_444_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_445_ = l_mkPanicMessageWithDecl(v___x_444_, v___x_443_, v___x_442_, v___x_441_, v___x_440_);
return v___x_445_;
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfo_x21___closed__9(void){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_451_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__8));
v___x_452_ = lean_unsigned_to_nat(14u);
v___x_453_ = lean_unsigned_to_nat(22u);
v___x_454_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__7));
v___x_455_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__6));
v___x_456_ = l_mkPanicMessageWithDecl(v___x_455_, v___x_454_, v___x_453_, v___x_452_, v___x_451_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21(lean_object* v_pos_457_, lean_object* v_a_458_, lean_object* v_a_459_){
_start:
{
lean_object* v___y_464_; lean_object* v_lineInfos_478_; lean_object* v___f_479_; lean_object* v___f_480_; lean_object* v___x_481_; 
v_lineInfos_478_ = lean_ctor_get(v_a_458_, 4);
v___f_479_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_480_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
lean_inc(v_pos_457_);
v___x_481_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_478_, v_pos_457_, v___f_479_, v___f_480_);
if (!lean_is_scalar(v___x_481_))
{
lean_object* v_val_484_; 
v_val_484_ = lean_ctor_get(v___x_481_, 0);
lean_inc(v_val_484_);
lean_dec_ref_known(v___x_481_, 1);
v___y_464_ = v_val_484_;
goto v___jp_463_;
}
else
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_483_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_482_);
v___y_464_ = v___x_483_;
goto v___jp_463_;
}
v___jp_460_:
{
lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_461_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__3, &l_Lean_Fmt_getLineInfo_x21___closed__3_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__3);
v___x_462_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0(v___x_461_, v_a_458_, v_a_459_);
return v___x_462_;
}
v___jp_463_:
{
lean_object* v_snd_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_476_; 
v_snd_465_ = lean_ctor_get(v___y_464_, 1);
v_isSharedCheck_476_ = !lean_is_exclusive(v___y_464_);
if (v_isSharedCheck_476_ == 0)
{
lean_object* v_unused_477_; 
v_unused_477_ = lean_ctor_get(v___y_464_, 0);
lean_dec(v_unused_477_);
v___x_467_ = v___y_464_;
v_isShared_468_ = v_isSharedCheck_476_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_snd_465_);
lean_dec(v___y_464_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_476_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
lean_object* v_startPos_469_; lean_object* v_endPos_470_; uint8_t v___x_471_; 
v_startPos_469_ = lean_ctor_get(v_snd_465_, 4);
v_endPos_470_ = lean_ctor_get(v_snd_465_, 5);
v___x_471_ = lean_nat_dec_le(v_startPos_469_, v_pos_457_);
if (v___x_471_ == 0)
{
lean_del_object(v___x_467_);
lean_dec(v_snd_465_);
lean_dec(v_pos_457_);
goto v___jp_460_;
}
else
{
uint8_t v___x_472_; 
v___x_472_ = lean_nat_dec_le(v_pos_457_, v_endPos_470_);
lean_dec(v_pos_457_);
if (v___x_472_ == 0)
{
lean_del_object(v___x_467_);
lean_dec(v_snd_465_);
goto v___jp_460_;
}
else
{
lean_object* v___x_474_; 
if (v_isShared_468_ == 0)
{
lean_ctor_set(v___x_467_, 1, v_a_459_);
lean_ctor_set(v___x_467_, 0, v_snd_465_);
v___x_474_ = v___x_467_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_475_; 
v_reuseFailAlloc_475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_475_, 0, v_snd_465_);
lean_ctor_set(v_reuseFailAlloc_475_, 1, v_a_459_);
v___x_474_ = v_reuseFailAlloc_475_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
return v___x_474_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfo_x21___boxed(lean_object* v_pos_485_, lean_object* v_a_486_, lean_object* v_a_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l_Lean_Fmt_getLineInfo_x21(v_pos_485_, v_a_486_, v_a_487_);
lean_dec_ref(v_a_486_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfos_spec__1(lean_object* v_msg_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
lean_object* v___f_492_; lean_object* v___f_493_; lean_object* v___x_994__overap_494_; lean_object* v___x_495_; 
v___f_492_ = lean_obj_once(&l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0, &l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0_once, _init_l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__0___closed__0);
v___f_493_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_493_, 0, v___f_492_);
v___x_994__overap_494_ = lean_panic_fn_borrowed(v___f_493_, v_msg_489_);
lean_dec_ref(v___f_493_);
lean_inc_ref(v___y_490_);
v___x_495_ = lean_apply_2(v___x_994__overap_494_, v___y_490_, v___y_491_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_getLineInfos_spec__1___boxed(lean_object* v_msg_496_, lean_object* v___y_497_, lean_object* v___y_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l_panic___at___00Lean_Fmt_getLineInfos_spec__1(v_msg_496_, v___y_497_, v___y_498_);
lean_dec_ref(v___y_497_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(lean_object* v_a_500_, lean_object* v_b_501_){
_start:
{
lean_object* v_array_502_; lean_object* v_start_503_; lean_object* v_stop_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_517_; 
v_array_502_ = lean_ctor_get(v_a_500_, 0);
v_start_503_ = lean_ctor_get(v_a_500_, 1);
v_stop_504_ = lean_ctor_get(v_a_500_, 2);
v_isSharedCheck_517_ = !lean_is_exclusive(v_a_500_);
if (v_isSharedCheck_517_ == 0)
{
v___x_506_ = v_a_500_;
v_isShared_507_ = v_isSharedCheck_517_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_stop_504_);
lean_inc(v_start_503_);
lean_inc(v_array_502_);
lean_dec(v_a_500_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_517_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
uint8_t v___x_508_; 
v___x_508_ = lean_nat_dec_lt(v_start_503_, v_stop_504_);
if (v___x_508_ == 0)
{
lean_del_object(v___x_506_);
lean_dec(v_stop_504_);
lean_dec(v_start_503_);
lean_dec_ref(v_array_502_);
return v_b_501_;
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_512_; 
v___x_509_ = lean_unsigned_to_nat(1u);
v___x_510_ = lean_nat_add(v_start_503_, v___x_509_);
lean_inc_ref(v_array_502_);
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 1, v___x_510_);
v___x_512_ = v___x_506_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_array_502_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v___x_510_);
lean_ctor_set(v_reuseFailAlloc_516_, 2, v_stop_504_);
v___x_512_ = v_reuseFailAlloc_516_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = lean_array_fget(v_array_502_, v_start_503_);
lean_dec(v_start_503_);
lean_dec_ref(v_array_502_);
v___x_514_ = lean_array_push(v_b_501_, v___x_513_);
v_a_500_ = v___x_512_;
v_b_501_ = v___x_514_;
goto _start;
}
}
}
}
}
static lean_object* _init_l_Lean_Fmt_getLineInfos___closed__3(void){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_522_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__2));
v___x_523_ = lean_unsigned_to_nat(2u);
v___x_524_ = lean_unsigned_to_nat(95u);
v___x_525_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__1));
v___x_526_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_527_ = l_mkPanicMessageWithDecl(v___x_526_, v___x_525_, v___x_524_, v___x_523_, v___x_522_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfos(lean_object* v_pos_528_, lean_object* v_tailPos_529_, lean_object* v_a_530_, lean_object* v_a_531_){
_start:
{
lean_object* v_lineInfos_532_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___f_555_; lean_object* v___f_556_; lean_object* v___y_558_; lean_object* v___x_564_; 
v_lineInfos_532_ = lean_ctor_get(v_a_530_, 4);
v___f_555_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_556_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_564_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_532_, v_pos_528_, v___f_555_, v___f_556_);
if (!lean_is_scalar(v___x_564_))
{
lean_object* v_val_567_; 
v_val_567_ = lean_ctor_get(v___x_564_, 0);
lean_inc(v_val_567_);
lean_dec_ref_known(v___x_564_, 1);
v___y_558_ = v_val_567_;
goto v___jp_557_;
}
else
{
lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_565_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_566_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_565_);
v___y_558_ = v___x_566_;
goto v___jp_557_;
}
v___jp_533_:
{
lean_object* v_fst_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_553_; 
v_fst_536_ = lean_ctor_get(v___y_535_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v___y_535_);
if (v_isSharedCheck_553_ == 0)
{
lean_object* v_unused_554_; 
v_unused_554_ = lean_ctor_get(v___y_535_, 1);
lean_dec(v_unused_554_);
v___x_538_ = v___y_535_;
v_isShared_539_ = v_isSharedCheck_553_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_fst_536_);
lean_dec(v___y_535_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_553_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; uint8_t v___x_547_; 
v___x_540_ = lean_unsigned_to_nat(1u);
v___x_541_ = lean_nat_add(v_fst_536_, v___x_540_);
lean_dec(v_fst_536_);
lean_inc_ref(v_lineInfos_532_);
v___x_542_ = l_Array_toSubarray___redArg(v_lineInfos_532_, v___y_534_, v___x_541_);
v___x_543_ = lean_unsigned_to_nat(0u);
v___x_544_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__0));
v___x_545_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v___x_542_, v___x_544_);
v___x_546_ = lean_array_get_size(v___x_545_);
v___x_547_ = lean_nat_dec_eq(v___x_546_, v___x_543_);
if (v___x_547_ == 0)
{
lean_object* v___x_549_; 
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 1, v_a_531_);
lean_ctor_set(v___x_538_, 0, v___x_545_);
v___x_549_ = v___x_538_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v___x_545_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v_a_531_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
return v___x_549_;
}
}
else
{
lean_object* v___x_551_; lean_object* v___x_552_; 
lean_dec_ref(v___x_545_);
lean_del_object(v___x_538_);
v___x_551_ = lean_obj_once(&l_Lean_Fmt_getLineInfos___closed__3, &l_Lean_Fmt_getLineInfos___closed__3_once, _init_l_Lean_Fmt_getLineInfos___closed__3);
v___x_552_ = l_panic___at___00Lean_Fmt_getLineInfos_spec__1(v___x_551_, v_a_530_, v_a_531_);
return v___x_552_;
}
}
}
v___jp_557_:
{
lean_object* v_fst_559_; lean_object* v___x_560_; 
v_fst_559_ = lean_ctor_get(v___y_558_, 0);
lean_inc(v_fst_559_);
lean_dec_ref(v___y_558_);
v___x_560_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_532_, v_tailPos_529_, v___f_555_, v___f_556_);
if (!lean_is_scalar(v___x_560_))
{
lean_object* v_val_563_; 
v_val_563_ = lean_ctor_get(v___x_560_, 0);
lean_inc(v_val_563_);
lean_dec_ref_known(v___x_560_, 1);
v___y_534_ = v_fst_559_;
v___y_535_ = v_val_563_;
goto v___jp_533_;
}
else
{
lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_561_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_562_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_561_);
v___y_534_ = v_fst_559_;
v___y_535_ = v___x_562_;
goto v___jp_533_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getLineInfos___boxed(lean_object* v_pos_568_, lean_object* v_tailPos_569_, lean_object* v_a_570_, lean_object* v_a_571_){
_start:
{
lean_object* v_res_572_; 
v_res_572_ = l_Lean_Fmt_getLineInfos(v_pos_568_, v_tailPos_569_, v_a_570_, v_a_571_);
lean_dec_ref(v_a_570_);
return v_res_572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0(lean_object* v_inst_573_, lean_object* v_R_574_, lean_object* v_a_575_, lean_object* v_b_576_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v_a_575_, v_b_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getNextLineInfo_x3f(lean_object* v_pos_578_, lean_object* v_a_579_, lean_object* v_a_580_){
_start:
{
lean_object* v_lineInfos_581_; lean_object* v___y_583_; lean_object* v___f_603_; lean_object* v___f_604_; lean_object* v___x_605_; 
v_lineInfos_581_ = lean_ctor_get(v_a_579_, 4);
v___f_603_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_604_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_605_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_581_, v_pos_578_, v___f_603_, v___f_604_);
if (!lean_is_scalar(v___x_605_))
{
lean_object* v_val_608_; 
v_val_608_ = lean_ctor_get(v___x_605_, 0);
lean_inc(v_val_608_);
lean_dec_ref_known(v___x_605_, 1);
v___y_583_ = v_val_608_;
goto v___jp_582_;
}
else
{
lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_606_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_607_ = l_panic___at___00Lean_Fmt_getLineInfo_x21_spec__1(v___x_606_);
v___y_583_ = v___x_607_;
goto v___jp_582_;
}
v___jp_582_:
{
lean_object* v_fst_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_601_; 
v_fst_584_ = lean_ctor_get(v___y_583_, 0);
v_isSharedCheck_601_ = !lean_is_exclusive(v___y_583_);
if (v_isSharedCheck_601_ == 0)
{
lean_object* v_unused_602_; 
v_unused_602_ = lean_ctor_get(v___y_583_, 1);
lean_dec(v_unused_602_);
v___x_586_ = v___y_583_;
v_isShared_587_ = v_isSharedCheck_601_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_fst_584_);
lean_dec(v___y_583_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_601_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; uint8_t v___x_591_; 
v___x_588_ = lean_unsigned_to_nat(1u);
v___x_589_ = lean_nat_add(v_fst_584_, v___x_588_);
lean_dec(v_fst_584_);
v___x_590_ = lean_array_get_size(v_lineInfos_581_);
v___x_591_ = lean_nat_dec_lt(v___x_589_, v___x_590_);
if (v___x_591_ == 0)
{
lean_object* v___x_592_; lean_object* v___x_594_; 
lean_dec(v___x_589_);
v___x_592_ = lean_box(0);
if (v_isShared_587_ == 0)
{
lean_ctor_set(v___x_586_, 1, v_a_580_);
lean_ctor_set(v___x_586_, 0, v___x_592_);
v___x_594_ = v___x_586_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v___x_592_);
lean_ctor_set(v_reuseFailAlloc_595_, 1, v_a_580_);
v___x_594_ = v_reuseFailAlloc_595_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
return v___x_594_;
}
}
else
{
lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_599_; 
v___x_596_ = lean_array_fget_borrowed(v_lineInfos_581_, v___x_589_);
lean_dec(v___x_589_);
lean_inc(v___x_596_);
v___x_597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_597_, 0, v___x_596_);
if (v_isShared_587_ == 0)
{
lean_ctor_set(v___x_586_, 1, v_a_580_);
lean_ctor_set(v___x_586_, 0, v___x_597_);
v___x_599_ = v___x_586_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_600_; 
v_reuseFailAlloc_600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_600_, 0, v___x_597_);
lean_ctor_set(v_reuseFailAlloc_600_, 1, v_a_580_);
v___x_599_ = v_reuseFailAlloc_600_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
return v___x_599_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getNextLineInfo_x3f___boxed(lean_object* v_pos_609_, lean_object* v_a_610_, lean_object* v_a_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_Lean_Fmt_getNextLineInfo_x3f(v_pos_609_, v_a_610_, v_a_611_);
lean_dec_ref(v_a_610_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(size_t v_sz_613_, size_t v_i_614_, lean_object* v_bs_615_, lean_object* v___y_616_){
_start:
{
uint8_t v___x_617_; 
v___x_617_ = lean_usize_dec_lt(v_i_614_, v_sz_613_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; 
v___x_618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_618_, 0, v_bs_615_);
lean_ctor_set(v___x_618_, 1, v___y_616_);
return v___x_618_;
}
else
{
lean_object* v_v_619_; lean_object* v_fst_620_; lean_object* v_snd_621_; lean_object* v___x_622_; lean_object* v_bs_x27_623_; lean_object* v_a_625_; lean_object* v_a_626_; 
v_v_619_ = lean_array_uget_borrowed(v_bs_615_, v_i_614_);
v_fst_620_ = lean_ctor_get(v_v_619_, 0);
lean_inc(v_fst_620_);
v_snd_621_ = lean_ctor_get(v_v_619_, 1);
lean_inc(v_snd_621_);
v___x_622_ = lean_unsigned_to_nat(0u);
v_bs_x27_623_ = lean_array_uset(v_bs_615_, v_i_614_, v___x_622_);
if (!lean_is_scalar(v_snd_621_))
{
lean_object* v_val_631_; lean_object* v_doc_632_; lean_object* v_metaData_633_; lean_object* v___x_634_; 
v_val_631_ = lean_ctor_get(v_snd_621_, 0);
lean_inc(v_val_631_);
lean_dec_ref_known(v_snd_621_, 1);
v_doc_632_ = lean_ctor_get(v_fst_620_, 0);
lean_inc(v_doc_632_);
v_metaData_633_ = lean_ctor_get(v_fst_620_, 1);
lean_inc(v_metaData_633_);
lean_dec(v_fst_620_);
v___x_634_ = l_Lean_Fmt_TaggedDoc_taggedWhitespace___redArg(v_doc_632_, v_val_631_, v___y_616_);
if (lean_ptr_tag(v___x_634_) == 0)
{
lean_object* v_a_635_; lean_object* v_a_636_; lean_object* v_doc_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_644_; 
v_a_635_ = lean_ctor_get(v___x_634_, 0);
lean_inc(v_a_635_);
v_a_636_ = lean_ctor_get(v___x_634_, 1);
lean_inc(v_a_636_);
lean_dec_ref_known(v___x_634_, 2);
v_doc_637_ = lean_ctor_get(v_a_635_, 0);
v_isSharedCheck_644_ = !lean_is_exclusive(v_a_635_);
if (v_isSharedCheck_644_ == 0)
{
lean_object* v_unused_645_; 
v_unused_645_ = lean_ctor_get(v_a_635_, 1);
lean_dec(v_unused_645_);
v___x_639_ = v_a_635_;
v_isShared_640_ = v_isSharedCheck_644_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_doc_637_);
lean_dec(v_a_635_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_644_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_642_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 1, v_metaData_633_);
v___x_642_ = v___x_639_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v_doc_637_);
lean_ctor_set(v_reuseFailAlloc_643_, 1, v_metaData_633_);
v___x_642_ = v_reuseFailAlloc_643_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
v_a_625_ = v___x_642_;
v_a_626_ = v_a_636_;
goto v___jp_624_;
}
}
}
else
{
lean_object* v_a_646_; lean_object* v_a_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_654_; 
lean_dec(v_metaData_633_);
lean_dec_ref(v_bs_x27_623_);
v_a_646_ = lean_ctor_get(v___x_634_, 0);
v_a_647_ = lean_ctor_get(v___x_634_, 1);
v_isSharedCheck_654_ = !lean_is_exclusive(v___x_634_);
if (v_isSharedCheck_654_ == 0)
{
v___x_649_ = v___x_634_;
v_isShared_650_ = v_isSharedCheck_654_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_a_647_);
lean_inc(v_a_646_);
lean_dec(v___x_634_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_654_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_652_; 
if (v_isShared_650_ == 0)
{
v___x_652_ = v___x_649_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v_a_646_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v_a_647_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
return v___x_652_;
}
}
}
}
else
{
v_a_625_ = v_fst_620_;
v_a_626_ = v___y_616_;
goto v___jp_624_;
}
v___jp_624_:
{
size_t v___x_627_; size_t v___x_628_; lean_object* v___x_629_; 
v___x_627_ = ((size_t)1ULL);
v___x_628_ = lean_usize_add(v_i_614_, v___x_627_);
v___x_629_ = lean_array_uset(v_bs_x27_623_, v_i_614_, v_a_625_);
v_i_614_ = v___x_628_;
v_bs_615_ = v___x_629_;
v___y_616_ = v_a_626_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg___boxed(lean_object* v_sz_655_, lean_object* v_i_656_, lean_object* v_bs_657_, lean_object* v___y_658_){
_start:
{
size_t v_sz_boxed_659_; size_t v_i_boxed_660_; lean_object* v_res_661_; 
v_sz_boxed_659_ = lean_unbox_usize(v_sz_655_);
lean_dec(v_sz_655_);
v_i_boxed_660_ = lean_unbox_usize(v_i_656_);
lean_dec(v_i_656_);
v_res_661_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_boxed_659_, v_i_boxed_660_, v_bs_657_, v___y_658_);
return v_res_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWhitespace(lean_object* v_stx_662_, lean_object* v_fmtLeading_663_, lean_object* v_a_664_, lean_object* v_a_665_){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getHeadToken_x3f(v_stx_662_);
if (lean_obj_tag(v___x_666_) == 1)
{
lean_object* v_val_667_; lean_object* v___x_668_; 
v_val_667_ = lean_ctor_get(v___x_666_, 0);
lean_inc(v_val_667_);
lean_dec_ref_known(v___x_666_, 1);
v___x_668_ = l_Lean_Syntax_getLeading_x3f(v_val_667_);
if (lean_obj_tag(v___x_668_) == 1)
{
lean_object* v_val_669_; lean_object* v___x_670_; 
v_val_669_ = lean_ctor_get(v___x_668_, 0);
lean_inc(v_val_669_);
lean_dec_ref_known(v___x_668_, 1);
lean_inc_ref(v_a_664_);
v___x_670_ = lean_apply_4(v_fmtLeading_663_, v_val_667_, v_val_669_, v_a_664_, v_a_665_);
if (lean_ptr_tag(v___x_670_) == 0)
{
lean_object* v_a_671_; lean_object* v_a_672_; size_t v_sz_673_; size_t v___x_674_; lean_object* v___x_675_; 
v_a_671_ = lean_ctor_get(v___x_670_, 0);
lean_inc(v_a_671_);
v_a_672_ = lean_ctor_get(v___x_670_, 1);
lean_inc(v_a_672_);
lean_dec_ref_known(v___x_670_, 2);
v_sz_673_ = lean_array_size(v_a_671_);
v___x_674_ = ((size_t)0ULL);
v___x_675_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_673_, v___x_674_, v_a_671_, v_a_672_);
if (lean_ptr_tag(v___x_675_) == 0)
{
lean_object* v_a_676_; lean_object* v_a_677_; lean_object* v___x_679_; uint8_t v_isShared_680_; uint8_t v_isSharedCheck_685_; 
v_a_676_ = lean_ctor_get(v___x_675_, 0);
v_a_677_ = lean_ctor_get(v___x_675_, 1);
v_isSharedCheck_685_ = !lean_is_exclusive(v___x_675_);
if (v_isSharedCheck_685_ == 0)
{
v___x_679_ = v___x_675_;
v_isShared_680_ = v_isSharedCheck_685_;
goto v_resetjp_678_;
}
else
{
lean_inc(v_a_677_);
lean_inc(v_a_676_);
lean_dec(v___x_675_);
v___x_679_ = lean_box(0);
v_isShared_680_ = v_isSharedCheck_685_;
goto v_resetjp_678_;
}
v_resetjp_678_:
{
lean_object* v___x_681_; lean_object* v___x_683_; 
v___x_681_ = l_Lean_Fmt_TaggedDoc_join(v_a_676_);
if (v_isShared_680_ == 0)
{
lean_ctor_set(v___x_679_, 0, v___x_681_);
v___x_683_ = v___x_679_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v___x_681_);
lean_ctor_set(v_reuseFailAlloc_684_, 1, v_a_677_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
return v___x_683_;
}
}
}
else
{
lean_object* v_a_686_; lean_object* v_a_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_694_; 
v_a_686_ = lean_ctor_get(v___x_675_, 0);
v_a_687_ = lean_ctor_get(v___x_675_, 1);
v_isSharedCheck_694_ = !lean_is_exclusive(v___x_675_);
if (v_isSharedCheck_694_ == 0)
{
v___x_689_ = v___x_675_;
v_isShared_690_ = v_isSharedCheck_694_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_a_687_);
lean_inc(v_a_686_);
lean_dec(v___x_675_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_694_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_692_; 
if (v_isShared_690_ == 0)
{
v___x_692_ = v___x_689_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_693_; 
v_reuseFailAlloc_693_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_693_, 0, v_a_686_);
lean_ctor_set(v_reuseFailAlloc_693_, 1, v_a_687_);
v___x_692_ = v_reuseFailAlloc_693_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
return v___x_692_;
}
}
}
}
else
{
lean_object* v_a_695_; lean_object* v_a_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_703_; 
v_a_695_ = lean_ctor_get(v___x_670_, 0);
v_a_696_ = lean_ctor_get(v___x_670_, 1);
v_isSharedCheck_703_ = !lean_is_exclusive(v___x_670_);
if (v_isSharedCheck_703_ == 0)
{
v___x_698_ = v___x_670_;
v_isShared_699_ = v_isSharedCheck_703_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_a_696_);
lean_inc(v_a_695_);
lean_dec(v___x_670_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_703_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_701_; 
if (v_isShared_699_ == 0)
{
v___x_701_ = v___x_698_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_702_; 
v_reuseFailAlloc_702_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_702_, 0, v_a_695_);
lean_ctor_set(v_reuseFailAlloc_702_, 1, v_a_696_);
v___x_701_ = v_reuseFailAlloc_702_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
return v___x_701_;
}
}
}
}
else
{
lean_object* v___x_704_; lean_object* v___x_705_; 
lean_dec(v___x_668_);
lean_dec(v_val_667_);
lean_dec_ref(v_fmtLeading_663_);
v___x_704_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_705_, 0, v___x_704_);
lean_ctor_set(v___x_705_, 1, v_a_665_);
return v___x_705_;
}
}
else
{
lean_object* v___x_706_; lean_object* v___x_707_; 
lean_dec(v___x_666_);
lean_dec_ref(v_fmtLeading_663_);
v___x_706_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_707_, 0, v___x_706_);
lean_ctor_set(v___x_707_, 1, v_a_665_);
return v___x_707_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWhitespace___boxed(lean_object* v_stx_708_, lean_object* v_fmtLeading_709_, lean_object* v_a_710_, lean_object* v_a_711_){
_start:
{
lean_object* v_res_712_; 
v_res_712_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_708_, v_fmtLeading_709_, v_a_710_, v_a_711_);
lean_dec_ref(v_a_710_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0(size_t v_sz_713_, size_t v_i_714_, lean_object* v_bs_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_713_, v_i_714_, v_bs_715_, v___y_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___boxed(lean_object* v_sz_719_, lean_object* v_i_720_, lean_object* v_bs_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
size_t v_sz_boxed_724_; size_t v_i_boxed_725_; lean_object* v_res_726_; 
v_sz_boxed_724_ = lean_unbox_usize(v_sz_719_);
lean_dec(v_sz_719_);
v_i_boxed_725_ = lean_unbox_usize(v_i_720_);
lean_dec(v_i_720_);
v_res_726_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0(v_sz_boxed_724_, v_i_boxed_725_, v_bs_721_, v___y_722_, v___y_723_);
lean_dec_ref(v___y_722_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWhitespace(lean_object* v_stx_727_, lean_object* v_fmtTrailing_728_, lean_object* v_a_729_, lean_object* v_a_730_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_getTailToken_x3f(v_stx_727_);
if (lean_obj_tag(v___x_731_) == 1)
{
lean_object* v_val_732_; lean_object* v___x_733_; 
v_val_732_ = lean_ctor_get(v___x_731_, 0);
lean_inc(v_val_732_);
lean_dec_ref_known(v___x_731_, 1);
v___x_733_ = l_Lean_Syntax_getTrailing_x3f(v_val_732_);
if (lean_obj_tag(v___x_733_) == 1)
{
lean_object* v_val_734_; lean_object* v___x_735_; 
v_val_734_ = lean_ctor_get(v___x_733_, 0);
lean_inc(v_val_734_);
lean_dec_ref_known(v___x_733_, 1);
lean_inc_ref(v_a_729_);
v___x_735_ = lean_apply_4(v_fmtTrailing_728_, v_val_732_, v_val_734_, v_a_729_, v_a_730_);
if (lean_ptr_tag(v___x_735_) == 0)
{
lean_object* v_a_736_; lean_object* v_a_737_; size_t v_sz_738_; size_t v___x_739_; lean_object* v___x_740_; 
v_a_736_ = lean_ctor_get(v___x_735_, 0);
lean_inc(v_a_736_);
v_a_737_ = lean_ctor_get(v___x_735_, 1);
lean_inc(v_a_737_);
lean_dec_ref_known(v___x_735_, 2);
v_sz_738_ = lean_array_size(v_a_736_);
v___x_739_ = ((size_t)0ULL);
v___x_740_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtLeadingWhitespace_spec__0___redArg(v_sz_738_, v___x_739_, v_a_736_, v_a_737_);
if (lean_ptr_tag(v___x_740_) == 0)
{
lean_object* v_a_741_; lean_object* v_a_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_750_; 
v_a_741_ = lean_ctor_get(v___x_740_, 0);
v_a_742_ = lean_ctor_get(v___x_740_, 1);
v_isSharedCheck_750_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_750_ == 0)
{
v___x_744_ = v___x_740_;
v_isShared_745_ = v_isSharedCheck_750_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_a_742_);
lean_inc(v_a_741_);
lean_dec(v___x_740_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_750_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_746_; lean_object* v___x_748_; 
v___x_746_ = l_Lean_Fmt_TaggedDoc_join(v_a_741_);
if (v_isShared_745_ == 0)
{
lean_ctor_set(v___x_744_, 0, v___x_746_);
v___x_748_ = v___x_744_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_746_);
lean_ctor_set(v_reuseFailAlloc_749_, 1, v_a_742_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
else
{
lean_object* v_a_751_; lean_object* v_a_752_; lean_object* v___x_754_; uint8_t v_isShared_755_; uint8_t v_isSharedCheck_759_; 
v_a_751_ = lean_ctor_get(v___x_740_, 0);
v_a_752_ = lean_ctor_get(v___x_740_, 1);
v_isSharedCheck_759_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_759_ == 0)
{
v___x_754_ = v___x_740_;
v_isShared_755_ = v_isSharedCheck_759_;
goto v_resetjp_753_;
}
else
{
lean_inc(v_a_752_);
lean_inc(v_a_751_);
lean_dec(v___x_740_);
v___x_754_ = lean_box(0);
v_isShared_755_ = v_isSharedCheck_759_;
goto v_resetjp_753_;
}
v_resetjp_753_:
{
lean_object* v___x_757_; 
if (v_isShared_755_ == 0)
{
v___x_757_ = v___x_754_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_a_751_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v_a_752_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
return v___x_757_;
}
}
}
}
else
{
lean_object* v_a_760_; lean_object* v_a_761_; lean_object* v___x_763_; uint8_t v_isShared_764_; uint8_t v_isSharedCheck_768_; 
v_a_760_ = lean_ctor_get(v___x_735_, 0);
v_a_761_ = lean_ctor_get(v___x_735_, 1);
v_isSharedCheck_768_ = !lean_is_exclusive(v___x_735_);
if (v_isSharedCheck_768_ == 0)
{
v___x_763_ = v___x_735_;
v_isShared_764_ = v_isSharedCheck_768_;
goto v_resetjp_762_;
}
else
{
lean_inc(v_a_761_);
lean_inc(v_a_760_);
lean_dec(v___x_735_);
v___x_763_ = lean_box(0);
v_isShared_764_ = v_isSharedCheck_768_;
goto v_resetjp_762_;
}
v_resetjp_762_:
{
lean_object* v___x_766_; 
if (v_isShared_764_ == 0)
{
v___x_766_ = v___x_763_;
goto v_reusejp_765_;
}
else
{
lean_object* v_reuseFailAlloc_767_; 
v_reuseFailAlloc_767_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_767_, 0, v_a_760_);
lean_ctor_set(v_reuseFailAlloc_767_, 1, v_a_761_);
v___x_766_ = v_reuseFailAlloc_767_;
goto v_reusejp_765_;
}
v_reusejp_765_:
{
return v___x_766_;
}
}
}
}
else
{
lean_object* v___x_769_; lean_object* v___x_770_; 
lean_dec(v___x_733_);
lean_dec(v_val_732_);
lean_dec_ref(v_fmtTrailing_728_);
v___x_769_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_770_, 0, v___x_769_);
lean_ctor_set(v___x_770_, 1, v_a_730_);
return v___x_770_;
}
}
else
{
lean_object* v___x_771_; lean_object* v___x_772_; 
lean_dec(v___x_731_);
lean_dec_ref(v_fmtTrailing_728_);
v___x_771_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_772_, 0, v___x_771_);
lean_ctor_set(v___x_772_, 1, v_a_730_);
return v___x_772_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWhitespace___boxed(lean_object* v_stx_773_, lean_object* v_fmtTrailing_774_, lean_object* v_a_775_, lean_object* v_a_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_773_, v_fmtTrailing_774_, v_a_775_, v_a_776_);
lean_dec_ref(v_a_775_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1(lean_object* v_env_778_, lean_object* v_opts_779_, lean_object* v_kind_780_){
_start:
{
uint8_t v___x_781_; lean_object* v___x_782_; 
v___x_781_ = 1;
v___x_782_ = l_Lean_Environment_evalConst___redArg(v_env_778_, v_opts_779_, v_kind_780_, v___x_781_);
if (lean_ptr_tag(v___x_782_) == 0)
{
lean_object* v___x_783_; 
lean_dec_ref_known(v___x_782_, 1);
v___x_783_ = lean_box(0);
return v___x_783_;
}
else
{
lean_object* v_a_784_; lean_object* v___x_786_; uint8_t v_isShared_787_; uint8_t v_isSharedCheck_791_; 
v_a_784_ = lean_ctor_get(v___x_782_, 0);
v_isSharedCheck_791_ = !lean_is_exclusive(v___x_782_);
if (v_isSharedCheck_791_ == 0)
{
v___x_786_ = v___x_782_;
v_isShared_787_ = v_isSharedCheck_791_;
goto v_resetjp_785_;
}
else
{
lean_inc(v_a_784_);
lean_dec(v___x_782_);
v___x_786_ = lean_box(0);
v_isShared_787_ = v_isSharedCheck_791_;
goto v_resetjp_785_;
}
v_resetjp_785_:
{
lean_object* v___x_789_; 
if (v_isShared_787_ == 0)
{
v___x_789_ = v___x_786_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_a_784_);
v___x_789_ = v_reuseFailAlloc_790_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
return v___x_789_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1___boxed(lean_object* v_env_792_, lean_object* v_opts_793_, lean_object* v_kind_794_){
_start:
{
lean_object* v_res_795_; 
v_res_795_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f_unsafe__1(v_env_792_, v_opts_793_, v_kind_794_);
lean_dec(v_kind_794_);
lean_dec_ref(v_opts_793_);
lean_dec_ref(v_env_792_);
return v_res_795_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0(void){
_start:
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_796_ = lean_box(0);
v___x_797_ = lean_unsigned_to_nat(16u);
v___x_798_ = lean_mk_array(v___x_797_, v___x_796_);
return v___x_798_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1(void){
_start:
{
lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; 
v___x_799_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__0);
v___x_800_ = lean_unsigned_to_nat(0u);
v___x_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_801_, 0, v___x_800_);
lean_ctor_set(v___x_801_, 1, v___x_799_);
return v___x_801_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(lean_object* v_env_813_, lean_object* v_opts_814_, lean_object* v_kind_815_){
_start:
{
uint8_t v___x_816_; lean_object* v___y_818_; uint8_t v___y_819_; lean_object* v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_833_; uint8_t v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; uint8_t v___y_837_; lean_object* v___x_885_; 
v___x_816_ = 0;
v___x_885_ = l_Lean_Environment_find_x3f(v_env_813_, v_kind_815_, v___x_816_);
if (!lean_is_scalar(v___x_885_))
{
lean_object* v_val_887_; lean_object* v___x_888_; lean_object* v___x_889_; uint8_t v___x_890_; 
v_val_887_ = lean_ctor_get(v___x_885_, 0);
lean_inc(v_val_887_);
lean_dec_ref_known(v___x_885_, 1);
v___x_888_ = l_Lean_ConstantInfo_type(v_val_887_);
lean_dec(v_val_887_);
v___x_889_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_890_ = l_Lean_Expr_isConstOf(v___x_888_, v___x_889_);
if (v___x_890_ == 0)
{
lean_object* v___x_891_; uint8_t v___x_892_; 
v___x_891_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8));
v___x_892_ = l_Lean_Expr_isConstOf(v___x_888_, v___x_891_);
lean_dec_ref(v___x_888_);
if (v___x_892_ == 0)
{
lean_object* v___x_893_; 
v___x_893_ = lean_box(0);
return v___x_893_;
}
else
{
goto v___jp_850_;
}
}
else
{
lean_dec_ref(v___x_888_);
goto v___jp_850_;
}
}
else
{
lean_object* v___x_886_; 
v___x_886_ = lean_box(0);
return v___x_886_;
}
v___jp_817_:
{
lean_object* v___x_823_; lean_object* v___x_824_; uint8_t v___x_825_; 
v___x_823_ = lean_unsigned_to_nat(1u);
v___x_824_ = lean_nat_add(v___y_818_, v___x_823_);
lean_dec(v___y_818_);
v___x_825_ = lean_nat_dec_eq(v___x_824_, v___y_822_);
lean_dec(v___x_824_);
if (v___x_825_ == 0)
{
lean_object* v___x_826_; 
lean_dec(v___y_822_);
lean_dec(v___y_821_);
lean_dec(v___y_820_);
v___x_826_ = lean_box(0);
return v___x_826_;
}
else
{
uint8_t v___x_827_; 
v___x_827_ = lean_nat_dec_eq(v___y_822_, v___y_821_);
lean_dec(v___y_821_);
lean_dec(v___y_822_);
if (v___x_827_ == 0)
{
lean_object* v___x_828_; 
lean_dec(v___y_820_);
v___x_828_ = lean_box(0);
return v___x_828_;
}
else
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_829_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_830_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_830_, 0, v___y_820_);
lean_ctor_set(v___x_830_, 1, v___x_829_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*2, v___y_819_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*2 + 1, v___x_816_);
v___x_831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_831_, 0, v___x_830_);
return v___x_831_;
}
}
}
v___jp_832_:
{
lean_object* v___x_838_; lean_object* v___x_839_; 
lean_inc(v___y_835_);
lean_inc(v___y_836_);
lean_inc(v___y_833_);
v___x_838_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_838_, 0, v___y_833_);
lean_ctor_set(v___x_838_, 1, v___y_836_);
lean_ctor_set(v___x_838_, 2, v___y_835_);
v___x_839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_839_, 0, v___x_838_);
if (v___y_837_ == 0)
{
uint8_t v___x_840_; 
v___x_840_ = lean_nat_dec_eq(v___y_833_, v___y_835_);
if (v___x_840_ == 0)
{
v___y_818_ = v___y_833_;
v___y_819_ = v___y_834_;
v___y_820_ = v___x_839_;
v___y_821_ = v___y_835_;
v___y_822_ = v___y_836_;
goto v___jp_817_;
}
else
{
lean_object* v___x_841_; lean_object* v___x_842_; uint8_t v___x_843_; 
v___x_841_ = lean_unsigned_to_nat(1u);
v___x_842_ = lean_nat_add(v___y_835_, v___x_841_);
v___x_843_ = lean_nat_dec_eq(v___y_836_, v___x_842_);
lean_dec(v___x_842_);
if (v___x_843_ == 0)
{
v___y_818_ = v___y_833_;
v___y_819_ = v___y_834_;
v___y_820_ = v___x_839_;
v___y_821_ = v___y_835_;
v___y_822_ = v___y_836_;
goto v___jp_817_;
}
else
{
lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; 
lean_dec(v___y_836_);
lean_dec(v___y_835_);
lean_dec(v___y_833_);
v___x_844_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_845_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_845_, 0, v___x_839_);
lean_ctor_set(v___x_845_, 1, v___x_844_);
lean_ctor_set_uint8(v___x_845_, sizeof(void*)*2, v___x_816_);
lean_ctor_set_uint8(v___x_845_, sizeof(void*)*2 + 1, v___x_816_);
v___x_846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_846_, 0, v___x_845_);
return v___x_846_;
}
}
}
else
{
lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
lean_dec(v___y_836_);
lean_dec(v___y_835_);
lean_dec(v___y_833_);
v___x_847_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__1);
v___x_848_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v___x_848_, 0, v___x_839_);
lean_ctor_set(v___x_848_, 1, v___x_847_);
lean_ctor_set_uint8(v___x_848_, sizeof(void*)*2, v___x_816_);
lean_ctor_set_uint8(v___x_848_, sizeof(void*)*2 + 1, v___x_816_);
v___x_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
return v___x_849_;
}
}
v___jp_850_:
{
uint8_t v___x_851_; lean_object* v___x_852_; 
v___x_851_ = 1;
v___x_852_ = l_Lean_Environment_evalConst___redArg(v_env_813_, v_opts_814_, v_kind_815_, v___x_851_);
if (lean_ptr_tag(v___x_852_) == 0)
{
lean_object* v___x_853_; 
lean_dec_ref_known(v___x_852_, 1);
v___x_853_ = lean_box(0);
return v___x_853_;
}
else
{
lean_object* v_a_854_; 
v_a_854_ = lean_ctor_get(v___x_852_, 0);
lean_inc(v_a_854_);
lean_dec_ref_known(v___x_852_, 1);
if (lean_obj_tag(v_a_854_) == 4)
{
lean_object* v_p_855_; 
v_p_855_ = lean_ctor_get(v_a_854_, 3);
lean_inc_ref(v_p_855_);
if (lean_ptr_tag(v_p_855_) == 2)
{
lean_object* v_name_856_; 
v_name_856_ = lean_ctor_get(v_p_855_, 0);
lean_inc(v_name_856_);
if (lean_obj_tag(v_name_856_) == 1)
{
lean_object* v_pre_857_; 
v_pre_857_ = lean_ctor_get(v_name_856_, 0);
if (lean_obj_tag(v_pre_857_) == 0)
{
lean_object* v_prec_858_; lean_object* v_lhsPrec_859_; lean_object* v_p_u2081_860_; lean_object* v_p_u2082_861_; lean_object* v_str_862_; lean_object* v___x_863_; uint8_t v___x_864_; 
v_prec_858_ = lean_ctor_get(v_a_854_, 1);
lean_inc(v_prec_858_);
v_lhsPrec_859_ = lean_ctor_get(v_a_854_, 2);
lean_inc(v_lhsPrec_859_);
lean_dec_ref_known(v_a_854_, 4);
v_p_u2081_860_ = lean_ctor_get(v_p_855_, 1);
lean_inc_ref(v_p_u2081_860_);
v_p_u2082_861_ = lean_ctor_get(v_p_855_, 2);
lean_inc_ref(v_p_u2082_861_);
lean_dec_ref_known(v_p_855_, 3);
v_str_862_ = lean_ctor_get(v_name_856_, 1);
lean_inc_ref(v_str_862_);
lean_dec_ref_known(v_name_856_, 2);
v___x_863_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2));
v___x_864_ = lean_string_dec_eq(v_str_862_, v___x_863_);
lean_dec_ref(v_str_862_);
if (v___x_864_ == 0)
{
lean_object* v___x_865_; 
lean_dec_ref(v_p_u2082_861_);
lean_dec_ref(v_p_u2081_860_);
lean_dec(v_lhsPrec_859_);
lean_dec(v_prec_858_);
v___x_865_ = lean_box(0);
return v___x_865_;
}
else
{
if (lean_ptr_tag(v_p_u2081_860_) == 5)
{
lean_dec_ref_known(v_p_u2081_860_, 1);
if (lean_ptr_tag(v_p_u2082_861_) == 7)
{
lean_object* v_catName_866_; 
v_catName_866_ = lean_ctor_get(v_p_u2082_861_, 0);
lean_inc(v_catName_866_);
if (lean_obj_tag(v_catName_866_) == 1)
{
lean_object* v_pre_867_; 
v_pre_867_ = lean_ctor_get(v_catName_866_, 0);
if (lean_obj_tag(v_pre_867_) == 0)
{
lean_object* v_rbp_868_; lean_object* v_str_869_; lean_object* v___x_870_; uint8_t v___x_871_; 
v_rbp_868_ = lean_ctor_get(v_p_u2082_861_, 1);
lean_inc(v_rbp_868_);
lean_dec_ref_known(v_p_u2082_861_, 2);
v_str_869_ = lean_ctor_get(v_catName_866_, 1);
lean_inc_ref(v_str_869_);
lean_dec_ref_known(v_catName_866_, 2);
v___x_870_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3));
v___x_871_ = lean_string_dec_eq(v_str_869_, v___x_870_);
lean_dec_ref(v_str_869_);
if (v___x_871_ == 0)
{
lean_object* v___x_872_; 
lean_dec(v_rbp_868_);
lean_dec(v_lhsPrec_859_);
lean_dec(v_prec_858_);
v___x_872_ = lean_box(0);
return v___x_872_;
}
else
{
uint8_t v___x_873_; 
v___x_873_ = lean_nat_dec_eq(v_prec_858_, v_lhsPrec_859_);
if (v___x_873_ == 0)
{
v___y_833_ = v_prec_858_;
v___y_834_ = v___x_871_;
v___y_835_ = v_rbp_868_;
v___y_836_ = v_lhsPrec_859_;
v___y_837_ = v___x_816_;
goto v___jp_832_;
}
else
{
lean_object* v___x_874_; lean_object* v___x_875_; uint8_t v___x_876_; 
v___x_874_ = lean_unsigned_to_nat(1u);
v___x_875_ = lean_nat_add(v_lhsPrec_859_, v___x_874_);
v___x_876_ = lean_nat_dec_eq(v___x_875_, v_rbp_868_);
lean_dec(v___x_875_);
v___y_833_ = v_prec_858_;
v___y_834_ = v___x_871_;
v___y_835_ = v_rbp_868_;
v___y_836_ = v_lhsPrec_859_;
v___y_837_ = v___x_876_;
goto v___jp_832_;
}
}
}
else
{
lean_object* v___x_877_; 
lean_dec_ref_known(v_catName_866_, 2);
lean_dec_ref_known(v_p_u2082_861_, 2);
lean_dec(v_lhsPrec_859_);
lean_dec(v_prec_858_);
v___x_877_ = lean_box(0);
return v___x_877_;
}
}
else
{
lean_object* v___x_878_; 
lean_dec(v_catName_866_);
lean_dec_ref_known(v_p_u2082_861_, 2);
lean_dec(v_lhsPrec_859_);
lean_dec(v_prec_858_);
v___x_878_ = lean_box(0);
return v___x_878_;
}
}
else
{
lean_object* v___x_879_; 
lean_dec_ref(v_p_u2082_861_);
lean_dec(v_lhsPrec_859_);
lean_dec(v_prec_858_);
v___x_879_ = lean_box(0);
return v___x_879_;
}
}
else
{
lean_object* v___x_880_; 
lean_dec_ref(v_p_u2082_861_);
lean_dec_ref(v_p_u2081_860_);
lean_dec(v_lhsPrec_859_);
lean_dec(v_prec_858_);
v___x_880_ = lean_box(0);
return v___x_880_;
}
}
}
else
{
lean_object* v___x_881_; 
lean_dec_ref_known(v_name_856_, 2);
lean_dec_ref_known(v_p_855_, 3);
lean_dec_ref_known(v_a_854_, 4);
v___x_881_ = lean_box(0);
return v___x_881_;
}
}
else
{
lean_object* v___x_882_; 
lean_dec(v_name_856_);
lean_dec_ref_known(v_p_855_, 3);
lean_dec_ref_known(v_a_854_, 4);
v___x_882_ = lean_box(0);
return v___x_882_;
}
}
else
{
lean_object* v___x_883_; 
lean_dec_ref(v_p_855_);
lean_dec_ref_known(v_a_854_, 4);
v___x_883_ = lean_box(0);
return v___x_883_;
}
}
else
{
lean_object* v___x_884_; 
lean_dec(v_a_854_);
v___x_884_ = lean_box(0);
return v___x_884_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___boxed(lean_object* v_env_894_, lean_object* v_opts_895_, lean_object* v_kind_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_894_, v_opts_895_, v_kind_896_);
lean_dec(v_kind_896_);
lean_dec_ref(v_opts_895_);
lean_dec_ref(v_env_894_);
return v_res_897_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(lean_object* v_env_898_, lean_object* v_opts_899_, lean_object* v_kind_900_){
_start:
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_901_ = l_Lean_Fmt_infixFmtAttribute;
v___x_902_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_901_, v_env_898_, v_kind_900_);
v___x_903_ = l_List_head_x3f___redArg(v___x_902_);
lean_dec(v___x_902_);
if (!lean_is_scalar(v___x_903_))
{
return v___x_903_;
}
else
{
lean_object* v___x_904_; 
v___x_904_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_898_, v_opts_899_, v_kind_900_);
return v___x_904_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f___boxed(lean_object* v_env_905_, lean_object* v_opts_906_, lean_object* v_kind_907_){
_start:
{
lean_object* v_res_908_; 
v_res_908_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_905_, v_opts_906_, v_kind_907_);
lean_dec(v_kind_907_);
lean_dec_ref(v_opts_906_);
lean_dec_ref(v_env_905_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1(lean_object* v_env_909_, lean_object* v_opts_910_, lean_object* v_kind_911_){
_start:
{
uint8_t v___x_912_; lean_object* v___x_913_; 
v___x_912_ = 1;
v___x_913_ = l_Lean_Environment_evalConst___redArg(v_env_909_, v_opts_910_, v_kind_911_, v___x_912_);
if (lean_ptr_tag(v___x_913_) == 0)
{
lean_object* v___x_914_; 
lean_dec_ref_known(v___x_913_, 1);
v___x_914_ = lean_box(0);
return v___x_914_;
}
else
{
lean_object* v_a_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_922_; 
v_a_915_ = lean_ctor_get(v___x_913_, 0);
v_isSharedCheck_922_ = !lean_is_exclusive(v___x_913_);
if (v_isSharedCheck_922_ == 0)
{
v___x_917_ = v___x_913_;
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_a_915_);
lean_dec(v___x_913_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_922_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_920_; 
if (v_isShared_918_ == 0)
{
v___x_920_ = v___x_917_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v_a_915_);
v___x_920_ = v_reuseFailAlloc_921_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
return v___x_920_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1___boxed(lean_object* v_env_923_, lean_object* v_opts_924_, lean_object* v_kind_925_){
_start:
{
lean_object* v_res_926_; 
v_res_926_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter_unsafe__1(v_env_923_, v_opts_924_, v_kind_925_);
lean_dec(v_kind_925_);
lean_dec_ref(v_opts_924_);
lean_dec_ref(v_env_923_);
return v_res_926_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(lean_object* v_env_927_, lean_object* v_opts_928_, lean_object* v_kind_929_){
_start:
{
uint8_t v___x_930_; lean_object* v___x_931_; 
v___x_930_ = 0;
v___x_931_ = l_Lean_Environment_find_x3f(v_env_927_, v_kind_929_, v___x_930_);
if (!lean_is_scalar(v___x_931_))
{
lean_object* v_val_932_; lean_object* v___x_933_; lean_object* v___x_934_; uint8_t v___x_935_; 
v_val_932_ = lean_ctor_get(v___x_931_, 0);
lean_inc(v_val_932_);
lean_dec_ref_known(v___x_931_, 1);
v___x_933_ = l_Lean_ConstantInfo_type(v_val_932_);
lean_dec(v_val_932_);
v___x_934_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_935_ = l_Lean_Expr_isConstOf(v___x_933_, v___x_934_);
lean_dec_ref(v___x_933_);
if (v___x_935_ == 0)
{
return v___x_935_;
}
else
{
lean_object* v___x_936_; 
v___x_936_ = l_Lean_Environment_evalConst___redArg(v_env_927_, v_opts_928_, v_kind_929_, v___x_935_);
if (lean_ptr_tag(v___x_936_) == 0)
{
lean_dec_ref_known(v___x_936_, 1);
return v___x_930_;
}
else
{
lean_object* v_a_937_; 
v_a_937_ = lean_ctor_get(v___x_936_, 0);
lean_inc(v_a_937_);
lean_dec_ref_known(v___x_936_, 1);
if (lean_obj_tag(v_a_937_) == 3)
{
lean_object* v_p_938_; 
v_p_938_ = lean_ctor_get(v_a_937_, 2);
lean_inc_ref(v_p_938_);
if (lean_ptr_tag(v_p_938_) == 2)
{
lean_object* v_name_939_; 
v_name_939_ = lean_ctor_get(v_p_938_, 0);
lean_inc(v_name_939_);
if (lean_obj_tag(v_name_939_) == 1)
{
lean_object* v_pre_940_; 
v_pre_940_ = lean_ctor_get(v_name_939_, 0);
if (lean_obj_tag(v_pre_940_) == 0)
{
lean_object* v_prec_941_; lean_object* v_p_u2081_942_; lean_object* v_p_u2082_943_; lean_object* v_str_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v_prec_941_ = lean_ctor_get(v_a_937_, 1);
lean_inc(v_prec_941_);
lean_dec_ref_known(v_a_937_, 3);
v_p_u2081_942_ = lean_ctor_get(v_p_938_, 1);
lean_inc_ref(v_p_u2081_942_);
v_p_u2082_943_ = lean_ctor_get(v_p_938_, 2);
lean_inc_ref(v_p_u2082_943_);
lean_dec_ref_known(v_p_938_, 3);
v_str_944_ = lean_ctor_get(v_name_939_, 1);
lean_inc_ref(v_str_944_);
lean_dec_ref_known(v_name_939_, 2);
v___x_945_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__2));
v___x_946_ = lean_string_dec_eq(v_str_944_, v___x_945_);
lean_dec_ref(v_str_944_);
if (v___x_946_ == 0)
{
lean_dec_ref(v_p_u2082_943_);
lean_dec_ref(v_p_u2081_942_);
lean_dec(v_prec_941_);
return v___x_946_;
}
else
{
if (lean_ptr_tag(v_p_u2081_942_) == 5)
{
lean_dec_ref_known(v_p_u2081_942_, 1);
if (lean_ptr_tag(v_p_u2082_943_) == 7)
{
lean_object* v_catName_947_; 
v_catName_947_ = lean_ctor_get(v_p_u2082_943_, 0);
lean_inc(v_catName_947_);
if (lean_obj_tag(v_catName_947_) == 1)
{
lean_object* v_pre_948_; 
v_pre_948_ = lean_ctor_get(v_catName_947_, 0);
if (lean_obj_tag(v_pre_948_) == 0)
{
lean_object* v_rbp_949_; lean_object* v_str_950_; lean_object* v___x_951_; uint8_t v___x_952_; 
v_rbp_949_ = lean_ctor_get(v_p_u2082_943_, 1);
lean_inc(v_rbp_949_);
lean_dec_ref_known(v_p_u2082_943_, 2);
v_str_950_ = lean_ctor_get(v_catName_947_, 1);
lean_inc_ref(v_str_950_);
lean_dec_ref_known(v_catName_947_, 2);
v___x_951_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__3));
v___x_952_ = lean_string_dec_eq(v_str_950_, v___x_951_);
lean_dec_ref(v_str_950_);
if (v___x_952_ == 0)
{
lean_dec(v_rbp_949_);
lean_dec(v_prec_941_);
return v___x_952_;
}
else
{
uint8_t v___x_953_; 
v___x_953_ = lean_nat_dec_eq(v_prec_941_, v_rbp_949_);
lean_dec(v_rbp_949_);
lean_dec(v_prec_941_);
return v___x_953_;
}
}
else
{
lean_dec_ref_known(v_catName_947_, 2);
lean_dec_ref_known(v_p_u2082_943_, 2);
lean_dec(v_prec_941_);
return v___x_930_;
}
}
else
{
lean_dec(v_catName_947_);
lean_dec_ref_known(v_p_u2082_943_, 2);
lean_dec(v_prec_941_);
return v___x_930_;
}
}
else
{
lean_dec_ref(v_p_u2082_943_);
lean_dec(v_prec_941_);
return v___x_930_;
}
}
else
{
lean_dec_ref(v_p_u2082_943_);
lean_dec_ref(v_p_u2081_942_);
lean_dec(v_prec_941_);
return v___x_930_;
}
}
}
else
{
lean_dec_ref_known(v_name_939_, 2);
lean_dec_ref_known(v_p_938_, 3);
lean_dec_ref_known(v_a_937_, 3);
return v___x_930_;
}
}
else
{
lean_dec_ref_known(v_p_938_, 3);
lean_dec(v_name_939_);
lean_dec_ref_known(v_a_937_, 3);
return v___x_930_;
}
}
else
{
lean_dec_ref_known(v_a_937_, 3);
lean_dec_ref(v_p_938_);
return v___x_930_;
}
}
else
{
lean_dec(v_a_937_);
return v___x_930_;
}
}
}
}
else
{
return v___x_930_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter___boxed(lean_object* v_env_954_, lean_object* v_opts_955_, lean_object* v_kind_956_){
_start:
{
uint8_t v_res_957_; lean_object* v_r_958_; 
v_res_957_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(v_env_954_, v_opts_955_, v_kind_956_);
lean_dec(v_kind_956_);
lean_dec_ref(v_opts_955_);
lean_dec_ref(v_env_954_);
v_r_958_ = lean_box(v_res_957_);
return v_r_958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1(lean_object* v_env_959_, lean_object* v_opts_960_, lean_object* v_kind_961_){
_start:
{
uint8_t v___x_962_; lean_object* v___x_963_; 
v___x_962_ = 1;
v___x_963_ = l_Lean_Environment_evalConst___redArg(v_env_959_, v_opts_960_, v_kind_961_, v___x_962_);
if (lean_ptr_tag(v___x_963_) == 0)
{
lean_object* v___x_964_; 
lean_dec_ref_known(v___x_963_, 1);
v___x_964_ = lean_box(0);
return v___x_964_;
}
else
{
lean_object* v_a_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_972_; 
v_a_965_ = lean_ctor_get(v___x_963_, 0);
v_isSharedCheck_972_ = !lean_is_exclusive(v___x_963_);
if (v_isSharedCheck_972_ == 0)
{
v___x_967_ = v___x_963_;
v_isShared_968_ = v_isSharedCheck_972_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_a_965_);
lean_dec(v___x_963_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_972_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_970_; 
if (v_isShared_968_ == 0)
{
v___x_970_ = v___x_967_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_971_; 
v_reuseFailAlloc_971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_971_, 0, v_a_965_);
v___x_970_ = v_reuseFailAlloc_971_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
return v___x_970_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1___boxed(lean_object* v_env_973_, lean_object* v_opts_974_, lean_object* v_kind_975_){
_start:
{
lean_object* v_res_976_; 
v_res_976_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter_unsafe__1(v_env_973_, v_opts_974_, v_kind_975_);
lean_dec(v_kind_975_);
lean_dec_ref(v_opts_974_);
lean_dec_ref(v_env_973_);
return v_res_976_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(lean_object* v_env_977_, lean_object* v_opts_978_, lean_object* v_kind_979_){
_start:
{
uint8_t v___x_980_; lean_object* v___x_981_; 
v___x_980_ = 0;
v___x_981_ = l_Lean_Environment_find_x3f(v_env_977_, v_kind_979_, v___x_980_);
if (!lean_is_scalar(v___x_981_))
{
lean_object* v_val_982_; lean_object* v___x_983_; lean_object* v___x_984_; uint8_t v___x_985_; 
v_val_982_ = lean_ctor_get(v___x_981_, 0);
lean_inc(v_val_982_);
lean_dec_ref_known(v___x_981_, 1);
v___x_983_ = l_Lean_ConstantInfo_type(v_val_982_);
lean_dec(v_val_982_);
v___x_984_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__8));
v___x_985_ = l_Lean_Expr_isConstOf(v___x_983_, v___x_984_);
lean_dec_ref(v___x_983_);
if (v___x_985_ == 0)
{
return v___x_985_;
}
else
{
lean_object* v___x_986_; 
v___x_986_ = l_Lean_Environment_evalConst___redArg(v_env_977_, v_opts_978_, v_kind_979_, v___x_985_);
if (lean_ptr_tag(v___x_986_) == 0)
{
lean_dec_ref_known(v___x_986_, 1);
return v___x_980_;
}
else
{
lean_object* v_a_987_; 
v_a_987_ = lean_ctor_get(v___x_986_, 0);
lean_inc(v_a_987_);
lean_dec_ref_known(v___x_986_, 1);
if (lean_obj_tag(v_a_987_) == 4)
{
lean_object* v_p_988_; 
v_p_988_ = lean_ctor_get(v_a_987_, 3);
if (lean_ptr_tag(v_p_988_) == 5)
{
lean_object* v_prec_989_; lean_object* v_lhsPrec_990_; uint8_t v___x_991_; 
v_prec_989_ = lean_ctor_get(v_a_987_, 1);
lean_inc(v_prec_989_);
v_lhsPrec_990_ = lean_ctor_get(v_a_987_, 2);
lean_inc(v_lhsPrec_990_);
lean_dec_ref_known(v_a_987_, 4);
v___x_991_ = lean_nat_dec_eq(v_prec_989_, v_lhsPrec_990_);
lean_dec(v_lhsPrec_990_);
lean_dec(v_prec_989_);
return v___x_991_;
}
else
{
lean_dec_ref_known(v_a_987_, 4);
return v___x_980_;
}
}
else
{
lean_dec(v_a_987_);
return v___x_980_;
}
}
}
}
else
{
return v___x_980_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter___boxed(lean_object* v_env_992_, lean_object* v_opts_993_, lean_object* v_kind_994_){
_start:
{
uint8_t v_res_995_; lean_object* v_r_996_; 
v_res_995_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(v_env_992_, v_opts_993_, v_kind_994_);
lean_dec(v_kind_994_);
lean_dec_ref(v_opts_993_);
lean_dec_ref(v_env_992_);
v_r_996_ = lean_box(v_res_995_);
return v_r_996_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(lean_object* v_a_1123_, lean_object* v_as_1124_, size_t v_i_1125_, size_t v_stop_1126_){
_start:
{
uint8_t v___x_1127_; 
v___x_1127_ = lean_usize_dec_eq(v_i_1125_, v_stop_1126_);
if (v___x_1127_ == 0)
{
lean_object* v___x_1128_; uint8_t v___x_1129_; 
v___x_1128_ = lean_array_uget_borrowed(v_as_1124_, v_i_1125_);
v___x_1129_ = lean_name_eq(v_a_1123_, v___x_1128_);
if (v___x_1129_ == 0)
{
size_t v___x_1130_; size_t v___x_1131_; 
v___x_1130_ = ((size_t)1ULL);
v___x_1131_ = lean_usize_add(v_i_1125_, v___x_1130_);
v_i_1125_ = v___x_1131_;
goto _start;
}
else
{
return v___x_1129_;
}
}
else
{
uint8_t v___x_1133_; 
v___x_1133_ = 0;
return v___x_1133_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0___boxed(lean_object* v_a_1134_, lean_object* v_as_1135_, lean_object* v_i_1136_, lean_object* v_stop_1137_){
_start:
{
size_t v_i_boxed_1138_; size_t v_stop_boxed_1139_; uint8_t v_res_1140_; lean_object* v_r_1141_; 
v_i_boxed_1138_ = lean_unbox_usize(v_i_1136_);
lean_dec(v_i_1136_);
v_stop_boxed_1139_ = lean_unbox_usize(v_stop_1137_);
lean_dec(v_stop_1137_);
v_res_1140_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(v_a_1134_, v_as_1135_, v_i_boxed_1138_, v_stop_boxed_1139_);
lean_dec_ref(v_as_1135_);
lean_dec(v_a_1134_);
v_r_1141_ = lean_box(v_res_1140_);
return v_r_1141_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(lean_object* v_as_1142_, lean_object* v_a_1143_){
_start:
{
lean_object* v___x_1144_; lean_object* v___x_1145_; uint8_t v___x_1146_; 
v___x_1144_ = lean_unsigned_to_nat(0u);
v___x_1145_ = lean_array_get_size(v_as_1142_);
v___x_1146_ = lean_nat_dec_lt(v___x_1144_, v___x_1145_);
if (v___x_1146_ == 0)
{
return v___x_1146_;
}
else
{
size_t v___x_1147_; size_t v___x_1148_; uint8_t v___x_1149_; 
v___x_1147_ = ((size_t)0ULL);
v___x_1148_ = lean_usize_of_nat(v___x_1145_);
v___x_1149_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0_spec__0(v_a_1143_, v_as_1142_, v___x_1147_, v___x_1148_);
return v___x_1149_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0___boxed(lean_object* v_as_1150_, lean_object* v_a_1151_){
_start:
{
uint8_t v_res_1152_; lean_object* v_r_1153_; 
v_res_1152_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v_as_1150_, v_a_1151_);
lean_dec(v_a_1151_);
lean_dec_ref(v_as_1150_);
v_r_1153_ = lean_box(v_res_1152_);
return v_r_1153_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(lean_object* v_x_1159_){
_start:
{
switch(lean_ptr_tag(v_x_1159_))
{
case 5:
{
uint8_t v___x_1160_; 
v___x_1160_ = 1;
return v___x_1160_;
}
case 6:
{
uint8_t v___x_1161_; 
v___x_1161_ = 1;
return v___x_1161_;
}
case 12:
{
uint8_t v___x_1162_; 
v___x_1162_ = 1;
return v___x_1162_;
}
case 0:
{
lean_object* v_name_1163_; lean_object* v___x_1164_; uint8_t v___x_1165_; 
v_name_1163_ = lean_ctor_get(v_x_1159_, 0);
v___x_1164_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_emptyParserAliases));
v___x_1165_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v___x_1164_, v_name_1163_);
return v___x_1165_;
}
case 1:
{
lean_object* v_name_1166_; lean_object* v_p_1167_; lean_object* v___x_1168_; uint8_t v___x_1169_; 
v_name_1166_ = lean_ctor_get(v_x_1159_, 0);
v_p_1167_ = lean_ctor_get(v_x_1159_, 1);
v___x_1168_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_transparentParserAliases));
v___x_1169_ = l_Array_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr_spec__0(v___x_1168_, v_name_1166_);
if (v___x_1169_ == 0)
{
return v___x_1169_;
}
else
{
v_x_1159_ = v_p_1167_;
goto _start;
}
}
case 2:
{
lean_object* v_name_1171_; lean_object* v_p_u2081_1172_; lean_object* v_p_u2082_1173_; lean_object* v___x_1177_; uint8_t v___x_1178_; 
v_name_1171_ = lean_ctor_get(v_x_1159_, 0);
v_p_u2081_1172_ = lean_ctor_get(v_x_1159_, 1);
v_p_u2082_1173_ = lean_ctor_get(v_x_1159_, 2);
v___x_1177_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__0));
v___x_1178_ = lean_name_eq(v_name_1171_, v___x_1177_);
if (v___x_1178_ == 0)
{
lean_object* v___x_1179_; uint8_t v___x_1180_; 
v___x_1179_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___closed__2));
v___x_1180_ = lean_name_eq(v_name_1171_, v___x_1179_);
if (v___x_1180_ == 0)
{
return v___x_1180_;
}
else
{
goto v___jp_1174_;
}
}
else
{
goto v___jp_1174_;
}
v___jp_1174_:
{
uint8_t v___x_1175_; 
v___x_1175_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_p_u2081_1172_);
if (v___x_1175_ == 0)
{
return v___x_1175_;
}
else
{
v_x_1159_ = v_p_u2082_1173_;
goto _start;
}
}
}
case 3:
{
lean_object* v_p_1181_; 
v_p_1181_ = lean_ctor_get(v_x_1159_, 2);
v_x_1159_ = v_p_1181_;
goto _start;
}
case 9:
{
lean_object* v_p_1183_; 
v_p_1183_ = lean_ctor_get(v_x_1159_, 2);
v_x_1159_ = v_p_1183_;
goto _start;
}
default: 
{
uint8_t v___x_1185_; 
v___x_1185_ = 0;
return v___x_1185_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr___boxed(lean_object* v_x_1186_){
_start:
{
uint8_t v_res_1187_; lean_object* v_r_1188_; 
v_res_1187_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_x_1186_);
lean_dec_ref(v_x_1186_);
v_r_1188_ = lean_box(v_res_1187_);
return v_r_1188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1(lean_object* v_env_1189_, lean_object* v_opts_1190_, lean_object* v_kind_1191_){
_start:
{
uint8_t v___x_1192_; lean_object* v___x_1193_; 
v___x_1192_ = 1;
v___x_1193_ = l_Lean_Environment_evalConst___redArg(v_env_1189_, v_opts_1190_, v_kind_1191_, v___x_1192_);
if (lean_ptr_tag(v___x_1193_) == 0)
{
lean_object* v___x_1194_; 
lean_dec_ref_known(v___x_1193_, 1);
v___x_1194_ = lean_box(0);
return v___x_1194_;
}
else
{
lean_object* v_a_1195_; lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1202_; 
v_a_1195_ = lean_ctor_get(v___x_1193_, 0);
v_isSharedCheck_1202_ = !lean_is_exclusive(v___x_1193_);
if (v_isSharedCheck_1202_ == 0)
{
v___x_1197_ = v___x_1193_;
v_isShared_1198_ = v_isSharedCheck_1202_;
goto v_resetjp_1196_;
}
else
{
lean_inc(v_a_1195_);
lean_dec(v___x_1193_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1202_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v___x_1200_; 
if (v_isShared_1198_ == 0)
{
v___x_1200_ = v___x_1197_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v_a_1195_);
v___x_1200_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
return v___x_1200_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1___boxed(lean_object* v_env_1203_, lean_object* v_opts_1204_, lean_object* v_kind_1205_){
_start:
{
lean_object* v_res_1206_; 
v_res_1206_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter_unsafe__1(v_env_1203_, v_opts_1204_, v_kind_1205_);
lean_dec(v_kind_1205_);
lean_dec_ref(v_opts_1204_);
lean_dec_ref(v_env_1203_);
return v_res_1206_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(lean_object* v_env_1207_, lean_object* v_opts_1208_, lean_object* v_kind_1209_){
_start:
{
uint8_t v___x_1210_; lean_object* v___x_1211_; 
v___x_1210_ = 0;
v___x_1211_ = l_Lean_Environment_find_x3f(v_env_1207_, v_kind_1209_, v___x_1210_);
if (!lean_is_scalar(v___x_1211_))
{
lean_object* v_val_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; uint8_t v___x_1215_; 
v_val_1212_ = lean_ctor_get(v___x_1211_, 0);
lean_inc(v_val_1212_);
lean_dec_ref_known(v___x_1211_, 1);
v___x_1213_ = l_Lean_ConstantInfo_type(v_val_1212_);
lean_dec(v_val_1212_);
v___x_1214_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f___closed__6));
v___x_1215_ = l_Lean_Expr_isConstOf(v___x_1213_, v___x_1214_);
lean_dec_ref(v___x_1213_);
if (v___x_1215_ == 0)
{
return v___x_1215_;
}
else
{
lean_object* v___x_1216_; 
v___x_1216_ = l_Lean_Environment_evalConst___redArg(v_env_1207_, v_opts_1208_, v_kind_1209_, v___x_1215_);
if (lean_ptr_tag(v___x_1216_) == 0)
{
lean_dec_ref_known(v___x_1216_, 1);
return v___x_1210_;
}
else
{
lean_object* v_a_1217_; 
v_a_1217_ = lean_ctor_get(v___x_1216_, 0);
lean_inc(v_a_1217_);
lean_dec_ref_known(v___x_1216_, 1);
if (lean_obj_tag(v_a_1217_) == 4)
{
lean_dec_ref_known(v_a_1217_, 4);
return v___x_1210_;
}
else
{
uint8_t v___x_1218_; 
v___x_1218_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAtomicParserDescr(v_a_1217_);
lean_dec(v_a_1217_);
return v___x_1218_;
}
}
}
}
else
{
return v___x_1210_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter___boxed(lean_object* v_env_1219_, lean_object* v_opts_1220_, lean_object* v_kind_1221_){
_start:
{
uint8_t v_res_1222_; lean_object* v_r_1223_; 
v_res_1222_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(v_env_1219_, v_opts_1220_, v_kind_1221_);
lean_dec(v_kind_1221_);
lean_dec_ref(v_opts_1220_);
lean_dec_ref(v_env_1219_);
v_r_1223_ = lean_box(v_res_1222_);
return v_r_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getConditionalFormatter_x3f(lean_object* v_env_1224_, lean_object* v_kind_1225_){
_start:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; 
v___x_1226_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_1227_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_1226_, v_env_1224_, v_kind_1225_);
v___x_1228_ = l_List_head_x3f___redArg(v___x_1227_);
lean_dec(v___x_1227_);
return v___x_1228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getConditionalFormatter_x3f___boxed(lean_object* v_env_1229_, lean_object* v_kind_1230_){
_start:
{
lean_object* v_res_1231_; 
v_res_1231_ = l_Lean_Fmt_getConditionalFormatter_x3f(v_env_1229_, v_kind_1230_);
lean_dec(v_kind_1230_);
lean_dec_ref(v_env_1229_);
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getQuantifierFormatter_x3f(lean_object* v_env_1232_, lean_object* v_kind_1233_){
_start:
{
lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1234_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_1235_ = l_Lean_KeyedDeclsAttribute_getValues___redArg(v___x_1234_, v_env_1232_, v_kind_1233_);
v___x_1236_ = l_List_head_x3f___redArg(v___x_1235_);
lean_dec(v___x_1235_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_getQuantifierFormatter_x3f___boxed(lean_object* v_env_1237_, lean_object* v_kind_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l_Lean_Fmt_getQuantifierFormatter_x3f(v_env_1237_, v_kind_1238_);
lean_dec(v_kind_1238_);
lean_dec_ref(v_env_1237_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1(lean_object* v_msg_1254_){
_start:
{
lean_object* v___f_1255_; lean_object* v___f_1256_; lean_object* v___f_1257_; lean_object* v___f_1258_; lean_object* v___f_1259_; lean_object* v___f_1260_; lean_object* v___f_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___f_1255_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__0));
v___f_1256_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__1));
v___f_1257_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__2));
v___f_1258_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__3));
v___f_1259_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__4));
v___f_1260_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__5));
v___f_1261_ = ((lean_object*)(l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1___closed__6));
v___x_1262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___f_1255_);
lean_ctor_set(v___x_1262_, 1, v___f_1256_);
v___x_1263_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1263_, 0, v___x_1262_);
lean_ctor_set(v___x_1263_, 1, v___f_1257_);
lean_ctor_set(v___x_1263_, 2, v___f_1258_);
lean_ctor_set(v___x_1263_, 3, v___f_1259_);
lean_ctor_set(v___x_1263_, 4, v___f_1260_);
v___x_1264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1264_, 0, v___x_1263_);
lean_ctor_set(v___x_1264_, 1, v___f_1261_);
v___x_1265_ = ((lean_object*)(l_Lean_Fmt_instInhabitedQuantifierChain_default));
v___x_1266_ = l_instInhabitedOfMonad___redArg(v___x_1264_, v___x_1265_);
v___x_1267_ = lean_panic_fn_borrowed(v___x_1266_, v_msg_1254_);
lean_dec(v___x_1266_);
return v___x_1267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(lean_object* v_env_1268_, lean_object* v_a_1269_){
_start:
{
lean_object* v_snd_1270_; lean_object* v___x_1272_; uint8_t v_isShared_1273_; uint8_t v_isSharedCheck_1333_; 
v_snd_1270_ = lean_ctor_get(v_a_1269_, 1);
v_isSharedCheck_1333_ = !lean_is_exclusive(v_a_1269_);
if (v_isSharedCheck_1333_ == 0)
{
lean_object* v_unused_1334_; 
v_unused_1334_ = lean_ctor_get(v_a_1269_, 0);
lean_dec(v_unused_1334_);
v___x_1272_ = v_a_1269_;
v_isShared_1273_ = v_isSharedCheck_1333_;
goto v_resetjp_1271_;
}
else
{
lean_inc(v_snd_1270_);
lean_dec(v_a_1269_);
v___x_1272_ = lean_box(0);
v_isShared_1273_ = v_isSharedCheck_1333_;
goto v_resetjp_1271_;
}
v_resetjp_1271_:
{
lean_object* v_snd_1274_; lean_object* v_fst_1275_; lean_object* v___x_1277_; uint8_t v_isShared_1278_; uint8_t v_isSharedCheck_1332_; 
v_snd_1274_ = lean_ctor_get(v_snd_1270_, 1);
v_fst_1275_ = lean_ctor_get(v_snd_1270_, 0);
v_isSharedCheck_1332_ = !lean_is_exclusive(v_snd_1270_);
if (v_isSharedCheck_1332_ == 0)
{
v___x_1277_ = v_snd_1270_;
v_isShared_1278_ = v_isSharedCheck_1332_;
goto v_resetjp_1276_;
}
else
{
lean_inc(v_snd_1274_);
lean_inc(v_fst_1275_);
lean_dec(v_snd_1270_);
v___x_1277_ = lean_box(0);
v_isShared_1278_ = v_isSharedCheck_1332_;
goto v_resetjp_1276_;
}
v_resetjp_1276_:
{
if (lean_obj_tag(v_fst_1275_) == 1)
{
lean_object* v_fst_1279_; lean_object* v_snd_1280_; lean_object* v___x_1282_; uint8_t v_isShared_1283_; uint8_t v_isSharedCheck_1314_; 
v_fst_1279_ = lean_ctor_get(v_snd_1274_, 0);
v_snd_1280_ = lean_ctor_get(v_snd_1274_, 1);
v_isSharedCheck_1314_ = !lean_is_exclusive(v_snd_1274_);
if (v_isSharedCheck_1314_ == 0)
{
v___x_1282_ = v_snd_1274_;
v_isShared_1283_ = v_isSharedCheck_1314_;
goto v_resetjp_1281_;
}
else
{
lean_inc(v_snd_1280_);
lean_inc(v_fst_1279_);
lean_dec(v_snd_1274_);
v___x_1282_ = lean_box(0);
v_isShared_1283_ = v_isSharedCheck_1314_;
goto v_resetjp_1281_;
}
v_resetjp_1281_:
{
lean_object* v_val_1284_; lean_object* v___x_1285_; 
v_val_1284_ = lean_ctor_get(v_fst_1275_, 0);
lean_inc(v_val_1284_);
lean_inc(v_fst_1279_);
v___x_1285_ = lean_apply_1(v_val_1284_, v_fst_1279_);
if (lean_obj_tag(v___x_1285_) == 1)
{
lean_object* v_val_1286_; lean_object* v_toQuantifierHeadComponents_1287_; lean_object* v_body_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1294_; 
lean_dec_ref_known(v_fst_1275_, 1);
lean_dec(v_fst_1279_);
v_val_1286_ = lean_ctor_get(v___x_1285_, 0);
lean_inc(v_val_1286_);
lean_dec_ref_known(v___x_1285_, 1);
v_toQuantifierHeadComponents_1287_ = lean_ctor_get(v_val_1286_, 0);
lean_inc_ref(v_toQuantifierHeadComponents_1287_);
v_body_1288_ = lean_ctor_get(v_val_1286_, 1);
lean_inc_n(v_body_1288_, 2);
lean_dec(v_val_1286_);
v___x_1289_ = lean_box(0);
v___x_1290_ = lean_array_push(v_snd_1280_, v_toQuantifierHeadComponents_1287_);
v___x_1291_ = l_Lean_Syntax_getKind(v_body_1288_);
v___x_1292_ = l_Lean_Fmt_getQuantifierFormatter_x3f(v_env_1268_, v___x_1291_);
lean_dec(v___x_1291_);
if (v_isShared_1283_ == 0)
{
lean_ctor_set(v___x_1282_, 1, v___x_1290_);
lean_ctor_set(v___x_1282_, 0, v_body_1288_);
v___x_1294_ = v___x_1282_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v_body_1288_);
lean_ctor_set(v_reuseFailAlloc_1302_, 1, v___x_1290_);
v___x_1294_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
lean_object* v___x_1296_; 
if (v_isShared_1278_ == 0)
{
lean_ctor_set(v___x_1277_, 1, v___x_1294_);
lean_ctor_set(v___x_1277_, 0, v___x_1292_);
v___x_1296_ = v___x_1277_;
goto v_reusejp_1295_;
}
else
{
lean_object* v_reuseFailAlloc_1301_; 
v_reuseFailAlloc_1301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1301_, 0, v___x_1292_);
lean_ctor_set(v_reuseFailAlloc_1301_, 1, v___x_1294_);
v___x_1296_ = v_reuseFailAlloc_1301_;
goto v_reusejp_1295_;
}
v_reusejp_1295_:
{
lean_object* v___x_1298_; 
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 1, v___x_1296_);
lean_ctor_set(v___x_1272_, 0, v___x_1289_);
v___x_1298_ = v___x_1272_;
goto v_reusejp_1297_;
}
else
{
lean_object* v_reuseFailAlloc_1300_; 
v_reuseFailAlloc_1300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1300_, 0, v___x_1289_);
lean_ctor_set(v_reuseFailAlloc_1300_, 1, v___x_1296_);
v___x_1298_ = v_reuseFailAlloc_1300_;
goto v_reusejp_1297_;
}
v_reusejp_1297_:
{
v_a_1269_ = v___x_1298_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1306_; 
lean_dec(v___x_1285_);
lean_inc(v_fst_1279_);
lean_inc(v_snd_1280_);
v___x_1303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1303_, 0, v_snd_1280_);
lean_ctor_set(v___x_1303_, 1, v_fst_1279_);
v___x_1304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1303_);
if (v_isShared_1283_ == 0)
{
v___x_1306_ = v___x_1282_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v_fst_1279_);
lean_ctor_set(v_reuseFailAlloc_1313_, 1, v_snd_1280_);
v___x_1306_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___x_1308_; 
if (v_isShared_1278_ == 0)
{
lean_ctor_set(v___x_1277_, 1, v___x_1306_);
v___x_1308_ = v___x_1277_;
goto v_reusejp_1307_;
}
else
{
lean_object* v_reuseFailAlloc_1312_; 
v_reuseFailAlloc_1312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1312_, 0, v_fst_1275_);
lean_ctor_set(v_reuseFailAlloc_1312_, 1, v___x_1306_);
v___x_1308_ = v_reuseFailAlloc_1312_;
goto v_reusejp_1307_;
}
v_reusejp_1307_:
{
lean_object* v___x_1310_; 
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 1, v___x_1308_);
lean_ctor_set(v___x_1272_, 0, v___x_1304_);
v___x_1310_ = v___x_1272_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1311_; 
v_reuseFailAlloc_1311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1311_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1311_, 1, v___x_1308_);
v___x_1310_ = v_reuseFailAlloc_1311_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
return v___x_1310_;
}
}
}
}
}
}
else
{
lean_object* v_fst_1315_; lean_object* v_snd_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1331_; 
v_fst_1315_ = lean_ctor_get(v_snd_1274_, 0);
v_snd_1316_ = lean_ctor_get(v_snd_1274_, 1);
v_isSharedCheck_1331_ = !lean_is_exclusive(v_snd_1274_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1318_ = v_snd_1274_;
v_isShared_1319_ = v_isSharedCheck_1331_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_snd_1316_);
lean_inc(v_fst_1315_);
lean_dec(v_snd_1274_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1331_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1323_; 
lean_inc(v_fst_1315_);
lean_inc(v_snd_1316_);
v___x_1320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1320_, 0, v_snd_1316_);
lean_ctor_set(v___x_1320_, 1, v_fst_1315_);
v___x_1321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
if (v_isShared_1319_ == 0)
{
v___x_1323_ = v___x_1318_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v_fst_1315_);
lean_ctor_set(v_reuseFailAlloc_1330_, 1, v_snd_1316_);
v___x_1323_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
lean_object* v___x_1325_; 
if (v_isShared_1278_ == 0)
{
lean_ctor_set(v___x_1277_, 1, v___x_1323_);
v___x_1325_ = v___x_1277_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v_fst_1275_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v___x_1323_);
v___x_1325_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
lean_object* v___x_1327_; 
if (v_isShared_1273_ == 0)
{
lean_ctor_set(v___x_1272_, 1, v___x_1325_);
lean_ctor_set(v___x_1272_, 0, v___x_1321_);
v___x_1327_ = v___x_1272_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v___x_1321_);
lean_ctor_set(v_reuseFailAlloc_1328_, 1, v___x_1325_);
v___x_1327_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
return v___x_1327_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg___boxed(lean_object* v_env_1335_, lean_object* v_a_1336_){
_start:
{
lean_object* v_res_1337_; 
v_res_1337_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1335_, v_a_1336_);
lean_dec_ref(v_env_1335_);
return v_res_1337_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3(void){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1342_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__2));
v___x_1343_ = lean_unsigned_to_nat(2u);
v___x_1344_ = lean_unsigned_to_nat(248u);
v___x_1345_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__1));
v___x_1346_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__0));
v___x_1347_ = l_mkPanicMessageWithDecl(v___x_1346_, v___x_1345_, v___x_1344_, v___x_1343_, v___x_1342_);
return v___x_1347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(lean_object* v_env_1348_, lean_object* v_deconstructQuantifier_x3f_1349_, lean_object* v_stx_1350_){
_start:
{
lean_object* v_deconstructQuantifier_x3f_1351_; lean_object* v_quantifiers_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v_fst_1358_; 
v_deconstructQuantifier_x3f_1351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_deconstructQuantifier_x3f_1351_, 0, v_deconstructQuantifier_x3f_1349_);
v_quantifiers_1352_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__0));
v___x_1353_ = lean_box(0);
v___x_1354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1354_, 0, v_stx_1350_);
lean_ctor_set(v___x_1354_, 1, v_quantifiers_1352_);
v___x_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1355_, 0, v_deconstructQuantifier_x3f_1351_);
lean_ctor_set(v___x_1355_, 1, v___x_1354_);
v___x_1356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1356_, 0, v___x_1353_);
lean_ctor_set(v___x_1356_, 1, v___x_1355_);
v___x_1357_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1348_, v___x_1356_);
v_fst_1358_ = lean_ctor_get(v___x_1357_, 0);
lean_inc(v_fst_1358_);
lean_dec_ref(v___x_1357_);
if (!lean_is_scalar(v_fst_1358_))
{
lean_object* v_val_1361_; 
v_val_1361_ = lean_ctor_get(v_fst_1358_, 0);
lean_inc(v_val_1361_);
lean_dec_ref_known(v_fst_1358_, 1);
return v_val_1361_;
}
else
{
lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1359_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___closed__3);
v___x_1360_ = l_panic___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__1(v___x_1359_);
return v___x_1360_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain___boxed(lean_object* v_env_1362_, lean_object* v_deconstructQuantifier_x3f_1363_, lean_object* v_stx_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(v_env_1362_, v_deconstructQuantifier_x3f_1363_, v_stx_1364_);
lean_dec_ref(v_env_1362_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0(lean_object* v_env_1366_, lean_object* v_inst_1367_, lean_object* v_a_1368_){
_start:
{
lean_object* v___x_1369_; 
v___x_1369_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___redArg(v_env_1366_, v_a_1368_);
return v___x_1369_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0___boxed(lean_object* v_env_1370_, lean_object* v_inst_1371_, lean_object* v_a_1372_){
_start:
{
lean_object* v_res_1373_; 
v_res_1373_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain_spec__0(v_env_1370_, v_inst_1371_, v_a_1372_);
lean_dec_ref(v_env_1370_);
return v_res_1373_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(lean_object* v_x_1374_, lean_object* v_x_1375_){
_start:
{
if (!lean_is_scalar(v_x_1374_))
{
if (!lean_is_scalar(v_x_1375_))
{
lean_object* v_val_1379_; lean_object* v_val_1380_; uint8_t v___x_1381_; 
v_val_1379_ = lean_ctor_get(v_x_1374_, 0);
v_val_1380_ = lean_ctor_get(v_x_1375_, 0);
v___x_1381_ = l_Lean_Fmt_instBEqInfixOperationPrecs_beq(v_val_1379_, v_val_1380_);
return v___x_1381_;
}
else
{
uint8_t v___x_1378_; 
v___x_1378_ = 0;
return v___x_1378_;
}
}
else
{
if (!lean_is_scalar(v_x_1375_))
{
uint8_t v___x_1377_; 
v___x_1377_ = 0;
return v___x_1377_;
}
else
{
uint8_t v___x_1376_; 
v___x_1376_ = 1;
return v___x_1376_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1___boxed(lean_object* v_x_1382_, lean_object* v_x_1383_){
_start:
{
uint8_t v_res_1384_; lean_object* v_r_1385_; 
v_res_1384_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(v_x_1382_, v_x_1383_);
lean_dec(v_x_1383_);
lean_dec(v_x_1382_);
v_r_1385_ = lean_box(v_res_1384_);
return v_r_1385_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(lean_object* v_a_1386_, lean_object* v_x_1387_){
_start:
{
if (!lean_is_scalar(v_x_1387_))
{
lean_object* v_key_1389_; lean_object* v_tail_1390_; uint8_t v___x_1391_; 
v_key_1389_ = lean_ctor_get(v_x_1387_, 0);
v_tail_1390_ = lean_ctor_get(v_x_1387_, 2);
v___x_1391_ = lean_name_eq(v_key_1389_, v_a_1386_);
if (v___x_1391_ == 0)
{
v_x_1387_ = v_tail_1390_;
goto _start;
}
else
{
return v___x_1391_;
}
}
else
{
uint8_t v___x_1388_; 
v___x_1388_ = 0;
return v___x_1388_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg___boxed(lean_object* v_a_1393_, lean_object* v_x_1394_){
_start:
{
uint8_t v_res_1395_; lean_object* v_r_1396_; 
v_res_1395_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1393_, v_x_1394_);
lean_dec(v_x_1394_);
lean_dec(v_a_1393_);
v_r_1396_ = lean_box(v_res_1395_);
return v_r_1396_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(lean_object* v_m_1397_, lean_object* v_a_1398_){
_start:
{
lean_object* v_buckets_1399_; lean_object* v___x_1400_; uint64_t v___y_1402_; 
v_buckets_1399_ = lean_ctor_get(v_m_1397_, 1);
v___x_1400_ = lean_array_get_size(v_buckets_1399_);
if (lean_obj_tag(v_a_1398_) == 0)
{
uint64_t v___x_1416_; 
v___x_1416_ = 1723ULL;
v___y_1402_ = v___x_1416_;
goto v___jp_1401_;
}
else
{
uint64_t v_hash_1417_; 
v_hash_1417_ = lean_ctor_get_uint64(v_a_1398_, sizeof(void*)*2);
v___y_1402_ = v_hash_1417_;
goto v___jp_1401_;
}
v___jp_1401_:
{
uint64_t v___x_1403_; uint64_t v___x_1404_; uint64_t v_fold_1405_; uint64_t v___x_1406_; uint64_t v___x_1407_; uint64_t v___x_1408_; size_t v___x_1409_; size_t v___x_1410_; size_t v___x_1411_; size_t v___x_1412_; size_t v___x_1413_; lean_object* v___x_1414_; uint8_t v___x_1415_; 
v___x_1403_ = 32ULL;
v___x_1404_ = lean_uint64_shift_right(v___y_1402_, v___x_1403_);
v_fold_1405_ = lean_uint64_xor(v___y_1402_, v___x_1404_);
v___x_1406_ = 16ULL;
v___x_1407_ = lean_uint64_shift_right(v_fold_1405_, v___x_1406_);
v___x_1408_ = lean_uint64_xor(v_fold_1405_, v___x_1407_);
v___x_1409_ = lean_uint64_to_usize(v___x_1408_);
v___x_1410_ = lean_usize_of_nat(v___x_1400_);
v___x_1411_ = ((size_t)1ULL);
v___x_1412_ = lean_usize_sub(v___x_1410_, v___x_1411_);
v___x_1413_ = lean_usize_land(v___x_1409_, v___x_1412_);
v___x_1414_ = lean_array_uget_borrowed(v_buckets_1399_, v___x_1413_);
v___x_1415_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1398_, v___x_1414_);
return v___x_1415_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg___boxed(lean_object* v_m_1418_, lean_object* v_a_1419_){
_start:
{
uint8_t v_res_1420_; lean_object* v_r_1421_; 
v_res_1420_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_m_1418_, v_a_1419_);
lean_dec(v_a_1419_);
lean_dec_ref(v_m_1418_);
v_r_1421_ = lean_box(v_res_1420_);
return v_r_1421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(lean_object* v_env_1422_, lean_object* v_opts_1423_, lean_object* v_op_1424_, lean_object* v_stx_1425_){
_start:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; uint8_t v___x_1444_; 
v___x_1442_ = l_Lean_Syntax_getNumArgs(v_stx_1425_);
v___x_1443_ = lean_unsigned_to_nat(3u);
v___x_1444_ = lean_nat_dec_eq(v___x_1442_, v___x_1443_);
lean_dec(v___x_1442_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; 
v___x_1445_ = lean_unsigned_to_nat(1u);
v___x_1446_ = lean_mk_empty_array_with_capacity(v___x_1445_);
v___x_1447_ = lean_array_push(v___x_1446_, v_stx_1425_);
return v___x_1447_;
}
else
{
lean_object* v_precs_x3f_1448_; lean_object* v_extendedChainKinds_1449_; lean_object* v___x_1450_; 
v_precs_x3f_1448_ = lean_ctor_get(v_op_1424_, 0);
v_extendedChainKinds_1449_ = lean_ctor_get(v_op_1424_, 1);
lean_inc(v_stx_1425_);
v___x_1450_ = l_Lean_Syntax_getKind(v_stx_1425_);
if (!lean_is_scalar(v_precs_x3f_1448_))
{
lean_object* v_op_x27_x3f_1456_; 
v_op_x27_x3f_1456_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_1422_, v_opts_1423_, v___x_1450_);
if (!lean_is_scalar(v_op_x27_x3f_1456_))
{
lean_object* v_val_1457_; lean_object* v_precs_x3f_1458_; uint8_t v___x_1459_; 
v_val_1457_ = lean_ctor_get(v_op_x27_x3f_1456_, 0);
lean_inc(v_val_1457_);
lean_dec_ref_known(v_op_x27_x3f_1456_, 1);
v_precs_x3f_1458_ = lean_ctor_get(v_val_1457_, 0);
lean_inc(v_precs_x3f_1458_);
lean_dec(v_val_1457_);
v___x_1459_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__1(v_precs_x3f_1458_, v_precs_x3f_1448_);
lean_dec(v_precs_x3f_1458_);
if (v___x_1459_ == 0)
{
goto v___jp_1451_;
}
else
{
lean_dec(v___x_1450_);
goto v___jp_1426_;
}
}
else
{
goto v___jp_1451_;
}
}
else
{
goto v___jp_1451_;
}
v___jp_1451_:
{
uint8_t v___x_1452_; 
v___x_1452_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_extendedChainKinds_1449_, v___x_1450_);
lean_dec(v___x_1450_);
if (v___x_1452_ == 0)
{
lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1453_ = lean_unsigned_to_nat(1u);
v___x_1454_ = lean_mk_empty_array_with_capacity(v___x_1453_);
v___x_1455_ = lean_array_push(v___x_1454_, v_stx_1425_);
return v___x_1455_;
}
else
{
goto v___jp_1426_;
}
}
}
v___jp_1426_:
{
lean_object* v___x_1427_; lean_object* v_op_1428_; uint8_t v___x_1429_; 
v___x_1427_ = lean_unsigned_to_nat(1u);
v_op_1428_ = l_Lean_Syntax_getArg(v_stx_1425_, v___x_1427_);
v___x_1429_ = l_Lean_Syntax_isAtom(v_op_1428_);
if (v___x_1429_ == 0)
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
lean_dec(v_op_1428_);
v___x_1430_ = lean_mk_empty_array_with_capacity(v___x_1427_);
v___x_1431_ = lean_array_push(v___x_1430_, v_stx_1425_);
return v___x_1431_;
}
else
{
lean_object* v___x_1432_; lean_object* v_left_1433_; lean_object* v___x_1434_; lean_object* v_right_1435_; lean_object* v_leftChain_1436_; lean_object* v_rightChain_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___x_1432_ = lean_unsigned_to_nat(0u);
v_left_1433_ = l_Lean_Syntax_getArg(v_stx_1425_, v___x_1432_);
v___x_1434_ = lean_unsigned_to_nat(2u);
v_right_1435_ = l_Lean_Syntax_getArg(v_stx_1425_, v___x_1434_);
lean_dec(v_stx_1425_);
v_leftChain_1436_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1422_, v_opts_1423_, v_op_1424_, v_left_1433_);
v_rightChain_1437_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1422_, v_opts_1423_, v_op_1424_, v_right_1435_);
v___x_1438_ = lean_mk_empty_array_with_capacity(v___x_1427_);
v___x_1439_ = lean_array_push(v___x_1438_, v_op_1428_);
v___x_1440_ = l_Array_append___redArg(v_leftChain_1436_, v___x_1439_);
lean_dec_ref(v___x_1439_);
v___x_1441_ = l_Array_append___redArg(v___x_1440_, v_rightChain_1437_);
lean_dec_ref(v_rightChain_1437_);
return v___x_1441_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain___boxed(lean_object* v_env_1460_, lean_object* v_opts_1461_, lean_object* v_op_1462_, lean_object* v_stx_1463_){
_start:
{
lean_object* v_res_1464_; 
v_res_1464_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_1460_, v_opts_1461_, v_op_1462_, v_stx_1463_);
lean_dec_ref(v_op_1462_);
lean_dec_ref(v_opts_1461_);
lean_dec_ref(v_env_1460_);
return v_res_1464_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0(lean_object* v_00_u03b2_1465_, lean_object* v_m_1466_, lean_object* v_a_1467_){
_start:
{
uint8_t v___x_1468_; 
v___x_1468_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___redArg(v_m_1466_, v_a_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0___boxed(lean_object* v_00_u03b2_1469_, lean_object* v_m_1470_, lean_object* v_a_1471_){
_start:
{
uint8_t v_res_1472_; lean_object* v_r_1473_; 
v_res_1472_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0(v_00_u03b2_1469_, v_m_1470_, v_a_1471_);
lean_dec(v_a_1471_);
lean_dec_ref(v_m_1470_);
v_r_1473_ = lean_box(v_res_1472_);
return v_r_1473_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0(lean_object* v_00_u03b2_1474_, lean_object* v_a_1475_, lean_object* v_x_1476_){
_start:
{
uint8_t v___x_1477_; 
v___x_1477_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_1475_, v_x_1476_);
return v___x_1477_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1478_, lean_object* v_a_1479_, lean_object* v_x_1480_){
_start:
{
uint8_t v_res_1481_; lean_object* v_r_1482_; 
v_res_1481_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0(v_00_u03b2_1478_, v_a_1479_, v_x_1480_);
lean_dec(v_x_1480_);
lean_dec(v_a_1479_);
v_r_1482_ = lean_box(v_res_1481_);
return v_r_1482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(lean_object* v___x_1483_, lean_object* v___x_1484_, lean_object* v___x_1485_, lean_object* v_a_1486_, lean_object* v_b_1487_){
_start:
{
lean_object* v_it_1489_; lean_object* v_startInclusive_1490_; lean_object* v_endExclusive_1491_; 
if (!lean_is_scalar(v_a_1486_))
{
lean_object* v_currPos_1497_; lean_object* v_searcher_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1602_; 
v_currPos_1497_ = lean_ctor_get(v_a_1486_, 0);
v_searcher_1498_ = lean_ctor_get(v_a_1486_, 1);
v_isSharedCheck_1602_ = !lean_is_exclusive(v_a_1486_);
if (v_isSharedCheck_1602_ == 0)
{
v___x_1500_ = v_a_1486_;
v_isShared_1501_ = v_isSharedCheck_1602_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_searcher_1498_);
lean_inc(v_currPos_1497_);
lean_dec(v_a_1486_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1602_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v_it_1503_; lean_object* v_it_1509_; lean_object* v_startPos_1510_; lean_object* v_endPos_1511_; 
switch(lean_obj_tag(v_searcher_1498_))
{
case 0:
{
lean_object* v_pos_1524_; lean_object* v___x_1526_; uint8_t v_isShared_1527_; uint8_t v_isSharedCheck_1536_; 
lean_del_object(v___x_1500_);
v_pos_1524_ = lean_ctor_get(v_searcher_1498_, 0);
v_isSharedCheck_1536_ = !lean_is_exclusive(v_searcher_1498_);
if (v_isSharedCheck_1536_ == 0)
{
v___x_1526_ = v_searcher_1498_;
v_isShared_1527_ = v_isSharedCheck_1536_;
goto v_resetjp_1525_;
}
else
{
lean_inc(v_pos_1524_);
lean_dec(v_searcher_1498_);
v___x_1526_ = lean_box(0);
v_isShared_1527_ = v_isSharedCheck_1536_;
goto v_resetjp_1525_;
}
v_resetjp_1525_:
{
lean_object* v_startInclusive_1528_; lean_object* v_endExclusive_1529_; lean_object* v___x_1530_; uint8_t v_decide_1531_; 
v_startInclusive_1528_ = lean_ctor_get(v___x_1484_, 1);
v_endExclusive_1529_ = lean_ctor_get(v___x_1484_, 2);
v___x_1530_ = lean_nat_sub(v_endExclusive_1529_, v_startInclusive_1528_);
v_decide_1531_ = lean_nat_dec_eq(v_pos_1524_, v___x_1530_);
lean_dec(v___x_1530_);
if (v_decide_1531_ == 0)
{
lean_object* v___x_1533_; 
lean_inc(v_pos_1524_);
if (v_isShared_1527_ == 0)
{
lean_ctor_set_tag(v___x_1526_, 1);
v___x_1533_ = v___x_1526_;
goto v_reusejp_1532_;
}
else
{
lean_object* v_reuseFailAlloc_1534_; 
v_reuseFailAlloc_1534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1534_, 0, v_pos_1524_);
v___x_1533_ = v_reuseFailAlloc_1534_;
goto v_reusejp_1532_;
}
v_reusejp_1532_:
{
lean_inc(v_pos_1524_);
v_it_1509_ = v___x_1533_;
v_startPos_1510_ = v_pos_1524_;
v_endPos_1511_ = v_pos_1524_;
goto v___jp_1508_;
}
}
else
{
lean_object* v___x_1535_; 
lean_del_object(v___x_1526_);
v___x_1535_ = lean_box(3);
lean_inc(v_pos_1524_);
v_it_1509_ = v___x_1535_;
v_startPos_1510_ = v_pos_1524_;
v_endPos_1511_ = v_pos_1524_;
goto v___jp_1508_;
}
}
}
case 1:
{
lean_object* v_pos_1537_; lean_object* v___x_1539_; uint8_t v_isShared_1540_; uint8_t v_isSharedCheck_1545_; 
v_pos_1537_ = lean_ctor_get(v_searcher_1498_, 0);
v_isSharedCheck_1545_ = !lean_is_exclusive(v_searcher_1498_);
if (v_isSharedCheck_1545_ == 0)
{
v___x_1539_ = v_searcher_1498_;
v_isShared_1540_ = v_isSharedCheck_1545_;
goto v_resetjp_1538_;
}
else
{
lean_inc(v_pos_1537_);
lean_dec(v_searcher_1498_);
v___x_1539_ = lean_box(0);
v_isShared_1540_ = v_isSharedCheck_1545_;
goto v_resetjp_1538_;
}
v_resetjp_1538_:
{
lean_object* v___x_1541_; lean_object* v___x_1543_; 
v___x_1541_ = lean_string_utf8_next_fast(v___x_1483_, v_pos_1537_);
lean_dec(v_pos_1537_);
if (v_isShared_1540_ == 0)
{
lean_ctor_set_tag(v___x_1539_, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1541_);
v___x_1543_ = v___x_1539_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v___x_1541_);
v___x_1543_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
v_it_1503_ = v___x_1543_;
goto v___jp_1502_;
}
}
}
case 2:
{
lean_object* v_needle_1546_; lean_object* v_table_1547_; lean_object* v_stackPos_1548_; lean_object* v_needlePos_1549_; lean_object* v___x_1551_; uint8_t v_isShared_1552_; uint8_t v_isSharedCheck_1601_; 
v_needle_1546_ = lean_ctor_get(v_searcher_1498_, 0);
v_table_1547_ = lean_ctor_get(v_searcher_1498_, 1);
v_stackPos_1548_ = lean_ctor_get(v_searcher_1498_, 2);
v_needlePos_1549_ = lean_ctor_get(v_searcher_1498_, 3);
v_isSharedCheck_1601_ = !lean_is_exclusive(v_searcher_1498_);
if (v_isSharedCheck_1601_ == 0)
{
v___x_1551_ = v_searcher_1498_;
v_isShared_1552_ = v_isSharedCheck_1601_;
goto v_resetjp_1550_;
}
else
{
lean_inc(v_needlePos_1549_);
lean_inc(v_stackPos_1548_);
lean_inc(v_table_1547_);
lean_inc(v_needle_1546_);
lean_dec(v_searcher_1498_);
v___x_1551_ = lean_box(0);
v_isShared_1552_ = v_isSharedCheck_1601_;
goto v_resetjp_1550_;
}
v_resetjp_1550_:
{
lean_object* v_str_1553_; lean_object* v_startInclusive_1554_; lean_object* v_endExclusive_1555_; lean_object* v_basePos_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; uint8_t v___x_1559_; 
v_str_1553_ = lean_ctor_get(v_needle_1546_, 0);
v_startInclusive_1554_ = lean_ctor_get(v_needle_1546_, 1);
v_endExclusive_1555_ = lean_ctor_get(v_needle_1546_, 2);
v_basePos_1556_ = lean_nat_sub(v_stackPos_1548_, v_needlePos_1549_);
v___x_1557_ = lean_nat_sub(v_endExclusive_1555_, v_startInclusive_1554_);
v___x_1558_ = lean_nat_add(v_basePos_1556_, v___x_1557_);
v___x_1559_ = lean_nat_dec_le(v___x_1558_, v___x_1485_);
lean_dec(v___x_1558_);
if (v___x_1559_ == 0)
{
uint8_t v___x_1560_; 
lean_dec(v___x_1557_);
lean_del_object(v___x_1551_);
lean_dec(v_needlePos_1549_);
lean_dec(v_stackPos_1548_);
lean_dec_ref(v_table_1547_);
lean_dec_ref(v_needle_1546_);
v___x_1560_ = lean_nat_dec_lt(v_basePos_1556_, v___x_1485_);
lean_dec(v_basePos_1556_);
if (v___x_1560_ == 0)
{
lean_del_object(v___x_1500_);
goto v___jp_1522_;
}
else
{
lean_object* v___x_1561_; 
v___x_1561_ = lean_box(3);
v_it_1503_ = v___x_1561_;
goto v___jp_1502_;
}
}
else
{
uint8_t v_stackByte_1562_; lean_object* v___x_1563_; uint8_t v_patByte_1564_; uint8_t v___x_1565_; 
lean_dec(v_basePos_1556_);
lean_inc(v_stackPos_1548_);
v_stackByte_1562_ = lean_string_get_byte_fast(v___x_1483_, v_stackPos_1548_);
v___x_1563_ = lean_nat_add(v_startInclusive_1554_, v_needlePos_1549_);
v_patByte_1564_ = lean_string_get_byte_fast(v_str_1553_, v___x_1563_);
v___x_1565_ = lean_uint8_dec_eq(v_stackByte_1562_, v_patByte_1564_);
if (v___x_1565_ == 0)
{
lean_object* v___x_1566_; uint8_t v_decide_1567_; 
lean_dec(v___x_1557_);
v___x_1566_ = lean_unsigned_to_nat(0u);
v_decide_1567_ = lean_nat_dec_eq(v_needlePos_1549_, v___x_1566_);
if (v_decide_1567_ == 0)
{
lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v_newNeedlePos_1570_; uint8_t v___x_1571_; 
v___x_1568_ = lean_unsigned_to_nat(1u);
v___x_1569_ = lean_nat_sub(v_needlePos_1549_, v___x_1568_);
lean_dec(v_needlePos_1549_);
v_newNeedlePos_1570_ = lean_array_fget_borrowed(v_table_1547_, v___x_1569_);
lean_dec(v___x_1569_);
v___x_1571_ = lean_nat_dec_eq(v_newNeedlePos_1570_, v___x_1566_);
if (v___x_1571_ == 0)
{
lean_object* v___x_1573_; 
lean_inc(v_newNeedlePos_1570_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 3, v_newNeedlePos_1570_);
v___x_1573_ = v___x_1551_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v_needle_1546_);
lean_ctor_set(v_reuseFailAlloc_1574_, 1, v_table_1547_);
lean_ctor_set(v_reuseFailAlloc_1574_, 2, v_stackPos_1548_);
lean_ctor_set(v_reuseFailAlloc_1574_, 3, v_newNeedlePos_1570_);
v___x_1573_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
v_it_1503_ = v___x_1573_;
goto v___jp_1502_;
}
}
else
{
lean_object* v_nextStackPos_1575_; lean_object* v___x_1577_; 
v_nextStackPos_1575_ = l_String_Slice_posGE___redArg(v___x_1484_, v_stackPos_1548_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 3, v___x_1566_);
lean_ctor_set(v___x_1551_, 2, v_nextStackPos_1575_);
v___x_1577_ = v___x_1551_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_needle_1546_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v_table_1547_);
lean_ctor_set(v_reuseFailAlloc_1578_, 2, v_nextStackPos_1575_);
lean_ctor_set(v_reuseFailAlloc_1578_, 3, v___x_1566_);
v___x_1577_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
v_it_1503_ = v___x_1577_;
goto v___jp_1502_;
}
}
}
else
{
lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v_nextStackPos_1581_; lean_object* v___x_1583_; 
lean_dec(v_needlePos_1549_);
v___x_1579_ = lean_unsigned_to_nat(1u);
v___x_1580_ = lean_nat_add(v_stackPos_1548_, v___x_1579_);
lean_dec(v_stackPos_1548_);
v_nextStackPos_1581_ = l_String_Slice_posGE___redArg(v___x_1484_, v___x_1580_);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 3, v___x_1566_);
lean_ctor_set(v___x_1551_, 2, v_nextStackPos_1581_);
v___x_1583_ = v___x_1551_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_needle_1546_);
lean_ctor_set(v_reuseFailAlloc_1584_, 1, v_table_1547_);
lean_ctor_set(v_reuseFailAlloc_1584_, 2, v_nextStackPos_1581_);
lean_ctor_set(v_reuseFailAlloc_1584_, 3, v___x_1566_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
v_it_1503_ = v___x_1583_;
goto v___jp_1502_;
}
}
}
else
{
lean_object* v___x_1585_; lean_object* v_nextStackPos_1586_; lean_object* v_nextNeedlePos_1587_; uint8_t v_decide_1588_; 
lean_del_object(v___x_1500_);
v___x_1585_ = lean_unsigned_to_nat(1u);
v_nextStackPos_1586_ = lean_nat_add(v_stackPos_1548_, v___x_1585_);
lean_dec(v_stackPos_1548_);
v_nextNeedlePos_1587_ = lean_nat_add(v_needlePos_1549_, v___x_1585_);
lean_dec(v_needlePos_1549_);
v_decide_1588_ = lean_nat_dec_eq(v_nextNeedlePos_1587_, v___x_1557_);
lean_dec(v___x_1557_);
if (v_decide_1588_ == 0)
{
lean_object* v___x_1590_; 
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 3, v_nextNeedlePos_1587_);
lean_ctor_set(v___x_1551_, 2, v_nextStackPos_1586_);
v___x_1590_ = v___x_1551_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v_needle_1546_);
lean_ctor_set(v_reuseFailAlloc_1593_, 1, v_table_1547_);
lean_ctor_set(v_reuseFailAlloc_1593_, 2, v_nextStackPos_1586_);
lean_ctor_set(v_reuseFailAlloc_1593_, 3, v_nextNeedlePos_1587_);
v___x_1590_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
lean_object* v___x_1591_; 
v___x_1591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1591_, 0, v_currPos_1497_);
lean_ctor_set(v___x_1591_, 1, v___x_1590_);
v_a_1486_ = v___x_1591_;
goto _start;
}
}
else
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1599_; 
v___x_1594_ = lean_nat_sub(v_nextStackPos_1586_, v_nextNeedlePos_1587_);
lean_dec(v_nextNeedlePos_1587_);
v___x_1595_ = l_String_Slice_pos_x21(v___x_1484_, v___x_1594_);
lean_dec(v___x_1594_);
v___x_1596_ = l_String_Slice_pos_x21(v___x_1484_, v_nextStackPos_1586_);
v___x_1597_ = lean_unsigned_to_nat(0u);
if (v_isShared_1552_ == 0)
{
lean_ctor_set(v___x_1551_, 3, v___x_1597_);
lean_ctor_set(v___x_1551_, 2, v_nextStackPos_1586_);
v___x_1599_ = v___x_1551_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v_needle_1546_);
lean_ctor_set(v_reuseFailAlloc_1600_, 1, v_table_1547_);
lean_ctor_set(v_reuseFailAlloc_1600_, 2, v_nextStackPos_1586_);
lean_ctor_set(v_reuseFailAlloc_1600_, 3, v___x_1597_);
v___x_1599_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
v_it_1509_ = v___x_1599_;
v_startPos_1510_ = v___x_1595_;
v_endPos_1511_ = v___x_1596_;
goto v___jp_1508_;
}
}
}
}
}
}
case 3:
{
lean_del_object(v___x_1500_);
goto v___jp_1522_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1502_:
{
lean_object* v___x_1505_; 
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 1, v_it_1503_);
v___x_1505_ = v___x_1500_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v_currPos_1497_);
lean_ctor_set(v_reuseFailAlloc_1507_, 1, v_it_1503_);
v___x_1505_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
v_a_1486_ = v___x_1505_;
goto _start;
}
}
v___jp_1508_:
{
lean_object* v_slice_1512_; lean_object* v_startInclusive_1513_; lean_object* v_endExclusive_1514_; lean_object* v___x_1516_; uint8_t v_isShared_1517_; uint8_t v_isSharedCheck_1521_; 
v_slice_1512_ = l_String_Slice_subslice_x21(v___x_1484_, v_currPos_1497_, v_startPos_1510_);
v_startInclusive_1513_ = lean_ctor_get(v_slice_1512_, 0);
v_endExclusive_1514_ = lean_ctor_get(v_slice_1512_, 1);
v_isSharedCheck_1521_ = !lean_is_exclusive(v_slice_1512_);
if (v_isSharedCheck_1521_ == 0)
{
v___x_1516_ = v_slice_1512_;
v_isShared_1517_ = v_isSharedCheck_1521_;
goto v_resetjp_1515_;
}
else
{
lean_inc(v_endExclusive_1514_);
lean_inc(v_startInclusive_1513_);
lean_dec(v_slice_1512_);
v___x_1516_ = lean_box(0);
v_isShared_1517_ = v_isSharedCheck_1521_;
goto v_resetjp_1515_;
}
v_resetjp_1515_:
{
lean_object* v_nextIt_1519_; 
if (v_isShared_1517_ == 0)
{
lean_ctor_set(v___x_1516_, 1, v_it_1509_);
lean_ctor_set(v___x_1516_, 0, v_endPos_1511_);
v_nextIt_1519_ = v___x_1516_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v_endPos_1511_);
lean_ctor_set(v_reuseFailAlloc_1520_, 1, v_it_1509_);
v_nextIt_1519_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
v_it_1489_ = v_nextIt_1519_;
v_startInclusive_1490_ = v_startInclusive_1513_;
v_endExclusive_1491_ = v_endExclusive_1514_;
goto v___jp_1488_;
}
}
}
v___jp_1522_:
{
lean_object* v___x_1523_; 
v___x_1523_ = lean_box(1);
lean_inc(v___x_1485_);
v_it_1489_ = v___x_1523_;
v_startInclusive_1490_ = v_currPos_1497_;
v_endExclusive_1491_ = v___x_1485_;
goto v___jp_1488_;
}
}
}
else
{
lean_dec(v___x_1485_);
lean_dec_ref(v___x_1483_);
return v_b_1487_;
}
v___jp_1488_:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; 
lean_inc_ref(v___x_1483_);
v___x_1492_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1492_, 0, v___x_1483_);
lean_ctor_set(v___x_1492_, 1, v_startInclusive_1490_);
lean_ctor_set(v___x_1492_, 2, v_endExclusive_1491_);
v___x_1493_ = l_String_Slice_toString(v___x_1492_);
lean_dec_ref_known(v___x_1492_, 3);
v___x_1494_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_1493_);
v___x_1495_ = lean_array_push(v_b_1487_, v___x_1494_);
v_a_1486_ = v_it_1489_;
v_b_1487_ = v___x_1495_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg___boxed(lean_object* v___x_1603_, lean_object* v___x_1604_, lean_object* v___x_1605_, lean_object* v_a_1606_, lean_object* v_b_1607_){
_start:
{
lean_object* v_res_1608_; 
v_res_1608_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1603_, v___x_1604_, v___x_1605_, v_a_1606_, v_b_1607_);
lean_dec_ref(v___x_1604_);
return v_res_1608_;
}
}
static lean_object* _init_l_Lean_Fmt_fmtRawAsInSource___closed__3(void){
_start:
{
lean_object* v___x_1613_; 
v___x_1613_ = l_Lean_Fmt_Doc_hardNl___redArg();
return v___x_1613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawAsInSource(uint8_t v_isFallback_1615_, lean_object* v_stx_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_){
_start:
{
uint8_t v___x_1619_; lean_object* v___x_1620_; 
v___x_1619_ = 0;
v___x_1620_ = l_Lean_Syntax_getPos_x3f(v_stx_1616_, v___x_1619_);
if (lean_obj_tag(v___x_1620_) == 1)
{
lean_object* v_val_1621_; lean_object* v___x_1622_; 
v_val_1621_ = lean_ctor_get(v___x_1620_, 0);
lean_inc(v_val_1621_);
lean_dec_ref_known(v___x_1620_, 1);
v___x_1622_ = l_Lean_Syntax_getTailPos_x3f(v_stx_1616_, v___x_1619_);
if (lean_obj_tag(v___x_1622_) == 1)
{
lean_object* v_text_1623_; lean_object* v_val_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1674_; 
v_text_1623_ = lean_ctor_get(v_a_1617_, 1);
v_val_1624_ = lean_ctor_get(v___x_1622_, 0);
v_isSharedCheck_1674_ = !lean_is_exclusive(v___x_1622_);
if (v_isSharedCheck_1674_ == 0)
{
v___x_1626_ = v___x_1622_;
v_isShared_1627_ = v_isSharedCheck_1674_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_val_1624_);
lean_dec(v___x_1622_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1674_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v_source_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
v_source_1628_ = lean_ctor_get(v_text_1623_, 0);
v___x_1629_ = lean_unsigned_to_nat(0u);
v___x_1630_ = lean_string_utf8_byte_size(v_source_1628_);
lean_inc_ref(v_source_1628_);
v___x_1631_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1631_, 0, v_source_1628_);
lean_ctor_set(v___x_1631_, 1, v___x_1629_);
lean_ctor_set(v___x_1631_, 2, v___x_1630_);
v___x_1632_ = l_String_Slice_pos_x3f(v___x_1631_, v_val_1621_);
if (!lean_is_scalar(v___x_1632_))
{
lean_object* v_val_1640_; lean_object* v___x_1642_; uint8_t v_isShared_1643_; uint8_t v_isSharedCheck_1673_; 
lean_del_object(v___x_1626_);
v_val_1640_ = lean_ctor_get(v___x_1632_, 0);
v_isSharedCheck_1673_ = !lean_is_exclusive(v___x_1632_);
if (v_isSharedCheck_1673_ == 0)
{
v___x_1642_ = v___x_1632_;
v_isShared_1643_ = v_isSharedCheck_1673_;
goto v_resetjp_1641_;
}
else
{
lean_inc(v_val_1640_);
lean_dec(v___x_1632_);
v___x_1642_ = lean_box(0);
v_isShared_1643_ = v_isSharedCheck_1673_;
goto v_resetjp_1641_;
}
v_resetjp_1641_:
{
lean_object* v___x_1644_; 
v___x_1644_ = l_String_Slice_pos_x3f(v___x_1631_, v_val_1624_);
lean_dec_ref_known(v___x_1631_, 3);
if (!lean_is_scalar(v___x_1644_))
{
lean_object* v_val_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
lean_del_object(v___x_1642_);
v_val_1652_ = lean_ctor_get(v___x_1644_, 0);
lean_inc(v_val_1652_);
lean_dec_ref_known(v___x_1644_, 1);
v___x_1653_ = lean_string_utf8_extract_fast(v_source_1628_, v_val_1640_, v_val_1652_);
lean_dec(v_val_1652_);
lean_dec(v_val_1640_);
v___x_1654_ = lean_string_utf8_byte_size(v___x_1653_);
lean_inc_ref(v___x_1653_);
v___x_1655_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1653_);
lean_ctor_set(v___x_1655_, 1, v___x_1629_);
lean_ctor_set(v___x_1655_, 2, v___x_1654_);
v___x_1656_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_1657_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v___x_1658_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1653_, v___x_1655_, v___x_1654_, v___x_1656_, v___x_1657_);
lean_dec_ref_known(v___x_1655_, 3);
v___x_1659_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1660_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1659_, v___x_1658_);
v___x_1661_ = l_Lean_Fmt_Doc_unindented___override___redArg(v___x_1619_, v___x_1660_);
v___x_1662_ = l_Lean_Fmt_TaggedDoc_taggedNode___redArg(v___x_1661_, v_stx_1616_, v_a_1618_);
lean_dec(v_stx_1616_);
if (lean_ptr_tag(v___x_1662_) == 0)
{
if (v_isFallback_1615_ == 0)
{
return v___x_1662_;
}
else
{
lean_object* v_a_1663_; lean_object* v_a_1664_; lean_object* v___x_1666_; uint8_t v_isShared_1667_; uint8_t v_isSharedCheck_1672_; 
v_a_1663_ = lean_ctor_get(v___x_1662_, 0);
v_a_1664_ = lean_ctor_get(v___x_1662_, 1);
v_isSharedCheck_1672_ = !lean_is_exclusive(v___x_1662_);
if (v_isSharedCheck_1672_ == 0)
{
v___x_1666_ = v___x_1662_;
v_isShared_1667_ = v_isSharedCheck_1672_;
goto v_resetjp_1665_;
}
else
{
lean_inc(v_a_1664_);
lean_inc(v_a_1663_);
lean_dec(v___x_1662_);
v___x_1666_ = lean_box(0);
v_isShared_1667_ = v_isSharedCheck_1672_;
goto v_resetjp_1665_;
}
v_resetjp_1665_:
{
lean_object* v___x_1668_; lean_object* v___x_1670_; 
v___x_1668_ = l_Lean_Fmt_TaggedDoc_mkRawFallback(v_a_1663_);
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 0, v___x_1668_);
v___x_1670_ = v___x_1666_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1668_);
lean_ctor_set(v_reuseFailAlloc_1671_, 1, v_a_1664_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
}
else
{
return v___x_1662_;
}
}
else
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1649_; 
lean_dec(v_val_1640_);
v___x_1645_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__0));
v___x_1646_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__1));
v___x_1647_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1647_, 0, v_stx_1616_);
lean_ctor_set(v___x_1647_, 1, v___x_1645_);
lean_ctor_set(v___x_1647_, 2, v___x_1646_);
if (v_isShared_1643_ == 0)
{
lean_ctor_set_tag(v___x_1642_, 2);
lean_ctor_set(v___x_1642_, 0, v___x_1647_);
v___x_1649_ = v___x_1642_;
goto v_reusejp_1648_;
}
else
{
lean_object* v_reuseFailAlloc_1651_; 
v_reuseFailAlloc_1651_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1651_, 0, v___x_1647_);
v___x_1649_ = v_reuseFailAlloc_1651_;
goto v_reusejp_1648_;
}
v_reusejp_1648_:
{
lean_object* v___x_1650_; 
v___x_1650_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1649_);
lean_ctor_set(v___x_1650_, 1, v_a_1618_);
return v___x_1650_;
}
}
}
}
else
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1637_; 
lean_dec_ref_known(v___x_1631_, 3);
lean_dec(v_val_1624_);
v___x_1633_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__0));
v___x_1634_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__1));
v___x_1635_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1635_, 0, v_stx_1616_);
lean_ctor_set(v___x_1635_, 1, v___x_1633_);
lean_ctor_set(v___x_1635_, 2, v___x_1634_);
if (v_isShared_1627_ == 0)
{
lean_ctor_set_tag(v___x_1626_, 2);
lean_ctor_set(v___x_1626_, 0, v___x_1635_);
v___x_1637_ = v___x_1626_;
goto v_reusejp_1636_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v___x_1635_);
v___x_1637_ = v_reuseFailAlloc_1639_;
goto v_reusejp_1636_;
}
v_reusejp_1636_:
{
lean_object* v___x_1638_; 
v___x_1638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1638_, 0, v___x_1637_);
lean_ctor_set(v___x_1638_, 1, v_a_1618_);
return v___x_1638_;
}
}
}
}
else
{
lean_object* v___x_1675_; lean_object* v___x_1676_; 
lean_dec(v___x_1622_);
lean_dec(v_val_1621_);
v___x_1675_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_1676_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_1675_, v_stx_1616_, v_a_1618_);
lean_dec(v_stx_1616_);
return v___x_1676_;
}
}
else
{
lean_object* v___x_1677_; lean_object* v___x_1678_; 
lean_dec(v___x_1620_);
v___x_1677_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_1678_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_1677_, v_stx_1616_, v_a_1618_);
lean_dec(v_stx_1616_);
return v___x_1678_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRawAsInSource___boxed(lean_object* v_isFallback_1679_, lean_object* v_stx_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_){
_start:
{
uint8_t v_isFallback_boxed_1683_; lean_object* v_res_1684_; 
v_isFallback_boxed_1683_ = lean_unbox(v_isFallback_1679_);
v_res_1684_ = l_Lean_Fmt_fmtRawAsInSource(v_isFallback_boxed_1683_, v_stx_1680_, v_a_1681_, v_a_1682_);
lean_dec_ref(v_a_1681_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0(lean_object* v___x_1685_, lean_object* v___x_1686_, lean_object* v___x_1687_, lean_object* v_inst_1688_, lean_object* v_R_1689_, lean_object* v_a_1690_, lean_object* v_b_1691_){
_start:
{
lean_object* v___x_1692_; 
v___x_1692_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v___x_1685_, v___x_1686_, v___x_1687_, v_a_1690_, v_b_1691_);
return v___x_1692_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___boxed(lean_object* v___x_1693_, lean_object* v___x_1694_, lean_object* v___x_1695_, lean_object* v_inst_1696_, lean_object* v_R_1697_, lean_object* v_a_1698_, lean_object* v_b_1699_){
_start:
{
lean_object* v_res_1700_; 
v_res_1700_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0(v___x_1693_, v___x_1694_, v___x_1695_, v_inst_1696_, v_R_1697_, v_a_1698_, v_b_1699_);
lean_dec_ref(v___x_1694_);
return v_res_1700_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(lean_object* v_token_1701_){
_start:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v_lines_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; uint8_t v___x_1710_; 
v___x_1702_ = lean_unsigned_to_nat(0u);
v___x_1703_ = lean_string_utf8_byte_size(v_token_1701_);
lean_inc_ref(v_token_1701_);
v___x_1704_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1704_, 0, v_token_1701_);
lean_ctor_set(v___x_1704_, 1, v___x_1702_);
lean_ctor_set(v___x_1704_, 2, v___x_1703_);
v___x_1705_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___closed__0);
v___x_1706_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v_lines_1707_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_fmtRawAsInSource_spec__0___redArg(v_token_1701_, v___x_1704_, v___x_1703_, v___x_1705_, v___x_1706_);
lean_dec_ref_known(v___x_1704_, 3);
v___x_1708_ = lean_array_get_size(v_lines_1707_);
v___x_1709_ = lean_unsigned_to_nat(1u);
v___x_1710_ = lean_nat_dec_eq(v___x_1708_, v___x_1709_);
if (v___x_1710_ == 0)
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1711_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1712_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1711_, v_lines_1707_);
v___x_1713_ = l_Lean_Fmt_Doc_unindented___override___redArg(v___x_1710_, v___x_1712_);
return v___x_1713_;
}
else
{
lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1714_ = lean_box(0);
v___x_1715_ = lean_array_get(v___x_1714_, v_lines_1707_, v___x_1702_);
lean_dec_ref(v_lines_1707_);
return v___x_1715_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(size_t v_sz_1716_, size_t v_i_1717_, lean_object* v_bs_1718_){
_start:
{
uint8_t v___x_1719_; 
v___x_1719_ = lean_usize_dec_lt(v_i_1717_, v_sz_1716_);
if (v___x_1719_ == 0)
{
return v_bs_1718_;
}
else
{
lean_object* v_v_1720_; lean_object* v___x_1721_; lean_object* v_bs_x27_1722_; lean_object* v___x_1723_; size_t v___x_1724_; size_t v___x_1725_; lean_object* v___x_1726_; 
v_v_1720_ = lean_array_uget(v_bs_1718_, v_i_1717_);
v___x_1721_ = lean_unsigned_to_nat(0u);
v_bs_x27_1722_ = lean_array_uset(v_bs_1718_, v_i_1717_, v___x_1721_);
v___x_1723_ = l_Lean_Fmt_Doc_text___override___redArg(v_v_1720_);
v___x_1724_ = ((size_t)1ULL);
v___x_1725_ = lean_usize_add(v_i_1717_, v___x_1724_);
v___x_1726_ = lean_array_uset(v_bs_x27_1722_, v_i_1717_, v___x_1723_);
v_i_1717_ = v___x_1725_;
v_bs_1718_ = v___x_1726_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2___boxed(lean_object* v_sz_1728_, lean_object* v_i_1729_, lean_object* v_bs_1730_){
_start:
{
size_t v_sz_boxed_1731_; size_t v_i_boxed_1732_; lean_object* v_res_1733_; 
v_sz_boxed_1731_ = lean_unbox_usize(v_sz_1728_);
lean_dec(v_sz_1728_);
v_i_boxed_1732_ = lean_unbox_usize(v_i_1729_);
lean_dec(v_i_1729_);
v_res_1733_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_boxed_1731_, v_i_boxed_1732_, v_bs_1730_);
return v_res_1733_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(lean_object* v_ctx_1734_, size_t v_sz_1735_, size_t v_i_1736_, lean_object* v_bs_1737_){
_start:
{
uint8_t v___x_1738_; 
v___x_1738_ = lean_usize_dec_lt(v_i_1736_, v_sz_1735_);
if (v___x_1738_ == 0)
{
lean_dec_ref(v_ctx_1734_);
return v_bs_1737_;
}
else
{
lean_object* v_v_1739_; lean_object* v_str_1740_; lean_object* v_startPos_1741_; lean_object* v_stopPos_1742_; lean_object* v_anchorColumnPos_1743_; lean_object* v___x_1744_; lean_object* v_bs_x27_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; size_t v___x_1748_; size_t v___x_1749_; lean_object* v___x_1750_; 
v_v_1739_ = lean_array_uget_borrowed(v_bs_1737_, v_i_1736_);
v_str_1740_ = lean_ctor_get(v_v_1739_, 0);
lean_inc_ref(v_str_1740_);
v_startPos_1741_ = lean_ctor_get(v_v_1739_, 1);
lean_inc(v_startPos_1741_);
v_stopPos_1742_ = lean_ctor_get(v_v_1739_, 2);
lean_inc(v_stopPos_1742_);
v_anchorColumnPos_1743_ = lean_ctor_get(v_ctx_1734_, 0);
v___x_1744_ = lean_unsigned_to_nat(0u);
v_bs_x27_1745_ = lean_array_uset(v_bs_1737_, v_i_1736_, v___x_1744_);
v___x_1746_ = lean_string_utf8_extract(v_str_1740_, v_startPos_1741_, v_stopPos_1742_);
lean_dec(v_stopPos_1742_);
lean_dec(v_startPos_1741_);
lean_dec_ref(v_str_1740_);
lean_inc(v_anchorColumnPos_1743_);
v___x_1747_ = l___private_Lean_Fmt_FmtM_Basic_0__String_deindent(v___x_1746_, v_anchorColumnPos_1743_);
v___x_1748_ = ((size_t)1ULL);
v___x_1749_ = lean_usize_add(v_i_1736_, v___x_1748_);
v___x_1750_ = lean_array_uset(v_bs_x27_1745_, v_i_1736_, v___x_1747_);
v_i_1736_ = v___x_1749_;
v_bs_1737_ = v___x_1750_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1___boxed(lean_object* v_ctx_1752_, lean_object* v_sz_1753_, lean_object* v_i_1754_, lean_object* v_bs_1755_){
_start:
{
size_t v_sz_boxed_1756_; size_t v_i_boxed_1757_; lean_object* v_res_1758_; 
v_sz_boxed_1756_ = lean_unbox_usize(v_sz_1753_);
lean_dec(v_sz_1753_);
v_i_boxed_1757_ = lean_unbox_usize(v_i_1754_);
lean_dec(v_i_1754_);
v_res_1758_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1752_, v_sz_boxed_1756_, v_i_boxed_1757_, v_bs_1755_);
return v_res_1758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(lean_object* v_a_1759_, lean_object* v_b_1760_){
_start:
{
lean_object* v_array_1761_; lean_object* v_start_1762_; lean_object* v_stop_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1776_; 
v_array_1761_ = lean_ctor_get(v_a_1759_, 0);
v_start_1762_ = lean_ctor_get(v_a_1759_, 1);
v_stop_1763_ = lean_ctor_get(v_a_1759_, 2);
v_isSharedCheck_1776_ = !lean_is_exclusive(v_a_1759_);
if (v_isSharedCheck_1776_ == 0)
{
v___x_1765_ = v_a_1759_;
v_isShared_1766_ = v_isSharedCheck_1776_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_stop_1763_);
lean_inc(v_start_1762_);
lean_inc(v_array_1761_);
lean_dec(v_a_1759_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1776_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
uint8_t v___x_1767_; 
v___x_1767_ = lean_nat_dec_lt(v_start_1762_, v_stop_1763_);
if (v___x_1767_ == 0)
{
lean_del_object(v___x_1765_);
lean_dec(v_stop_1763_);
lean_dec(v_start_1762_);
lean_dec_ref(v_array_1761_);
return v_b_1760_;
}
else
{
lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1771_; 
v___x_1768_ = lean_unsigned_to_nat(1u);
v___x_1769_ = lean_nat_add(v_start_1762_, v___x_1768_);
lean_inc_ref(v_array_1761_);
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 1, v___x_1769_);
v___x_1771_ = v___x_1765_;
goto v_reusejp_1770_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v_array_1761_);
lean_ctor_set(v_reuseFailAlloc_1775_, 1, v___x_1769_);
lean_ctor_set(v_reuseFailAlloc_1775_, 2, v_stop_1763_);
v___x_1771_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1770_;
}
v_reusejp_1770_:
{
lean_object* v___x_1772_; lean_object* v___x_1773_; 
v___x_1772_ = lean_array_fget(v_array_1761_, v_start_1762_);
lean_dec(v_start_1762_);
lean_dec_ref(v_array_1761_);
v___x_1773_ = lean_array_push(v_b_1760_, v___x_1772_);
v_a_1759_ = v___x_1771_;
v_b_1760_ = v___x_1773_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg(lean_object* v_ctx_1781_, lean_object* v_trailing_1782_, lean_object* v_a_1783_){
_start:
{
lean_object* v_lastTokenTailPos_1784_; lean_object* v_startPos_1785_; uint8_t v___x_1786_; 
v_lastTokenTailPos_1784_ = lean_ctor_get(v_ctx_1781_, 2);
v_startPos_1785_ = lean_ctor_get(v_trailing_1782_, 1);
v___x_1786_ = lean_nat_dec_le(v_lastTokenTailPos_1784_, v_startPos_1785_);
if (v___x_1786_ == 0)
{
lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v_lines_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v_str_1793_; lean_object* v_startPos_1794_; lean_object* v_stopPos_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; size_t v_sz_1804_; size_t v___x_1805_; lean_object* v___x_1806_; lean_object* v_newLines_1807_; size_t v_sz_1808_; lean_object* v_formatted_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; 
v___x_1787_ = l_instInhabitedRaw__1;
v___x_1788_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
lean_inc_ref(v_trailing_1782_);
v___x_1789_ = l_Substring_Raw_splitOn(v_trailing_1782_, v___x_1788_);
v_lines_1790_ = lean_array_mk(v___x_1789_);
v___x_1791_ = lean_unsigned_to_nat(0u);
v___x_1792_ = lean_array_get_borrowed(v___x_1787_, v_lines_1790_, v___x_1791_);
v_str_1793_ = lean_ctor_get(v___x_1792_, 0);
v_startPos_1794_ = lean_ctor_get(v___x_1792_, 1);
v_stopPos_1795_ = lean_ctor_get(v___x_1792_, 2);
v___x_1796_ = lean_string_utf8_extract(v_str_1793_, v_startPos_1794_, v_stopPos_1795_);
v___x_1797_ = lean_unsigned_to_nat(1u);
v___x_1798_ = lean_mk_empty_array_with_capacity(v___x_1797_);
lean_inc_ref(v___x_1798_);
v___x_1799_ = lean_array_push(v___x_1798_, v___x_1796_);
v___x_1800_ = lean_array_get_size(v_lines_1790_);
v___x_1801_ = l_Array_toSubarray___redArg(v_lines_1790_, v___x_1797_, v___x_1800_);
v___x_1802_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__0));
v___x_1803_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(v___x_1801_, v___x_1802_);
v_sz_1804_ = lean_array_size(v___x_1803_);
v___x_1805_ = ((size_t)0ULL);
v___x_1806_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1781_, v_sz_1804_, v___x_1805_, v___x_1803_);
v_newLines_1807_ = l_Array_append___redArg(v___x_1799_, v___x_1806_);
lean_dec_ref(v___x_1806_);
v_sz_1808_ = lean_array_size(v_newLines_1807_);
v_formatted_1809_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_1808_, v___x_1805_, v_newLines_1807_);
v___x_1810_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1811_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1810_, v_formatted_1809_);
v___x_1812_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1811_);
v___x_1813_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(v_trailing_1782_);
lean_dec_ref(v_trailing_1782_);
v___x_1814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1813_);
v___x_1815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1815_, 0, v___x_1812_);
lean_ctor_set(v___x_1815_, 1, v___x_1814_);
v___x_1816_ = lean_array_push(v___x_1798_, v___x_1815_);
v___x_1817_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1817_, 0, v___x_1816_);
lean_ctor_set(v___x_1817_, 1, v_a_1783_);
return v___x_1817_;
}
else
{
lean_object* v___x_1818_; lean_object* v___x_1819_; 
lean_dec_ref(v_trailing_1782_);
lean_dec_ref(v_ctx_1781_);
v___x_1818_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1));
v___x_1819_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1818_);
lean_ctor_set(v___x_1819_, 1, v_a_1783_);
return v___x_1819_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing(lean_object* v_ctx_1820_, lean_object* v___trailingTk_1821_, lean_object* v_trailing_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_){
_start:
{
lean_object* v___x_1825_; 
v___x_1825_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg(v_ctx_1820_, v_trailing_1822_, v_a_1824_);
return v___x_1825_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___boxed(lean_object* v_ctx_1826_, lean_object* v___trailingTk_1827_, lean_object* v_trailing_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_){
_start:
{
lean_object* v_res_1831_; 
v_res_1831_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing(v_ctx_1826_, v___trailingTk_1827_, v_trailing_1828_, v_a_1829_, v_a_1830_);
lean_dec_ref(v_a_1829_);
lean_dec(v___trailingTk_1827_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0(lean_object* v_inst_1832_, lean_object* v_R_1833_, lean_object* v_a_1834_, lean_object* v_b_1835_){
_start:
{
lean_object* v___x_1836_; 
v___x_1836_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__0___redArg(v_a_1834_, v_b_1835_);
return v___x_1836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___redArg(lean_object* v_ctx_1837_, lean_object* v_leading_1838_, lean_object* v_a_1839_){
_start:
{
lean_object* v_stopPos_1840_; lean_object* v_firstTokenPos_1841_; uint8_t v___x_1842_; 
v_stopPos_1840_ = lean_ctor_get(v_leading_1838_, 2);
v_firstTokenPos_1841_ = lean_ctor_get(v_ctx_1837_, 1);
v___x_1842_ = lean_nat_dec_le(v_stopPos_1840_, v_firstTokenPos_1841_);
if (v___x_1842_ == 0)
{
lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v_lines_1845_; size_t v_sz_1846_; size_t v___x_1847_; lean_object* v_newLines_1848_; size_t v_sz_1849_; lean_object* v_formatted_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; 
v___x_1843_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__String_deindent_spec__0___redArg___closed__0));
lean_inc_ref(v_leading_1838_);
v___x_1844_ = l_Substring_Raw_splitOn(v_leading_1838_, v___x_1843_);
v_lines_1845_ = lean_array_mk(v___x_1844_);
v_sz_1846_ = lean_array_size(v_lines_1845_);
v___x_1847_ = ((size_t)0ULL);
v_newLines_1848_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__1(v_ctx_1837_, v_sz_1846_, v___x_1847_, v_lines_1845_);
v_sz_1849_ = lean_array_size(v_newLines_1848_);
v_formatted_1850_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing_spec__2(v_sz_1849_, v___x_1847_, v_newLines_1848_);
v___x_1851_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_1852_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_1851_, v_formatted_1850_);
v___x_1853_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1852_);
v___x_1854_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Syntax_Range_ofSubstring(v_leading_1838_);
lean_dec_ref(v_leading_1838_);
v___x_1855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1854_);
v___x_1856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1853_);
lean_ctor_set(v___x_1856_, 1, v___x_1855_);
v___x_1857_ = lean_unsigned_to_nat(1u);
v___x_1858_ = lean_mk_empty_array_with_capacity(v___x_1857_);
v___x_1859_ = lean_array_push(v___x_1858_, v___x_1856_);
v___x_1860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1860_, 0, v___x_1859_);
lean_ctor_set(v___x_1860_, 1, v_a_1839_);
return v___x_1860_;
}
else
{
lean_object* v___x_1861_; lean_object* v___x_1862_; 
lean_dec_ref(v_leading_1838_);
lean_dec_ref(v_ctx_1837_);
v___x_1861_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___redArg___closed__1));
v___x_1862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1862_, 0, v___x_1861_);
lean_ctor_set(v___x_1862_, 1, v_a_1839_);
return v___x_1862_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading(lean_object* v_ctx_1863_, lean_object* v___leadingTk_1864_, lean_object* v_leading_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_){
_start:
{
lean_object* v___x_1868_; 
v___x_1868_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___redArg(v_ctx_1863_, v_leading_1865_, v_a_1867_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___boxed(lean_object* v_ctx_1869_, lean_object* v___leadingTk_1870_, lean_object* v_leading_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_){
_start:
{
lean_object* v_res_1874_; 
v_res_1874_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading(v_ctx_1869_, v___leadingTk_1870_, v_leading_1871_, v_a_1872_, v_a_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v___leadingTk_1870_);
return v_res_1874_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(lean_object* v_stx_1875_, lean_object* v_token_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; 
lean_inc_ref(v_a_1877_);
v___x_1880_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtLeading___boxed), 5, 1);
lean_closure_set(v___x_1880_, 0, v_a_1877_);
lean_inc(v_stx_1875_);
v___x_1881_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_1875_, v___x_1880_, v_a_1878_, v_a_1879_);
if (lean_ptr_tag(v___x_1881_) == 0)
{
lean_object* v_a_1882_; lean_object* v_a_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; 
v_a_1882_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_a_1882_);
v_a_1883_ = lean_ctor_get(v___x_1881_, 1);
lean_inc(v_a_1883_);
lean_dec_ref_known(v___x_1881_, 2);
lean_inc_ref(v_a_1877_);
v___x_1884_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtTrailing___boxed), 5, 1);
lean_closure_set(v___x_1884_, 0, v_a_1877_);
lean_inc(v_stx_1875_);
v___x_1885_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_1875_, v___x_1884_, v_a_1878_, v_a_1883_);
if (lean_ptr_tag(v___x_1885_) == 0)
{
lean_object* v_a_1886_; lean_object* v_a_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; 
v_a_1886_ = lean_ctor_get(v___x_1885_, 0);
lean_inc(v_a_1886_);
v_a_1887_ = lean_ctor_get(v___x_1885_, 1);
lean_inc(v_a_1887_);
lean_dec_ref_known(v___x_1885_, 2);
v___x_1888_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_tokenDoc(v_token_1876_);
v___x_1889_ = l_Lean_Fmt_TaggedDoc_taggedText___redArg(v___x_1888_, v_stx_1875_, v_a_1887_);
lean_dec(v_stx_1875_);
if (lean_ptr_tag(v___x_1889_) == 0)
{
lean_object* v_a_1890_; lean_object* v_a_1891_; lean_object* v___x_1893_; uint8_t v_isShared_1894_; uint8_t v_isSharedCheck_1932_; 
v_a_1890_ = lean_ctor_get(v___x_1889_, 0);
v_a_1891_ = lean_ctor_get(v___x_1889_, 1);
v_isSharedCheck_1932_ = !lean_is_exclusive(v___x_1889_);
if (v_isSharedCheck_1932_ == 0)
{
v___x_1893_ = v___x_1889_;
v_isShared_1894_ = v_isSharedCheck_1932_;
goto v_resetjp_1892_;
}
else
{
lean_inc(v_a_1891_);
lean_inc(v_a_1890_);
lean_dec(v___x_1889_);
v___x_1893_ = lean_box(0);
v_isShared_1894_ = v_isSharedCheck_1932_;
goto v_resetjp_1892_;
}
v_resetjp_1892_:
{
lean_object* v___y_1896_; uint8_t v___x_1922_; 
v___x_1922_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1882_);
if (v___x_1922_ == 0)
{
uint8_t v___x_1923_; 
v___x_1923_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1890_);
if (v___x_1923_ == 0)
{
lean_object* v_doc_1924_; lean_object* v_doc_1925_; uint8_t v___x_1926_; 
v_doc_1924_ = lean_ctor_get(v_a_1882_, 0);
lean_inc(v_doc_1924_);
lean_dec(v_a_1882_);
v_doc_1925_ = lean_ctor_get(v_a_1890_, 0);
lean_inc(v_doc_1925_);
lean_dec(v_a_1890_);
v___x_1926_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1924_);
if (v___x_1926_ == 0)
{
uint8_t v___x_1927_; 
v___x_1927_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1925_);
if (v___x_1927_ == 0)
{
lean_object* v___x_1928_; lean_object* v___x_1929_; 
v___x_1928_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1924_, v_doc_1925_);
v___x_1929_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1928_);
v___y_1896_ = v___x_1929_;
goto v___jp_1895_;
}
else
{
lean_object* v___x_1930_; 
lean_dec(v_doc_1925_);
v___x_1930_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1924_);
v___y_1896_ = v___x_1930_;
goto v___jp_1895_;
}
}
else
{
lean_object* v___x_1931_; 
lean_dec(v_doc_1924_);
v___x_1931_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1925_);
v___y_1896_ = v___x_1931_;
goto v___jp_1895_;
}
}
else
{
lean_dec(v_a_1890_);
v___y_1896_ = v_a_1882_;
goto v___jp_1895_;
}
}
else
{
lean_dec(v_a_1882_);
v___y_1896_ = v_a_1890_;
goto v___jp_1895_;
}
v___jp_1895_:
{
uint8_t v___x_1897_; 
v___x_1897_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___y_1896_);
if (v___x_1897_ == 0)
{
uint8_t v___x_1898_; 
v___x_1898_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_1886_);
if (v___x_1898_ == 0)
{
lean_object* v_doc_1899_; lean_object* v_doc_1900_; uint8_t v___x_1901_; 
v_doc_1899_ = lean_ctor_get(v___y_1896_, 0);
lean_inc(v_doc_1899_);
lean_dec_ref(v___y_1896_);
v_doc_1900_ = lean_ctor_get(v_a_1886_, 0);
lean_inc(v_doc_1900_);
lean_dec(v_a_1886_);
v___x_1901_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1899_);
if (v___x_1901_ == 0)
{
uint8_t v___x_1902_; 
v___x_1902_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_1900_);
if (v___x_1902_ == 0)
{
lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1906_; 
v___x_1903_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_1899_, v_doc_1900_);
v___x_1904_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_1903_);
if (v_isShared_1894_ == 0)
{
lean_ctor_set(v___x_1893_, 0, v___x_1904_);
v___x_1906_ = v___x_1893_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v___x_1904_);
lean_ctor_set(v_reuseFailAlloc_1907_, 1, v_a_1891_);
v___x_1906_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
return v___x_1906_;
}
}
else
{
lean_object* v___x_1908_; lean_object* v___x_1910_; 
lean_dec(v_doc_1900_);
v___x_1908_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1899_);
if (v_isShared_1894_ == 0)
{
lean_ctor_set(v___x_1893_, 0, v___x_1908_);
v___x_1910_ = v___x_1893_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v___x_1908_);
lean_ctor_set(v_reuseFailAlloc_1911_, 1, v_a_1891_);
v___x_1910_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
return v___x_1910_;
}
}
}
else
{
lean_object* v___x_1912_; lean_object* v___x_1914_; 
lean_dec(v_doc_1899_);
v___x_1912_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_1900_);
if (v_isShared_1894_ == 0)
{
lean_ctor_set(v___x_1893_, 0, v___x_1912_);
v___x_1914_ = v___x_1893_;
goto v_reusejp_1913_;
}
else
{
lean_object* v_reuseFailAlloc_1915_; 
v_reuseFailAlloc_1915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1915_, 0, v___x_1912_);
lean_ctor_set(v_reuseFailAlloc_1915_, 1, v_a_1891_);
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
lean_object* v___x_1917_; 
lean_dec(v_a_1886_);
if (v_isShared_1894_ == 0)
{
lean_ctor_set(v___x_1893_, 0, v___y_1896_);
v___x_1917_ = v___x_1893_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v___y_1896_);
lean_ctor_set(v_reuseFailAlloc_1918_, 1, v_a_1891_);
v___x_1917_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
return v___x_1917_;
}
}
}
else
{
lean_object* v___x_1920_; 
lean_dec_ref(v___y_1896_);
if (v_isShared_1894_ == 0)
{
lean_ctor_set(v___x_1893_, 0, v_a_1886_);
v___x_1920_ = v___x_1893_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v_a_1886_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v_a_1891_);
v___x_1920_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
return v___x_1920_;
}
}
}
}
}
else
{
lean_dec(v_a_1886_);
lean_dec(v_a_1882_);
return v___x_1889_;
}
}
else
{
lean_dec(v_a_1882_);
lean_dec_ref(v_token_1876_);
lean_dec(v_stx_1875_);
return v___x_1885_;
}
}
else
{
lean_dec_ref(v_token_1876_);
lean_dec(v_stx_1875_);
return v___x_1881_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken___boxed(lean_object* v_stx_1933_, lean_object* v_token_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_){
_start:
{
lean_object* v_res_1938_; 
v_res_1938_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1933_, v_token_1934_, v_a_1935_, v_a_1936_, v_a_1937_);
lean_dec_ref(v_a_1936_);
lean_dec_ref(v_a_1935_);
return v_res_1938_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(lean_object* v_stx_1942_, uint8_t v_isRoot_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_){
_start:
{
switch(lean_obj_tag(v_stx_1942_))
{
case 0:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; 
v___x_1947_ = l_Lean_Fmt_TaggedDoc_failure;
v___x_1948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1948_, 0, v___x_1947_);
lean_ctor_set(v___x_1948_, 1, v_a_1946_);
return v___x_1948_;
}
case 1:
{
lean_object* v_kind_1949_; lean_object* v_args_1950_; lean_object* v___y_1952_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___x_1998_; uint8_t v___x_1999_; 
v_kind_1949_ = lean_ctor_get(v_stx_1942_, 1);
v_args_1950_ = lean_ctor_get(v_stx_1942_, 2);
v___x_1998_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_1999_ = lean_name_eq(v_kind_1949_, v___x_1998_);
if (v___x_1999_ == 0)
{
v___y_1952_ = v_a_1944_;
v___y_1953_ = v_a_1945_;
v___y_1954_ = v_a_1946_;
goto v___jp_1951_;
}
else
{
lean_object* v___x_2000_; lean_object* v___x_2001_; uint8_t v___x_2002_; 
v___x_2000_ = lean_unsigned_to_nat(0u);
v___x_2001_ = lean_array_get_size(v_args_1950_);
v___x_2002_ = lean_nat_dec_lt(v___x_2000_, v___x_2001_);
if (v___x_2002_ == 0)
{
v___y_1952_ = v_a_1944_;
v___y_1953_ = v_a_1945_;
v___y_1954_ = v_a_1946_;
goto v___jp_1951_;
}
else
{
lean_object* v___x_2003_; 
lean_inc_ref(v_args_1950_);
lean_dec_ref_known(v_stx_1942_, 3);
v___x_2003_ = lean_array_fget(v_args_1950_, v___x_2000_);
lean_dec_ref(v_args_1950_);
v_stx_1942_ = v___x_2003_;
goto _start;
}
}
v___jp_1951_:
{
size_t v_sz_1955_; size_t v___x_1956_; lean_object* v___x_1957_; 
v_sz_1955_ = lean_array_size(v_args_1950_);
v___x_1956_ = ((size_t)0ULL);
lean_inc_ref(v_args_1950_);
v___x_1957_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(v_sz_1955_, v___x_1956_, v_args_1950_, v___y_1952_, v___y_1953_, v___y_1954_);
if (lean_ptr_tag(v___x_1957_) == 0)
{
lean_object* v_a_1958_; lean_object* v_a_1959_; lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_1988_; 
v_a_1958_ = lean_ctor_get(v___x_1957_, 0);
v_a_1959_ = lean_ctor_get(v___x_1957_, 1);
v_isSharedCheck_1988_ = !lean_is_exclusive(v___x_1957_);
if (v_isSharedCheck_1988_ == 0)
{
v___x_1961_ = v___x_1957_;
v_isShared_1962_ = v_isSharedCheck_1988_;
goto v_resetjp_1960_;
}
else
{
lean_inc(v_a_1959_);
lean_inc(v_a_1958_);
lean_dec(v___x_1957_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_1988_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
lean_object* v___x_1963_; 
v___x_1963_ = l_Lean_Fmt_TaggedDoc_join(v_a_1958_);
if (v_isRoot_1943_ == 0)
{
lean_object* v_doc_1964_; lean_object* v_metaData_1965_; lean_object* v___x_1966_; 
lean_del_object(v___x_1961_);
v_doc_1964_ = lean_ctor_get(v___x_1963_, 0);
lean_inc(v_doc_1964_);
v_metaData_1965_ = lean_ctor_get(v___x_1963_, 1);
lean_inc(v_metaData_1965_);
lean_dec_ref(v___x_1963_);
v___x_1966_ = l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(v_doc_1964_, v_stx_1942_, v_a_1959_);
lean_dec_ref_known(v_stx_1942_, 3);
if (lean_ptr_tag(v___x_1966_) == 0)
{
lean_object* v_a_1967_; lean_object* v_a_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1984_; 
v_a_1967_ = lean_ctor_get(v___x_1966_, 0);
v_a_1968_ = lean_ctor_get(v___x_1966_, 1);
v_isSharedCheck_1984_ = !lean_is_exclusive(v___x_1966_);
if (v_isSharedCheck_1984_ == 0)
{
v___x_1970_ = v___x_1966_;
v_isShared_1971_ = v_isSharedCheck_1984_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_a_1968_);
lean_inc(v_a_1967_);
lean_dec(v___x_1966_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1984_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v_doc_1972_; lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_1982_; 
v_doc_1972_ = lean_ctor_get(v_a_1967_, 0);
v_isSharedCheck_1982_ = !lean_is_exclusive(v_a_1967_);
if (v_isSharedCheck_1982_ == 0)
{
lean_object* v_unused_1983_; 
v_unused_1983_ = lean_ctor_get(v_a_1967_, 1);
lean_dec(v_unused_1983_);
v___x_1974_ = v_a_1967_;
v_isShared_1975_ = v_isSharedCheck_1982_;
goto v_resetjp_1973_;
}
else
{
lean_inc(v_doc_1972_);
lean_dec(v_a_1967_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_1982_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
lean_object* v___x_1977_; 
if (v_isShared_1975_ == 0)
{
lean_ctor_set(v___x_1974_, 1, v_metaData_1965_);
v___x_1977_ = v___x_1974_;
goto v_reusejp_1976_;
}
else
{
lean_object* v_reuseFailAlloc_1981_; 
v_reuseFailAlloc_1981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1981_, 0, v_doc_1972_);
lean_ctor_set(v_reuseFailAlloc_1981_, 1, v_metaData_1965_);
v___x_1977_ = v_reuseFailAlloc_1981_;
goto v_reusejp_1976_;
}
v_reusejp_1976_:
{
lean_object* v___x_1979_; 
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 0, v___x_1977_);
v___x_1979_ = v___x_1970_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v___x_1977_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v_a_1968_);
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
else
{
lean_dec(v_metaData_1965_);
return v___x_1966_;
}
}
else
{
lean_object* v___x_1986_; 
lean_dec_ref_known(v_stx_1942_, 3);
if (v_isShared_1962_ == 0)
{
lean_ctor_set(v___x_1961_, 0, v___x_1963_);
v___x_1986_ = v___x_1961_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v___x_1963_);
lean_ctor_set(v_reuseFailAlloc_1987_, 1, v_a_1959_);
v___x_1986_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
return v___x_1986_;
}
}
}
}
else
{
lean_object* v_a_1989_; lean_object* v_a_1990_; lean_object* v___x_1992_; uint8_t v_isShared_1993_; uint8_t v_isSharedCheck_1997_; 
lean_dec_ref_known(v_stx_1942_, 3);
v_a_1989_ = lean_ctor_get(v___x_1957_, 0);
v_a_1990_ = lean_ctor_get(v___x_1957_, 1);
v_isSharedCheck_1997_ = !lean_is_exclusive(v___x_1957_);
if (v_isSharedCheck_1997_ == 0)
{
v___x_1992_ = v___x_1957_;
v_isShared_1993_ = v_isSharedCheck_1997_;
goto v_resetjp_1991_;
}
else
{
lean_inc(v_a_1990_);
lean_inc(v_a_1989_);
lean_dec(v___x_1957_);
v___x_1992_ = lean_box(0);
v_isShared_1993_ = v_isSharedCheck_1997_;
goto v_resetjp_1991_;
}
v_resetjp_1991_:
{
lean_object* v___x_1995_; 
if (v_isShared_1993_ == 0)
{
v___x_1995_ = v___x_1992_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1996_; 
v_reuseFailAlloc_1996_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1996_, 0, v_a_1989_);
lean_ctor_set(v_reuseFailAlloc_1996_, 1, v_a_1990_);
v___x_1995_ = v_reuseFailAlloc_1996_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
return v___x_1995_;
}
}
}
}
}
case 2:
{
lean_object* v_val_2005_; lean_object* v___x_2006_; 
v_val_2005_ = lean_ctor_get(v_stx_1942_, 1);
lean_inc_ref(v_val_2005_);
v___x_2006_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1942_, v_val_2005_, v_a_1944_, v_a_1945_, v_a_1946_);
return v___x_2006_;
}
case 3:
{
lean_object* v_rawVal_2007_; lean_object* v_str_2008_; lean_object* v_startPos_2009_; lean_object* v_stopPos_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; 
v_rawVal_2007_ = lean_ctor_get(v_stx_1942_, 1);
v_str_2008_ = lean_ctor_get(v_rawVal_2007_, 0);
v_startPos_2009_ = lean_ctor_get(v_rawVal_2007_, 1);
v_stopPos_2010_ = lean_ctor_get(v_rawVal_2007_, 2);
v___x_2011_ = lean_string_utf8_extract(v_str_2008_, v_startPos_2009_, v_stopPos_2010_);
v___x_2012_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_fmtToken(v_stx_1942_, v___x_2011_, v_a_1944_, v_a_1945_, v_a_1946_);
return v___x_2012_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(size_t v_sz_2013_, size_t v_i_2014_, lean_object* v_bs_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_){
_start:
{
uint8_t v___x_2019_; 
v___x_2019_ = lean_usize_dec_lt(v_i_2014_, v_sz_2013_);
if (v___x_2019_ == 0)
{
lean_object* v___x_2020_; 
v___x_2020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2020_, 0, v_bs_2015_);
lean_ctor_set(v___x_2020_, 1, v___y_2018_);
return v___x_2020_;
}
else
{
lean_object* v_v_2021_; uint8_t v___x_2022_; lean_object* v___x_2023_; 
v_v_2021_ = lean_array_uget_borrowed(v_bs_2015_, v_i_2014_);
v___x_2022_ = 0;
lean_inc(v_v_2021_);
v___x_2023_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_v_2021_, v___x_2022_, v___y_2016_, v___y_2017_, v___y_2018_);
if (lean_ptr_tag(v___x_2023_) == 0)
{
lean_object* v_a_2024_; lean_object* v_a_2025_; lean_object* v___x_2026_; lean_object* v_bs_x27_2027_; size_t v___x_2028_; size_t v___x_2029_; lean_object* v___x_2030_; 
v_a_2024_ = lean_ctor_get(v___x_2023_, 0);
lean_inc(v_a_2024_);
v_a_2025_ = lean_ctor_get(v___x_2023_, 1);
lean_inc(v_a_2025_);
lean_dec_ref_known(v___x_2023_, 2);
v___x_2026_ = lean_unsigned_to_nat(0u);
v_bs_x27_2027_ = lean_array_uset(v_bs_2015_, v_i_2014_, v___x_2026_);
v___x_2028_ = ((size_t)1ULL);
v___x_2029_ = lean_usize_add(v_i_2014_, v___x_2028_);
v___x_2030_ = lean_array_uset(v_bs_x27_2027_, v_i_2014_, v_a_2024_);
v_i_2014_ = v___x_2029_;
v_bs_2015_ = v___x_2030_;
v___y_2018_ = v_a_2025_;
goto _start;
}
else
{
lean_object* v_a_2032_; lean_object* v_a_2033_; lean_object* v___x_2035_; uint8_t v_isShared_2036_; uint8_t v_isSharedCheck_2040_; 
lean_dec_ref(v_bs_2015_);
v_a_2032_ = lean_ctor_get(v___x_2023_, 0);
v_a_2033_ = lean_ctor_get(v___x_2023_, 1);
v_isSharedCheck_2040_ = !lean_is_exclusive(v___x_2023_);
if (v_isSharedCheck_2040_ == 0)
{
v___x_2035_ = v___x_2023_;
v_isShared_2036_ = v_isSharedCheck_2040_;
goto v_resetjp_2034_;
}
else
{
lean_inc(v_a_2033_);
lean_inc(v_a_2032_);
lean_dec(v___x_2023_);
v___x_2035_ = lean_box(0);
v_isShared_2036_ = v_isSharedCheck_2040_;
goto v_resetjp_2034_;
}
v_resetjp_2034_:
{
lean_object* v___x_2038_; 
if (v_isShared_2036_ == 0)
{
v___x_2038_ = v___x_2035_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v_a_2032_);
lean_ctor_set(v_reuseFailAlloc_2039_, 1, v_a_2033_);
v___x_2038_ = v_reuseFailAlloc_2039_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
return v___x_2038_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0___boxed(lean_object* v_sz_2041_, lean_object* v_i_2042_, lean_object* v_bs_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_){
_start:
{
size_t v_sz_boxed_2047_; size_t v_i_boxed_2048_; lean_object* v_res_2049_; 
v_sz_boxed_2047_ = lean_unbox_usize(v_sz_2041_);
lean_dec(v_sz_2041_);
v_i_boxed_2048_ = lean_unbox_usize(v_i_2042_);
lean_dec(v_i_2042_);
v_res_2049_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go_spec__0(v_sz_boxed_2047_, v_i_boxed_2048_, v_bs_2043_, v___y_2044_, v___y_2045_, v___y_2046_);
lean_dec_ref(v___y_2045_);
lean_dec_ref(v___y_2044_);
return v_res_2049_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___boxed(lean_object* v_stx_2050_, lean_object* v_isRoot_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_){
_start:
{
uint8_t v_isRoot_boxed_2055_; lean_object* v_res_2056_; 
v_isRoot_boxed_2055_ = lean_unbox(v_isRoot_2051_);
v_res_2056_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_stx_2050_, v_isRoot_boxed_2055_, v_a_2052_, v_a_2053_, v_a_2054_);
lean_dec_ref(v_a_2053_);
lean_dec_ref(v_a_2052_);
return v_res_2056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(lean_object* v_stx_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_){
_start:
{
uint8_t v___x_2060_; lean_object* v___x_2061_; 
v___x_2060_ = 0;
v___x_2061_ = l_Lean_Syntax_getPos_x3f(v_stx_2057_, v___x_2060_);
if (lean_obj_tag(v___x_2061_) == 1)
{
lean_object* v_val_2062_; lean_object* v___x_2063_; 
v_val_2062_ = lean_ctor_get(v___x_2061_, 0);
lean_inc(v_val_2062_);
lean_dec_ref_known(v___x_2061_, 1);
v___x_2063_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2057_, v___x_2060_);
if (lean_obj_tag(v___x_2063_) == 1)
{
lean_object* v_val_2064_; lean_object* v___x_2065_; 
v_val_2064_ = lean_ctor_get(v___x_2063_, 0);
lean_inc(v_val_2064_);
lean_dec_ref_known(v___x_2063_, 1);
v___x_2065_ = l_Lean_Fmt_getLineInfos(v_val_2062_, v_val_2064_, v_a_2058_, v_a_2059_);
if (lean_ptr_tag(v___x_2065_) == 0)
{
lean_object* v_a_2066_; lean_object* v_a_2067_; lean_object* v___x_2069_; uint8_t v_isShared_2070_; uint8_t v_isSharedCheck_2078_; 
v_a_2066_ = lean_ctor_get(v___x_2065_, 0);
v_a_2067_ = lean_ctor_get(v___x_2065_, 1);
v_isSharedCheck_2078_ = !lean_is_exclusive(v___x_2065_);
if (v_isSharedCheck_2078_ == 0)
{
v___x_2069_ = v___x_2065_;
v_isShared_2070_ = v_isSharedCheck_2078_;
goto v_resetjp_2068_;
}
else
{
lean_inc(v_a_2067_);
lean_inc(v_a_2066_);
lean_dec(v___x_2065_);
v___x_2069_ = lean_box(0);
v_isShared_2070_ = v_isSharedCheck_2078_;
goto v_resetjp_2068_;
}
v_resetjp_2068_:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; uint8_t v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2076_; 
v___x_2071_ = lean_unsigned_to_nat(1u);
v___x_2072_ = lean_array_get_size(v_a_2066_);
lean_dec(v_a_2066_);
v___x_2073_ = lean_nat_dec_lt(v___x_2071_, v___x_2072_);
v___x_2074_ = lean_box(v___x_2073_);
if (v_isShared_2070_ == 0)
{
lean_ctor_set(v___x_2069_, 0, v___x_2074_);
v___x_2076_ = v___x_2069_;
goto v_reusejp_2075_;
}
else
{
lean_object* v_reuseFailAlloc_2077_; 
v_reuseFailAlloc_2077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2077_, 0, v___x_2074_);
lean_ctor_set(v_reuseFailAlloc_2077_, 1, v_a_2067_);
v___x_2076_ = v_reuseFailAlloc_2077_;
goto v_reusejp_2075_;
}
v_reusejp_2075_:
{
return v___x_2076_;
}
}
}
else
{
lean_object* v_a_2079_; lean_object* v_a_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2087_; 
v_a_2079_ = lean_ctor_get(v___x_2065_, 0);
v_a_2080_ = lean_ctor_get(v___x_2065_, 1);
v_isSharedCheck_2087_ = !lean_is_exclusive(v___x_2065_);
if (v_isSharedCheck_2087_ == 0)
{
v___x_2082_ = v___x_2065_;
v_isShared_2083_ = v_isSharedCheck_2087_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_a_2080_);
lean_inc(v_a_2079_);
lean_dec(v___x_2065_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2087_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2085_; 
if (v_isShared_2083_ == 0)
{
v___x_2085_ = v___x_2082_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2086_; 
v_reuseFailAlloc_2086_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2086_, 0, v_a_2079_);
lean_ctor_set(v_reuseFailAlloc_2086_, 1, v_a_2080_);
v___x_2085_ = v_reuseFailAlloc_2086_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
return v___x_2085_;
}
}
}
}
else
{
lean_object* v___x_2088_; lean_object* v___x_2089_; 
lean_dec(v___x_2063_);
lean_dec(v_val_2062_);
v___x_2088_ = lean_box(v___x_2060_);
v___x_2089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2089_, 0, v___x_2088_);
lean_ctor_set(v___x_2089_, 1, v_a_2059_);
return v___x_2089_;
}
}
else
{
lean_object* v___x_2090_; lean_object* v___x_2091_; 
lean_dec(v___x_2061_);
v___x_2090_ = lean_box(v___x_2060_);
v___x_2091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2091_, 0, v___x_2090_);
lean_ctor_set(v___x_2091_, 1, v_a_2059_);
return v___x_2091_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline___boxed(lean_object* v_stx_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_){
_start:
{
lean_object* v_res_2095_; 
v_res_2095_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(v_stx_2092_, v_a_2093_, v_a_2094_);
lean_dec_ref(v_a_2093_);
lean_dec(v_stx_2092_);
return v_res_2095_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_fmtRaw_spec__4(lean_object* v_msg_2096_){
_start:
{
lean_object* v___x_2097_; lean_object* v___x_2098_; 
v___x_2097_ = lean_unsigned_to_nat(0u);
v___x_2098_ = lean_panic_fn_borrowed(v___x_2097_, v_msg_2096_);
return v___x_2098_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(lean_object* v_x2_2099_, lean_object* v_as_2100_, size_t v_i_2101_, size_t v_stop_2102_){
_start:
{
uint8_t v___x_2103_; 
v___x_2103_ = lean_usize_dec_eq(v_i_2101_, v_stop_2102_);
if (v___x_2103_ == 0)
{
lean_object* v_startPos_2104_; lean_object* v___x_2105_; lean_object* v_start_2106_; uint8_t v___x_2107_; 
v_startPos_2104_ = lean_ctor_get(v_x2_2099_, 4);
v___x_2105_ = lean_array_uget_borrowed(v_as_2100_, v_i_2101_);
v_start_2106_ = lean_ctor_get(v___x_2105_, 0);
v___x_2107_ = lean_nat_dec_le(v_startPos_2104_, v_start_2106_);
if (v___x_2107_ == 0)
{
uint8_t v___x_2108_; 
v___x_2108_ = 1;
return v___x_2108_;
}
else
{
size_t v___x_2109_; size_t v___x_2110_; 
v___x_2109_ = ((size_t)1ULL);
v___x_2110_ = lean_usize_add(v_i_2101_, v___x_2109_);
v_i_2101_ = v___x_2110_;
goto _start;
}
}
else
{
uint8_t v___x_2112_; 
v___x_2112_ = 0;
return v___x_2112_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0___boxed(lean_object* v_x2_2113_, lean_object* v_as_2114_, lean_object* v_i_2115_, lean_object* v_stop_2116_){
_start:
{
size_t v_i_boxed_2117_; size_t v_stop_boxed_2118_; uint8_t v_res_2119_; lean_object* v_r_2120_; 
v_i_boxed_2117_ = lean_unbox_usize(v_i_2115_);
lean_dec(v_i_2115_);
v_stop_boxed_2118_ = lean_unbox_usize(v_stop_2116_);
lean_dec(v_stop_2116_);
v_res_2119_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(v_x2_2113_, v_as_2114_, v_i_boxed_2117_, v_stop_boxed_2118_);
lean_dec_ref(v_as_2114_);
lean_dec_ref(v_x2_2113_);
v_r_2120_ = lean_box(v_res_2119_);
return v_r_2120_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(lean_object* v_as_2121_, size_t v_i_2122_, size_t v_stop_2123_, lean_object* v_b_2124_){
_start:
{
lean_object* v___y_2126_; uint8_t v___x_2130_; 
v___x_2130_ = lean_usize_dec_eq(v_i_2122_, v_stop_2123_);
if (v___x_2130_ == 0)
{
lean_object* v___x_2131_; lean_object* v_length_2132_; lean_object* v_indentation_2133_; lean_object* v_tokenRanges_2134_; lean_object* v___x_2138_; lean_object* v___x_2139_; uint8_t v___x_2140_; 
v___x_2131_ = lean_array_uget_borrowed(v_as_2121_, v_i_2122_);
v_length_2132_ = lean_ctor_get(v___x_2131_, 0);
v_indentation_2133_ = lean_ctor_get(v___x_2131_, 1);
v_tokenRanges_2134_ = lean_ctor_get(v___x_2131_, 3);
v___x_2138_ = lean_unsigned_to_nat(0u);
v___x_2139_ = lean_array_get_size(v_tokenRanges_2134_);
v___x_2140_ = lean_nat_dec_lt(v___x_2138_, v___x_2139_);
if (v___x_2140_ == 0)
{
goto v___jp_2135_;
}
else
{
if (v___x_2140_ == 0)
{
goto v___jp_2135_;
}
else
{
size_t v___x_2141_; size_t v___x_2142_; uint8_t v___x_2143_; 
v___x_2141_ = ((size_t)0ULL);
v___x_2142_ = lean_usize_of_nat(v___x_2139_);
v___x_2143_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__0(v___x_2131_, v_tokenRanges_2134_, v___x_2141_, v___x_2142_);
if (v___x_2143_ == 0)
{
goto v___jp_2135_;
}
else
{
v___y_2126_ = v_b_2124_;
goto v___jp_2125_;
}
}
}
v___jp_2135_:
{
uint8_t v___x_2136_; 
v___x_2136_ = lean_nat_dec_lt(v_indentation_2133_, v_length_2132_);
if (v___x_2136_ == 0)
{
v___y_2126_ = v_b_2124_;
goto v___jp_2125_;
}
else
{
lean_object* v___x_2137_; 
lean_inc(v___x_2131_);
v___x_2137_ = lean_array_push(v_b_2124_, v___x_2131_);
v___y_2126_ = v___x_2137_;
goto v___jp_2125_;
}
}
}
else
{
return v_b_2124_;
}
v___jp_2125_:
{
size_t v___x_2127_; size_t v___x_2128_; 
v___x_2127_ = ((size_t)1ULL);
v___x_2128_ = lean_usize_add(v_i_2122_, v___x_2127_);
v_i_2122_ = v___x_2128_;
v_b_2124_ = v___y_2126_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5___boxed(lean_object* v_as_2144_, lean_object* v_i_2145_, lean_object* v_stop_2146_, lean_object* v_b_2147_){
_start:
{
size_t v_i_boxed_2148_; size_t v_stop_boxed_2149_; lean_object* v_res_2150_; 
v_i_boxed_2148_ = lean_unbox_usize(v_i_2145_);
lean_dec(v_i_2145_);
v_stop_boxed_2149_ = lean_unbox_usize(v_stop_2146_);
lean_dec(v_stop_2146_);
v_res_2150_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(v_as_2144_, v_i_boxed_2148_, v_stop_boxed_2149_, v_b_2147_);
lean_dec_ref(v_as_2144_);
return v_res_2150_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(lean_object* v___x_2151_, lean_object* v___x_2152_, lean_object* v___x_2153_, lean_object* v_as_2154_, size_t v_i_2155_, size_t v_stop_2156_){
_start:
{
uint8_t v___x_2157_; 
v___x_2157_ = lean_usize_dec_eq(v_i_2155_, v_stop_2156_);
if (v___x_2157_ == 0)
{
uint8_t v___x_2158_; uint8_t v___y_2160_; lean_object* v___x_2164_; uint8_t v___x_2165_; 
v___x_2158_ = 1;
v___x_2164_ = lean_array_uget_borrowed(v_as_2154_, v_i_2155_);
v___x_2165_ = lean_nat_dec_le(v___x_2151_, v___x_2164_);
if (v___x_2165_ == 0)
{
lean_object* v___x_2166_; uint8_t v___x_2167_; 
v___x_2166_ = lean_unsigned_to_nat(1u);
v___x_2167_ = lean_nat_dec_lt(v___x_2166_, v___x_2152_);
v___y_2160_ = v___x_2167_;
goto v___jp_2159_;
}
else
{
uint8_t v___x_2168_; 
v___x_2168_ = lean_nat_dec_le(v___x_2151_, v___x_2153_);
v___y_2160_ = v___x_2168_;
goto v___jp_2159_;
}
v___jp_2159_:
{
if (v___y_2160_ == 0)
{
size_t v___x_2161_; size_t v___x_2162_; 
v___x_2161_ = ((size_t)1ULL);
v___x_2162_ = lean_usize_add(v_i_2155_, v___x_2161_);
v_i_2155_ = v___x_2162_;
goto _start;
}
else
{
return v___x_2158_;
}
}
}
else
{
uint8_t v___x_2169_; 
v___x_2169_ = 0;
return v___x_2169_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2___boxed(lean_object* v___x_2170_, lean_object* v___x_2171_, lean_object* v___x_2172_, lean_object* v_as_2173_, lean_object* v_i_2174_, lean_object* v_stop_2175_){
_start:
{
size_t v_i_boxed_2176_; size_t v_stop_boxed_2177_; uint8_t v_res_2178_; lean_object* v_r_2179_; 
v_i_boxed_2176_ = lean_unbox_usize(v_i_2174_);
lean_dec(v_i_2174_);
v_stop_boxed_2177_ = lean_unbox_usize(v_stop_2175_);
lean_dec(v_stop_2175_);
v_res_2178_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(v___x_2170_, v___x_2171_, v___x_2172_, v_as_2173_, v_i_boxed_2176_, v_stop_boxed_2177_);
lean_dec_ref(v_as_2173_);
lean_dec(v___x_2172_);
lean_dec(v___x_2171_);
lean_dec(v___x_2170_);
v_r_2179_ = lean_box(v_res_2178_);
return v_r_2179_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(size_t v_sz_2180_, size_t v_i_2181_, lean_object* v_bs_2182_){
_start:
{
uint8_t v___x_2183_; 
v___x_2183_ = lean_usize_dec_lt(v_i_2181_, v_sz_2180_);
if (v___x_2183_ == 0)
{
return v_bs_2182_;
}
else
{
lean_object* v_v_2184_; lean_object* v_indentation_2185_; lean_object* v___x_2186_; lean_object* v_bs_x27_2187_; size_t v___x_2188_; size_t v___x_2189_; lean_object* v___x_2190_; 
v_v_2184_ = lean_array_uget_borrowed(v_bs_2182_, v_i_2181_);
v_indentation_2185_ = lean_ctor_get(v_v_2184_, 1);
lean_inc(v_indentation_2185_);
v___x_2186_ = lean_unsigned_to_nat(0u);
v_bs_x27_2187_ = lean_array_uset(v_bs_2182_, v_i_2181_, v___x_2186_);
v___x_2188_ = ((size_t)1ULL);
v___x_2189_ = lean_usize_add(v_i_2181_, v___x_2188_);
v___x_2190_ = lean_array_uset(v_bs_x27_2187_, v_i_2181_, v_indentation_2185_);
v_i_2181_ = v___x_2189_;
v_bs_2182_ = v___x_2190_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1___boxed(lean_object* v_sz_2192_, lean_object* v_i_2193_, lean_object* v_bs_2194_){
_start:
{
size_t v_sz_boxed_2195_; size_t v_i_boxed_2196_; lean_object* v_res_2197_; 
v_sz_boxed_2195_ = lean_unbox_usize(v_sz_2192_);
lean_dec(v_sz_2192_);
v_i_boxed_2196_ = lean_unbox_usize(v_i_2193_);
lean_dec(v_i_2193_);
v_res_2197_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(v_sz_boxed_2195_, v_i_boxed_2196_, v_bs_2194_);
return v_res_2197_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(lean_object* v_as_2198_, size_t v_i_2199_, size_t v_stop_2200_, lean_object* v_b_2201_){
_start:
{
lean_object* v___y_2203_; uint8_t v___x_2207_; 
v___x_2207_ = lean_usize_dec_eq(v_i_2199_, v_stop_2200_);
if (v___x_2207_ == 0)
{
lean_object* v___x_2208_; uint8_t v___x_2209_; 
v___x_2208_ = lean_array_uget_borrowed(v_as_2198_, v_i_2199_);
v___x_2209_ = lean_nat_dec_le(v_b_2201_, v___x_2208_);
if (v___x_2209_ == 0)
{
v___y_2203_ = v___x_2208_;
goto v___jp_2202_;
}
else
{
v___y_2203_ = v_b_2201_;
goto v___jp_2202_;
}
}
else
{
lean_inc(v_b_2201_);
return v_b_2201_;
}
v___jp_2202_:
{
size_t v___x_2204_; size_t v___x_2205_; 
v___x_2204_ = ((size_t)1ULL);
v___x_2205_ = lean_usize_add(v_i_2199_, v___x_2204_);
v_i_2199_ = v___x_2205_;
v_b_2201_ = v___y_2203_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5___boxed(lean_object* v_as_2210_, lean_object* v_i_2211_, lean_object* v_stop_2212_, lean_object* v_b_2213_){
_start:
{
size_t v_i_boxed_2214_; size_t v_stop_boxed_2215_; lean_object* v_res_2216_; 
v_i_boxed_2214_ = lean_unbox_usize(v_i_2211_);
lean_dec(v_i_2211_);
v_stop_boxed_2215_ = lean_unbox_usize(v_stop_2212_);
lean_dec(v_stop_2212_);
v_res_2216_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(v_as_2210_, v_i_boxed_2214_, v_stop_boxed_2215_, v_b_2213_);
lean_dec(v_b_2213_);
lean_dec_ref(v_as_2210_);
return v_res_2216_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(lean_object* v_arr_2217_){
_start:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; uint8_t v___x_2222_; 
v___x_2218_ = lean_unsigned_to_nat(0u);
v___x_2219_ = lean_array_fget_borrowed(v_arr_2217_, v___x_2218_);
v___x_2220_ = lean_unsigned_to_nat(1u);
v___x_2221_ = lean_array_get_size(v_arr_2217_);
v___x_2222_ = lean_nat_dec_lt(v___x_2220_, v___x_2221_);
if (v___x_2222_ == 0)
{
lean_inc(v___x_2219_);
return v___x_2219_;
}
else
{
size_t v___x_2223_; size_t v___x_2224_; lean_object* v___x_2225_; 
v___x_2223_ = ((size_t)1ULL);
v___x_2224_ = lean_usize_of_nat(v___x_2221_);
v___x_2225_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3_spec__5(v_arr_2217_, v___x_2223_, v___x_2224_, v___x_2219_);
return v___x_2225_;
}
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg___boxed(lean_object* v_arr_2226_){
_start:
{
lean_object* v_res_2227_; 
v_res_2227_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2226_);
lean_dec_ref(v_arr_2226_);
return v_res_2227_;
}
}
LEAN_EXPORT lean_object* l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(lean_object* v_arr_2228_){
_start:
{
lean_object* v___x_2229_; lean_object* v___x_2230_; uint8_t v___x_2231_; 
v___x_2229_ = lean_array_get_size(v_arr_2228_);
v___x_2230_ = lean_unsigned_to_nat(0u);
v___x_2231_ = lean_nat_dec_eq(v___x_2229_, v___x_2230_);
if (v___x_2231_ == 0)
{
lean_object* v___x_2232_; lean_object* v___x_2233_; 
v___x_2232_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2228_);
v___x_2233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2233_, 0, v___x_2232_);
return v___x_2233_;
}
else
{
lean_object* v___x_2234_; 
v___x_2234_ = lean_box(0);
return v___x_2234_;
}
}
}
LEAN_EXPORT lean_object* l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3___boxed(lean_object* v_arr_2235_){
_start:
{
lean_object* v_res_2236_; 
v_res_2236_ = l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(v_arr_2235_);
lean_dec_ref(v_arr_2235_);
return v_res_2236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRaw(uint8_t v_isFallback_2237_, lean_object* v_stx_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_){
_start:
{
lean_object* v_rawDoc_2242_; lean_object* v___y_2243_; uint8_t v___y_2248_; lean_object* v_rawDoc_2249_; lean_object* v___y_2250_; lean_object* v___y_2267_; uint8_t v___y_2268_; lean_object* v___y_2269_; lean_object* v___y_2272_; uint8_t v___y_2273_; lean_object* v___y_2274_; uint8_t v___x_2278_; lean_object* v___x_2279_; 
v___x_2278_ = 0;
v___x_2279_ = l_Lean_Syntax_getPos_x3f(v_stx_2238_, v___x_2278_);
if (lean_obj_tag(v___x_2279_) == 1)
{
lean_object* v_val_2280_; lean_object* v___x_2281_; 
v_val_2280_ = lean_ctor_get(v___x_2279_, 0);
lean_inc(v_val_2280_);
lean_dec_ref_known(v___x_2279_, 1);
v___x_2281_ = l_Lean_Syntax_getTailPos_x3f(v_stx_2238_, v___x_2278_);
if (lean_obj_tag(v___x_2281_) == 1)
{
lean_object* v_val_2282_; lean_object* v___x_2283_; 
v_val_2282_ = lean_ctor_get(v___x_2281_, 0);
lean_inc_n(v_val_2282_, 2);
lean_dec_ref_known(v___x_2281_, 1);
lean_inc(v_val_2280_);
v___x_2283_ = l_Lean_Fmt_getLineInfos(v_val_2280_, v_val_2282_, v_a_2239_, v_a_2240_);
if (lean_ptr_tag(v___x_2283_) == 0)
{
lean_object* v_a_2284_; lean_object* v_a_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v_indentation_2289_; lean_object* v_line_2290_; lean_object* v_startPos_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; size_t v___y_2296_; lean_object* v___y_2297_; lean_object* v___y_2298_; lean_object* v___y_2312_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; 
v_a_2284_ = lean_ctor_get(v___x_2283_, 0);
lean_inc_n(v_a_2284_, 2);
v_a_2285_ = lean_ctor_get(v___x_2283_, 1);
lean_inc(v_a_2285_);
lean_dec_ref_known(v___x_2283_, 2);
v___x_2286_ = l_Lean_Fmt_instInhabitedSyntaxLineInfo_default;
v___x_2287_ = lean_unsigned_to_nat(0u);
v___x_2288_ = lean_array_get_borrowed(v___x_2286_, v_a_2284_, v___x_2287_);
v_indentation_2289_ = lean_ctor_get(v___x_2288_, 1);
lean_inc(v_indentation_2289_);
v_line_2290_ = lean_ctor_get(v___x_2288_, 2);
v_startPos_2291_ = lean_ctor_get(v___x_2288_, 4);
v___x_2292_ = lean_nat_sub(v_val_2280_, v_startPos_2291_);
v___x_2293_ = l_String_Pos_Raw_offsetOfPosAux(v_line_2290_, v___x_2292_, v___x_2287_, v___x_2287_);
lean_dec(v___x_2292_);
v___x_2294_ = lean_unsigned_to_nat(1u);
v___x_2323_ = lean_array_get_size(v_a_2284_);
v___x_2324_ = l_Array_toSubarray___redArg(v_a_2284_, v___x_2294_, v___x_2323_);
v___x_2325_ = ((lean_object*)(l_Lean_Fmt_getLineInfos___closed__0));
v___x_2326_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Fmt_getLineInfos_spec__0___redArg(v___x_2324_, v___x_2325_);
v___x_2327_ = lean_array_get_size(v___x_2326_);
v___x_2328_ = lean_nat_dec_lt(v___x_2287_, v___x_2327_);
if (v___x_2328_ == 0)
{
lean_dec_ref(v___x_2326_);
v___y_2312_ = v___x_2325_;
goto v___jp_2311_;
}
else
{
size_t v___x_2329_; size_t v___x_2330_; lean_object* v___x_2331_; 
v___x_2329_ = ((size_t)0ULL);
v___x_2330_ = lean_usize_of_nat(v___x_2327_);
v___x_2331_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Fmt_fmtRaw_spec__5(v___x_2326_, v___x_2329_, v___x_2330_, v___x_2325_);
lean_dec_ref(v___x_2326_);
v___y_2312_ = v___x_2331_;
goto v___jp_2311_;
}
v___jp_2295_:
{
uint8_t v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; 
v___x_2299_ = 1;
v___x_2300_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2300_, 0, v___y_2298_);
lean_ctor_set(v___x_2300_, 1, v_val_2280_);
lean_ctor_set(v___x_2300_, 2, v_val_2282_);
lean_inc(v_stx_2238_);
v___x_2301_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go(v_stx_2238_, v___x_2299_, v___x_2300_, v_a_2239_, v_a_2285_);
lean_dec_ref_known(v___x_2300_, 3);
if (lean_ptr_tag(v___x_2301_) == 0)
{
lean_object* v_a_2302_; lean_object* v_a_2303_; lean_object* v___x_2304_; uint8_t v___x_2305_; 
v_a_2302_ = lean_ctor_get(v___x_2301_, 0);
lean_inc(v_a_2302_);
v_a_2303_ = lean_ctor_get(v___x_2301_, 1);
lean_inc(v_a_2303_);
lean_dec_ref_known(v___x_2301_, 2);
v___x_2304_ = lean_array_get_size(v_a_2284_);
lean_dec(v_a_2284_);
v___x_2305_ = lean_nat_dec_lt(v___x_2294_, v___x_2304_);
if (v___x_2305_ == 0)
{
lean_dec_ref(v___y_2297_);
lean_dec(v___x_2293_);
lean_dec(v_indentation_2289_);
v___y_2267_ = v_a_2303_;
v___y_2268_ = v___x_2305_;
v___y_2269_ = v_a_2302_;
goto v___jp_2266_;
}
else
{
uint8_t v___x_2306_; 
v___x_2306_ = lean_nat_dec_le(v___x_2293_, v_indentation_2289_);
if (v___x_2306_ == 0)
{
lean_object* v___x_2307_; uint8_t v___x_2308_; 
v___x_2307_ = lean_array_get_size(v___y_2297_);
v___x_2308_ = lean_nat_dec_lt(v___x_2287_, v___x_2307_);
if (v___x_2308_ == 0)
{
lean_dec_ref(v___y_2297_);
lean_dec(v___x_2293_);
lean_dec(v_indentation_2289_);
v___y_2272_ = v_a_2303_;
v___y_2273_ = v___x_2305_;
v___y_2274_ = v_a_2302_;
goto v___jp_2271_;
}
else
{
if (v___x_2308_ == 0)
{
lean_dec_ref(v___y_2297_);
lean_dec(v___x_2293_);
lean_dec(v_indentation_2289_);
v___y_2272_ = v_a_2303_;
v___y_2273_ = v___x_2305_;
v___y_2274_ = v_a_2302_;
goto v___jp_2271_;
}
else
{
size_t v___x_2309_; uint8_t v___x_2310_; 
v___x_2309_ = lean_usize_of_nat(v___x_2307_);
v___x_2310_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Fmt_fmtRaw_spec__2(v___x_2293_, v___x_2304_, v_indentation_2289_, v___y_2297_, v___y_2296_, v___x_2309_);
lean_dec_ref(v___y_2297_);
lean_dec(v_indentation_2289_);
lean_dec(v___x_2293_);
if (v___x_2310_ == 0)
{
v___y_2272_ = v_a_2303_;
v___y_2273_ = v___x_2305_;
v___y_2274_ = v_a_2302_;
goto v___jp_2271_;
}
else
{
v___y_2267_ = v_a_2303_;
v___y_2268_ = v___x_2305_;
v___y_2269_ = v_a_2302_;
goto v___jp_2266_;
}
}
}
}
else
{
lean_dec_ref(v___y_2297_);
lean_dec(v___x_2293_);
lean_dec(v_indentation_2289_);
v___y_2272_ = v_a_2303_;
v___y_2273_ = v___x_2305_;
v___y_2274_ = v_a_2302_;
goto v___jp_2271_;
}
}
}
else
{
lean_dec_ref(v___y_2297_);
lean_dec(v___x_2293_);
lean_dec(v_indentation_2289_);
lean_dec(v_a_2284_);
lean_dec(v_stx_2238_);
return v___x_2301_;
}
}
v___jp_2311_:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; size_t v_sz_2315_; size_t v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; 
v___x_2313_ = lean_mk_empty_array_with_capacity(v___x_2294_);
lean_inc(v___x_2293_);
v___x_2314_ = lean_array_push(v___x_2313_, v___x_2293_);
v_sz_2315_ = lean_array_size(v___y_2312_);
v___x_2316_ = ((size_t)0ULL);
v___x_2317_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtRaw_spec__1(v_sz_2315_, v___x_2316_, v___y_2312_);
v___x_2318_ = l_Array_append___redArg(v___x_2314_, v___x_2317_);
v___x_2319_ = l_Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3(v___x_2318_);
lean_dec_ref(v___x_2318_);
if (!lean_is_scalar(v___x_2319_))
{
lean_object* v_val_2322_; 
v_val_2322_ = lean_ctor_get(v___x_2319_, 0);
lean_inc(v_val_2322_);
lean_dec_ref_known(v___x_2319_, 1);
v___y_2296_ = v___x_2316_;
v___y_2297_ = v___x_2317_;
v___y_2298_ = v_val_2322_;
goto v___jp_2295_;
}
else
{
lean_object* v___x_2320_; lean_object* v___x_2321_; 
v___x_2320_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_2321_ = l_panic___at___00Lean_Fmt_fmtRaw_spec__4(v___x_2320_);
v___y_2296_ = v___x_2316_;
v___y_2297_ = v___x_2317_;
v___y_2298_ = v___x_2321_;
goto v___jp_2295_;
}
}
}
else
{
lean_object* v_a_2332_; lean_object* v_a_2333_; lean_object* v___x_2335_; uint8_t v_isShared_2336_; uint8_t v_isSharedCheck_2340_; 
lean_dec(v_val_2282_);
lean_dec(v_val_2280_);
lean_dec(v_stx_2238_);
v_a_2332_ = lean_ctor_get(v___x_2283_, 0);
v_a_2333_ = lean_ctor_get(v___x_2283_, 1);
v_isSharedCheck_2340_ = !lean_is_exclusive(v___x_2283_);
if (v_isSharedCheck_2340_ == 0)
{
v___x_2335_ = v___x_2283_;
v_isShared_2336_ = v_isSharedCheck_2340_;
goto v_resetjp_2334_;
}
else
{
lean_inc(v_a_2333_);
lean_inc(v_a_2332_);
lean_dec(v___x_2283_);
v___x_2335_ = lean_box(0);
v_isShared_2336_ = v_isSharedCheck_2340_;
goto v_resetjp_2334_;
}
v_resetjp_2334_:
{
lean_object* v___x_2338_; 
if (v_isShared_2336_ == 0)
{
v___x_2338_ = v___x_2335_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v_a_2332_);
lean_ctor_set(v_reuseFailAlloc_2339_, 1, v_a_2333_);
v___x_2338_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
return v___x_2338_;
}
}
}
}
else
{
lean_object* v___x_2341_; lean_object* v___x_2342_; 
lean_dec(v___x_2281_);
lean_dec(v_val_2280_);
v___x_2341_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_2342_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_2341_, v_stx_2238_, v_a_2240_);
lean_dec(v_stx_2238_);
return v___x_2342_;
}
}
else
{
lean_object* v___x_2343_; lean_object* v___x_2344_; 
lean_dec(v___x_2279_);
v___x_2343_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_2344_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_2343_, v_stx_2238_, v_a_2240_);
lean_dec(v_stx_2238_);
return v___x_2344_;
}
v___jp_2241_:
{
if (v_isFallback_2237_ == 0)
{
lean_object* v___x_2244_; 
v___x_2244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2244_, 0, v_rawDoc_2242_);
lean_ctor_set(v___x_2244_, 1, v___y_2243_);
return v___x_2244_;
}
else
{
lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2245_ = l_Lean_Fmt_TaggedDoc_mkRawFallback(v_rawDoc_2242_);
v___x_2246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2246_, 0, v___x_2245_);
lean_ctor_set(v___x_2246_, 1, v___y_2243_);
return v___x_2246_;
}
}
v___jp_2247_:
{
lean_object* v_doc_2251_; lean_object* v_metaData_2252_; lean_object* v___x_2253_; 
v_doc_2251_ = lean_ctor_get(v_rawDoc_2249_, 0);
lean_inc(v_doc_2251_);
v_metaData_2252_ = lean_ctor_get(v_rawDoc_2249_, 1);
lean_inc(v_metaData_2252_);
lean_dec_ref(v_rawDoc_2249_);
v___x_2253_ = l_Lean_Fmt_TaggedDoc_taggedRaw___redArg(v_doc_2251_, v_stx_2238_, v___y_2250_);
lean_dec(v_stx_2238_);
if (lean_ptr_tag(v___x_2253_) == 0)
{
lean_object* v_a_2254_; lean_object* v_a_2255_; lean_object* v_doc_2256_; lean_object* v___x_2258_; uint8_t v_isShared_2259_; uint8_t v_isSharedCheck_2264_; 
v_a_2254_ = lean_ctor_get(v___x_2253_, 0);
lean_inc(v_a_2254_);
v_a_2255_ = lean_ctor_get(v___x_2253_, 1);
lean_inc(v_a_2255_);
lean_dec_ref_known(v___x_2253_, 2);
v_doc_2256_ = lean_ctor_get(v_a_2254_, 0);
v_isSharedCheck_2264_ = !lean_is_exclusive(v_a_2254_);
if (v_isSharedCheck_2264_ == 0)
{
lean_object* v_unused_2265_; 
v_unused_2265_ = lean_ctor_get(v_a_2254_, 1);
lean_dec(v_unused_2265_);
v___x_2258_ = v_a_2254_;
v_isShared_2259_ = v_isSharedCheck_2264_;
goto v_resetjp_2257_;
}
else
{
lean_inc(v_doc_2256_);
lean_dec(v_a_2254_);
v___x_2258_ = lean_box(0);
v_isShared_2259_ = v_isSharedCheck_2264_;
goto v_resetjp_2257_;
}
v_resetjp_2257_:
{
lean_object* v___x_2261_; 
if (v_isShared_2259_ == 0)
{
lean_ctor_set(v___x_2258_, 1, v_metaData_2252_);
v___x_2261_ = v___x_2258_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v_doc_2256_);
lean_ctor_set(v_reuseFailAlloc_2263_, 1, v_metaData_2252_);
v___x_2261_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
if (v___y_2248_ == 0)
{
v_rawDoc_2242_ = v___x_2261_;
v___y_2243_ = v_a_2255_;
goto v___jp_2241_;
}
else
{
lean_object* v___x_2262_; 
v___x_2262_ = l_Lean_Fmt_TaggedDoc_markMultiLineRaw(v___x_2261_);
v_rawDoc_2242_ = v___x_2262_;
v___y_2243_ = v_a_2255_;
goto v___jp_2241_;
}
}
}
}
else
{
lean_dec(v_metaData_2252_);
return v___x_2253_;
}
}
v___jp_2266_:
{
lean_object* v___x_2270_; 
v___x_2270_ = l_Lean_Fmt_TaggedDoc_nested(v___y_2269_);
v___y_2248_ = v___y_2268_;
v_rawDoc_2249_ = v___x_2270_;
v___y_2250_ = v___y_2267_;
goto v___jp_2247_;
}
v___jp_2271_:
{
lean_object* v_doc_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; 
v_doc_2275_ = lean_ctor_get(v___y_2274_, 0);
lean_inc(v_doc_2275_);
lean_dec_ref(v___y_2274_);
v___x_2276_ = l_Lean_Fmt_Doc_aligned___override___redArg(v_doc_2275_);
v___x_2277_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_2276_);
v___y_2248_ = v___y_2273_;
v_rawDoc_2249_ = v___x_2277_;
v___y_2250_ = v___y_2272_;
goto v___jp_2247_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtRaw___boxed(lean_object* v_isFallback_2345_, lean_object* v_stx_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_){
_start:
{
uint8_t v_isFallback_boxed_2349_; lean_object* v_res_2350_; 
v_isFallback_boxed_2349_ = lean_unbox(v_isFallback_2345_);
v_res_2350_ = l_Lean_Fmt_fmtRaw(v_isFallback_boxed_2349_, v_stx_2346_, v_a_2347_, v_a_2348_);
lean_dec_ref(v_a_2347_);
return v_res_2350_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3(lean_object* v_arr_2351_, lean_object* v_h_2352_){
_start:
{
lean_object* v___x_2353_; 
v___x_2353_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___redArg(v_arr_2351_);
return v___x_2353_;
}
}
LEAN_EXPORT lean_object* l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3___boxed(lean_object* v_arr_2354_, lean_object* v_h_2355_){
_start:
{
lean_object* v_res_2356_; 
v_res_2356_ = l_Array_min___at___00Array_min_x3f___at___00Lean_Fmt_fmtRaw_spec__3_spec__3(v_arr_2354_, v_h_2355_);
lean_dec_ref(v_arr_2354_);
return v_res_2356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___lam__0(lean_object* v_a_2357_, lean_object* v_____r_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_){
_start:
{
lean_object* v___x_2361_; lean_object* v___x_2362_; 
v___x_2361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2361_, 0, v_a_2357_);
v___x_2362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2362_, 0, v___x_2361_);
lean_ctor_set(v___x_2362_, 1, v___y_2360_);
return v___x_2362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith___lam__0___boxed(lean_object* v_a_2363_, lean_object* v_____r_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_){
_start:
{
lean_object* v_res_2367_; 
v_res_2367_ = l_Lean_Fmt_fmtWith___lam__0(v_a_2363_, v_____r_2364_, v___y_2365_, v___y_2366_);
lean_dec_ref(v___y_2365_);
return v_res_2367_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(lean_object* v_a_2368_, lean_object* v_b_2369_, lean_object* v_x_2370_){
_start:
{
if (!lean_is_scalar(v_x_2370_))
{
lean_object* v_key_2371_; lean_object* v_value_2372_; lean_object* v_tail_2373_; lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2385_; 
v_key_2371_ = lean_ctor_get(v_x_2370_, 0);
v_value_2372_ = lean_ctor_get(v_x_2370_, 1);
v_tail_2373_ = lean_ctor_get(v_x_2370_, 2);
v_isSharedCheck_2385_ = !lean_is_exclusive(v_x_2370_);
if (v_isSharedCheck_2385_ == 0)
{
v___x_2375_ = v_x_2370_;
v_isShared_2376_ = v_isSharedCheck_2385_;
goto v_resetjp_2374_;
}
else
{
lean_inc(v_tail_2373_);
lean_inc(v_value_2372_);
lean_inc(v_key_2371_);
lean_dec(v_x_2370_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2385_;
goto v_resetjp_2374_;
}
v_resetjp_2374_:
{
uint8_t v___x_2377_; 
v___x_2377_ = l_Lean_Syntax_instBEqRange_beq(v_key_2371_, v_a_2368_);
if (v___x_2377_ == 0)
{
lean_object* v___x_2378_; lean_object* v___x_2380_; 
v___x_2378_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__2___redArg(v_a_2368_, v_b_2369_, v_tail_2373_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 2, v___x_2378_);
v___x_2380_ = v___x_2375_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2381_; 
v_reuseFailAlloc_2381_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2381_, 0, v_key_2371_);
lean_ctor_set(v_reuseFailAlloc_2381_, 1, v_value_2372_);
lean_ctor_set(v_reuseFailAlloc_2381_, 2, v___x_2378_);
v___x_2380_ = v_reuseFailAlloc_2381_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
return v___x_2380_;
}
}
else
{
lean_object* v___x_2383_; 
lean_dec(v_value_2372_);
lean_dec(v_key_2371_);
if (v_isShared_2376_ == 0)
{
lean_ctor_set(v___x_2375_, 1, v_b_2369_);
lean_ctor_set(v___x_2375_, 0, v_a_2368_);
v___x_2383_ = v___x_2375_;
goto v_reusejp_2382_;
}
else
{
lean_object* v_reuseFailAlloc_2384_; 
v_reuseFailAlloc_2384_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2384_, 0, v_a_2368_);
lean_ctor_set(v_reuseFailAlloc_2384_, 1, v_b_2369_);
lean_ctor_set(v_reuseFailAlloc_2384_, 2, v_tail_2373_);
v___x_2383_ = v_reuseFailAlloc_2384_;
goto v_reusejp_2382_;
}
v_reusejp_2382_:
{
return v___x_2383_;
}
}
}
}
else
{
lean_dec(v_b_2369_);
lean_dec_ref(v_a_2368_);
return v_x_2370_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_2386_, lean_object* v_x_2387_){
_start:
{
if (!lean_is_scalar(v_x_2387_))
{
lean_object* v_key_2388_; lean_object* v_value_2389_; lean_object* v_tail_2390_; lean_object* v___x_2392_; uint8_t v_isShared_2393_; uint8_t v_isSharedCheck_2413_; 
v_key_2388_ = lean_ctor_get(v_x_2387_, 0);
v_value_2389_ = lean_ctor_get(v_x_2387_, 1);
v_tail_2390_ = lean_ctor_get(v_x_2387_, 2);
v_isSharedCheck_2413_ = !lean_is_exclusive(v_x_2387_);
if (v_isSharedCheck_2413_ == 0)
{
v___x_2392_ = v_x_2387_;
v_isShared_2393_ = v_isSharedCheck_2413_;
goto v_resetjp_2391_;
}
else
{
lean_inc(v_tail_2390_);
lean_inc(v_value_2389_);
lean_inc(v_key_2388_);
lean_dec(v_x_2387_);
v___x_2392_ = lean_box(0);
v_isShared_2393_ = v_isSharedCheck_2413_;
goto v_resetjp_2391_;
}
v_resetjp_2391_:
{
lean_object* v___x_2394_; uint64_t v___x_2395_; uint64_t v___x_2396_; uint64_t v___x_2397_; uint64_t v_fold_2398_; uint64_t v___x_2399_; uint64_t v___x_2400_; uint64_t v___x_2401_; size_t v___x_2402_; size_t v___x_2403_; size_t v___x_2404_; size_t v___x_2405_; size_t v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2409_; 
v___x_2394_ = lean_array_get_size(v_x_2386_);
v___x_2395_ = l_Lean_Syntax_instHashableRange_hash(v_key_2388_);
v___x_2396_ = 32ULL;
v___x_2397_ = lean_uint64_shift_right(v___x_2395_, v___x_2396_);
v_fold_2398_ = lean_uint64_xor(v___x_2395_, v___x_2397_);
v___x_2399_ = 16ULL;
v___x_2400_ = lean_uint64_shift_right(v_fold_2398_, v___x_2399_);
v___x_2401_ = lean_uint64_xor(v_fold_2398_, v___x_2400_);
v___x_2402_ = lean_uint64_to_usize(v___x_2401_);
v___x_2403_ = lean_usize_of_nat(v___x_2394_);
v___x_2404_ = ((size_t)1ULL);
v___x_2405_ = lean_usize_sub(v___x_2403_, v___x_2404_);
v___x_2406_ = lean_usize_land(v___x_2402_, v___x_2405_);
v___x_2407_ = lean_array_uget_borrowed(v_x_2386_, v___x_2406_);
lean_inc(v___x_2407_);
if (v_isShared_2393_ == 0)
{
lean_ctor_set(v___x_2392_, 2, v___x_2407_);
v___x_2409_ = v___x_2392_;
goto v_reusejp_2408_;
}
else
{
lean_object* v_reuseFailAlloc_2412_; 
v_reuseFailAlloc_2412_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2412_, 0, v_key_2388_);
lean_ctor_set(v_reuseFailAlloc_2412_, 1, v_value_2389_);
lean_ctor_set(v_reuseFailAlloc_2412_, 2, v___x_2407_);
v___x_2409_ = v_reuseFailAlloc_2412_;
goto v_reusejp_2408_;
}
v_reusejp_2408_:
{
lean_object* v___x_2410_; 
v___x_2410_ = lean_array_uset(v_x_2386_, v___x_2406_, v___x_2409_);
v_x_2386_ = v___x_2410_;
v_x_2387_ = v_tail_2390_;
goto _start;
}
}
}
else
{
return v_x_2386_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2414_, lean_object* v_source_2415_, lean_object* v_target_2416_){
_start:
{
lean_object* v___x_2417_; uint8_t v___x_2418_; 
v___x_2417_ = lean_array_get_size(v_source_2415_);
v___x_2418_ = lean_nat_dec_lt(v_i_2414_, v___x_2417_);
if (v___x_2418_ == 0)
{
lean_dec_ref(v_source_2415_);
lean_dec(v_i_2414_);
return v_target_2416_;
}
else
{
lean_object* v_xs_2419_; lean_object* v_es_2420_; lean_object* v___x_2421_; lean_object* v_source_2422_; lean_object* v_target_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; 
v_xs_2419_ = lean_ensure_exclusive_array(v_source_2415_);
v_es_2420_ = lean_array_fget_borrowed(v_xs_2419_, v_i_2414_);
v___x_2421_ = lean_box(0);
v_source_2422_ = lean_array_fset_exclusive_no_dec(v_xs_2419_, v_i_2414_, v___x_2421_);
v_target_2423_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0_spec__1_spec__2_spec__3___redArg(v_target_2416_, v_es_2420_);
v___x_2424_ = lean_unsigned_to_nat(1u);
v___x_2425_ = lean_nat_add(v_i_2414_, v___x_2424_);
lean_dec(v_i_2414_);
v_i_2414_ = v___x_2425_;
v_source_2415_ = v_source_2422_;
v_target_2416_ = v_target_2423_;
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
if (!lean_is_scalar(v_x_2437_))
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
else
{
uint8_t v___x_2438_; 
v___x_2438_ = 0;
return v___x_2438_;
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
if (lean_ptr_tag(v___x_2550_) == 0)
{
lean_object* v_a_2551_; lean_object* v_a_2552_; lean_object* v___x_2553_; 
v_a_2551_ = lean_ctor_get(v___x_2550_, 0);
lean_inc(v_a_2551_);
v_a_2552_ = lean_ctor_get(v___x_2550_, 1);
lean_inc(v_a_2552_);
lean_dec_ref_known(v___x_2550_, 2);
v___x_2553_ = l_Lean_Fmt_TaggedDoc_tag___redArg(v_a_2551_, v_stx_2497_, v_a_2552_);
if (lean_ptr_tag(v___x_2553_) == 0)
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
if (lean_ptr_tag(v_a_2513_) == 0)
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
if (lean_ptr_tag(v___x_2517_) == 0)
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
if (!lean_is_scalar(v___x_2639_))
{
lean_object* v___x_2644_; lean_object* v___x_2646_; 
lean_dec(v_kind_2625_);
v___x_2644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2639_);
if (v_isShared_2635_ == 0)
{
lean_ctor_set(v___x_2634_, 1, v___x_2638_);
lean_ctor_set(v___x_2634_, 0, v___x_2644_);
v___x_2646_ = v___x_2634_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v___x_2644_);
lean_ctor_set(v_reuseFailAlloc_2647_, 1, v___x_2638_);
v___x_2646_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
return v___x_2646_;
}
}
else
{
lean_object* v___x_2640_; size_t v___x_2641_; size_t v___x_2642_; 
lean_del_object(v___x_2634_);
v___x_2640_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Fmt_getFormatterForKind_x3f_spec__0___closed__0));
v___x_2641_ = ((size_t)1ULL);
v___x_2642_ = lean_usize_add(v_i_2628_, v___x_2641_);
v_i_2628_ = v___x_2642_;
v_b_2629_ = v___x_2640_;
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
if (!lean_is_scalar(v_fst_2669_))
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
else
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
if (lean_ptr_tag(v___x_2701_) == 0)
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
lean_dec(v_kind_2691_);
lean_dec_ref_known(v_stx_2686_, 3);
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
case 3:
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
default: LEAN_UNREACHABLE();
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
if (!lean_is_scalar(v_x_2762_))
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
else
{
lean_dec(v_b_2761_);
lean_dec_ref(v_a_2760_);
return v_x_2762_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(lean_object* v_x_2778_, lean_object* v_x_2779_){
_start:
{
if (!lean_is_scalar(v_x_2779_))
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
else
{
return v_x_2778_;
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
lean_object* v_xs_2811_; lean_object* v_es_2812_; lean_object* v___x_2813_; lean_object* v_source_2814_; lean_object* v_target_2815_; lean_object* v___x_2816_; lean_object* v___x_2817_; 
v_xs_2811_ = lean_ensure_exclusive_array(v_source_2807_);
v_es_2812_ = lean_array_fget_borrowed(v_xs_2811_, v_i_2806_);
v___x_2813_ = lean_box(0);
v_source_2814_ = lean_array_fset_exclusive_no_dec(v_xs_2811_, v_i_2806_, v___x_2813_);
v_target_2815_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(v_target_2808_, v_es_2812_);
v___x_2816_ = lean_unsigned_to_nat(1u);
v___x_2817_ = lean_nat_add(v_i_2806_, v___x_2816_);
lean_dec(v_i_2806_);
v_i_2806_ = v___x_2817_;
v_source_2807_ = v_source_2814_;
v_target_2808_ = v_target_2815_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(lean_object* v_data_2819_){
_start:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; lean_object* v_nbuckets_2822_; lean_object* v___x_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; lean_object* v___x_2826_; lean_object* v___x_2827_; 
v___x_2820_ = lean_array_get_size(v_data_2819_);
v___x_2821_ = lean_unsigned_to_nat(2u);
v_nbuckets_2822_ = lean_nat_mul(v___x_2820_, v___x_2821_);
v___x_2823_ = lean_unsigned_to_nat(0u);
v___x_2824_ = lean_box(0);
v___x_2825_ = lean_mk_array(v_nbuckets_2822_, v___x_2824_);
v___x_2826_ = lean_array_propagate_mark(v_data_2819_, v___x_2825_);
v___x_2827_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(v___x_2823_, v_data_2819_, v___x_2826_);
return v___x_2827_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(lean_object* v_a_2828_, lean_object* v_x_2829_){
_start:
{
if (!lean_is_scalar(v_x_2829_))
{
lean_object* v_key_2831_; lean_object* v_tail_2832_; uint8_t v___x_2833_; 
v_key_2831_ = lean_ctor_get(v_x_2829_, 0);
v_tail_2832_ = lean_ctor_get(v_x_2829_, 2);
v___x_2833_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2831_, v_a_2828_);
if (v___x_2833_ == 0)
{
v_x_2829_ = v_tail_2832_;
goto _start;
}
else
{
return v___x_2833_;
}
}
else
{
uint8_t v___x_2830_; 
v___x_2830_ = 0;
return v___x_2830_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg___boxed(lean_object* v_a_2835_, lean_object* v_x_2836_){
_start:
{
uint8_t v_res_2837_; lean_object* v_r_2838_; 
v_res_2837_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_2835_, v_x_2836_);
lean_dec(v_x_2836_);
lean_dec_ref(v_a_2835_);
v_r_2838_ = lean_box(v_res_2837_);
return v_r_2838_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(lean_object* v_m_2839_, lean_object* v_a_2840_, lean_object* v_b_2841_){
_start:
{
lean_object* v_size_2842_; lean_object* v_buckets_2843_; lean_object* v___x_2845_; uint8_t v_isShared_2846_; uint8_t v_isSharedCheck_2886_; 
v_size_2842_ = lean_ctor_get(v_m_2839_, 0);
v_buckets_2843_ = lean_ctor_get(v_m_2839_, 1);
v_isSharedCheck_2886_ = !lean_is_exclusive(v_m_2839_);
if (v_isSharedCheck_2886_ == 0)
{
v___x_2845_ = v_m_2839_;
v_isShared_2846_ = v_isSharedCheck_2886_;
goto v_resetjp_2844_;
}
else
{
lean_inc(v_buckets_2843_);
lean_inc(v_size_2842_);
lean_dec(v_m_2839_);
v___x_2845_ = lean_box(0);
v_isShared_2846_ = v_isSharedCheck_2886_;
goto v_resetjp_2844_;
}
v_resetjp_2844_:
{
lean_object* v___x_2847_; uint64_t v___x_2848_; uint64_t v___x_2849_; uint64_t v___x_2850_; uint64_t v_fold_2851_; uint64_t v___x_2852_; uint64_t v___x_2853_; uint64_t v___x_2854_; size_t v___x_2855_; size_t v___x_2856_; size_t v___x_2857_; size_t v___x_2858_; size_t v___x_2859_; lean_object* v_bkt_2860_; uint8_t v___x_2861_; 
v___x_2847_ = lean_array_get_size(v_buckets_2843_);
v___x_2848_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_a_2840_);
v___x_2849_ = 32ULL;
v___x_2850_ = lean_uint64_shift_right(v___x_2848_, v___x_2849_);
v_fold_2851_ = lean_uint64_xor(v___x_2848_, v___x_2850_);
v___x_2852_ = 16ULL;
v___x_2853_ = lean_uint64_shift_right(v_fold_2851_, v___x_2852_);
v___x_2854_ = lean_uint64_xor(v_fold_2851_, v___x_2853_);
v___x_2855_ = lean_uint64_to_usize(v___x_2854_);
v___x_2856_ = lean_usize_of_nat(v___x_2847_);
v___x_2857_ = ((size_t)1ULL);
v___x_2858_ = lean_usize_sub(v___x_2856_, v___x_2857_);
v___x_2859_ = lean_usize_land(v___x_2855_, v___x_2858_);
v_bkt_2860_ = lean_array_uget_borrowed(v_buckets_2843_, v___x_2859_);
v___x_2861_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_2840_, v_bkt_2860_);
if (v___x_2861_ == 0)
{
lean_object* v___x_2862_; lean_object* v_size_x27_2863_; lean_object* v___x_2864_; lean_object* v_buckets_x27_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; uint8_t v___x_2871_; 
v___x_2862_ = lean_unsigned_to_nat(1u);
v_size_x27_2863_ = lean_nat_add(v_size_2842_, v___x_2862_);
lean_dec(v_size_2842_);
lean_inc(v_bkt_2860_);
v___x_2864_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2864_, 0, v_a_2840_);
lean_ctor_set(v___x_2864_, 1, v_b_2841_);
lean_ctor_set(v___x_2864_, 2, v_bkt_2860_);
v_buckets_x27_2865_ = lean_array_uset(v_buckets_2843_, v___x_2859_, v___x_2864_);
v___x_2866_ = lean_unsigned_to_nat(4u);
v___x_2867_ = lean_nat_mul(v_size_x27_2863_, v___x_2866_);
v___x_2868_ = lean_unsigned_to_nat(3u);
v___x_2869_ = lean_nat_div(v___x_2867_, v___x_2868_);
lean_dec(v___x_2867_);
v___x_2870_ = lean_array_get_size(v_buckets_x27_2865_);
v___x_2871_ = lean_nat_dec_le(v___x_2869_, v___x_2870_);
lean_dec(v___x_2869_);
if (v___x_2871_ == 0)
{
lean_object* v_val_2872_; lean_object* v___x_2874_; 
v_val_2872_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(v_buckets_x27_2865_);
if (v_isShared_2846_ == 0)
{
lean_ctor_set(v___x_2845_, 1, v_val_2872_);
lean_ctor_set(v___x_2845_, 0, v_size_x27_2863_);
v___x_2874_ = v___x_2845_;
goto v_reusejp_2873_;
}
else
{
lean_object* v_reuseFailAlloc_2875_; 
v_reuseFailAlloc_2875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2875_, 0, v_size_x27_2863_);
lean_ctor_set(v_reuseFailAlloc_2875_, 1, v_val_2872_);
v___x_2874_ = v_reuseFailAlloc_2875_;
goto v_reusejp_2873_;
}
v_reusejp_2873_:
{
return v___x_2874_;
}
}
else
{
lean_object* v___x_2877_; 
if (v_isShared_2846_ == 0)
{
lean_ctor_set(v___x_2845_, 1, v_buckets_x27_2865_);
lean_ctor_set(v___x_2845_, 0, v_size_x27_2863_);
v___x_2877_ = v___x_2845_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2878_; 
v_reuseFailAlloc_2878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2878_, 0, v_size_x27_2863_);
lean_ctor_set(v_reuseFailAlloc_2878_, 1, v_buckets_x27_2865_);
v___x_2877_ = v_reuseFailAlloc_2878_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
return v___x_2877_;
}
}
}
else
{
lean_object* v___x_2879_; lean_object* v_buckets_x27_2880_; lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2884_; 
lean_inc(v_bkt_2860_);
v___x_2879_ = lean_box(0);
v_buckets_x27_2880_ = lean_array_uset(v_buckets_2843_, v___x_2859_, v___x_2879_);
v___x_2881_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_2840_, v_b_2841_, v_bkt_2860_);
v___x_2882_ = lean_array_uset(v_buckets_x27_2880_, v___x_2859_, v___x_2881_);
if (v_isShared_2846_ == 0)
{
lean_ctor_set(v___x_2845_, 1, v___x_2882_);
v___x_2884_ = v___x_2845_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2885_; 
v_reuseFailAlloc_2885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2885_, 0, v_size_2842_);
lean_ctor_set(v_reuseFailAlloc_2885_, 1, v___x_2882_);
v___x_2884_ = v_reuseFailAlloc_2885_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
return v___x_2884_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(lean_object* v_a_2887_, lean_object* v_x_2888_){
_start:
{
if (!lean_is_scalar(v_x_2888_))
{
lean_object* v_key_2890_; lean_object* v_value_2891_; lean_object* v_tail_2892_; uint8_t v___x_2893_; 
v_key_2890_ = lean_ctor_get(v_x_2888_, 0);
v_value_2891_ = lean_ctor_get(v_x_2888_, 1);
v_tail_2892_ = lean_ctor_get(v_x_2888_, 2);
v___x_2893_ = l_Lean_Fmt_instBEqBEqCacheKey_beq___at___00Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8_spec__9(v_key_2890_, v_a_2887_);
if (v___x_2893_ == 0)
{
v_x_2888_ = v_tail_2892_;
goto _start;
}
else
{
lean_object* v___x_2895_; 
lean_inc(v_value_2891_);
v___x_2895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2895_, 0, v_value_2891_);
return v___x_2895_;
}
}
else
{
lean_object* v___x_2889_; 
v___x_2889_ = lean_box(0);
return v___x_2889_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg___boxed(lean_object* v_a_2896_, lean_object* v_x_2897_){
_start:
{
lean_object* v_res_2898_; 
v_res_2898_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_2896_, v_x_2897_);
lean_dec(v_x_2897_);
lean_dec_ref(v_a_2896_);
return v_res_2898_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(lean_object* v_m_2899_, lean_object* v_a_2900_){
_start:
{
lean_object* v_buckets_2901_; lean_object* v___x_2902_; uint64_t v___x_2903_; uint64_t v___x_2904_; uint64_t v___x_2905_; uint64_t v_fold_2906_; uint64_t v___x_2907_; uint64_t v___x_2908_; uint64_t v___x_2909_; size_t v___x_2910_; size_t v___x_2911_; size_t v___x_2912_; size_t v___x_2913_; size_t v___x_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; 
v_buckets_2901_ = lean_ctor_get(v_m_2899_, 1);
v___x_2902_ = lean_array_get_size(v_buckets_2901_);
v___x_2903_ = l_Lean_Fmt_instHashableBEqCacheKey_hash___redArg(v_a_2900_);
v___x_2904_ = 32ULL;
v___x_2905_ = lean_uint64_shift_right(v___x_2903_, v___x_2904_);
v_fold_2906_ = lean_uint64_xor(v___x_2903_, v___x_2905_);
v___x_2907_ = 16ULL;
v___x_2908_ = lean_uint64_shift_right(v_fold_2906_, v___x_2907_);
v___x_2909_ = lean_uint64_xor(v_fold_2906_, v___x_2908_);
v___x_2910_ = lean_uint64_to_usize(v___x_2909_);
v___x_2911_ = lean_usize_of_nat(v___x_2902_);
v___x_2912_ = ((size_t)1ULL);
v___x_2913_ = lean_usize_sub(v___x_2911_, v___x_2912_);
v___x_2914_ = lean_usize_land(v___x_2910_, v___x_2913_);
v___x_2915_ = lean_array_uget_borrowed(v_buckets_2901_, v___x_2914_);
v___x_2916_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_2900_, v___x_2915_);
return v___x_2916_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_2917_, lean_object* v_a_2918_){
_start:
{
lean_object* v_res_2919_; 
v_res_2919_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_m_2917_, v_a_2918_);
lean_dec_ref(v_a_2918_);
lean_dec_ref(v_m_2917_);
return v_res_2919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__2(lean_object* v_a_2920_, lean_object* v_b_2921_, lean_object* v_a_2922_){
_start:
{
lean_object* v___y_2924_; lean_object* v_da1_2929_; lean_object* v_da2_2930_; lean_object* v_db1_2931_; lean_object* v_db2_2932_; lean_object* v___y_2933_; lean_object* v_sa_2940_; lean_object* v_sb_2941_; lean_object* v___y_2942_; 
switch(lean_obj_tag(v_a_2920_))
{
case 0:
{
if (lean_obj_tag(v_b_2921_) == 0)
{
uint8_t v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; 
v___x_2950_ = 1;
v___x_2951_ = lean_box(v___x_2950_);
v___x_2952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2952_, 0, v___x_2951_);
lean_ctor_set(v___x_2952_, 1, v_a_2922_);
return v___x_2952_;
}
else
{
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 1:
{
if (lean_obj_tag(v_b_2921_) == 1)
{
lean_object* v_f_2953_; lean_object* v_f_2954_; 
v_f_2953_ = lean_ctor_get(v_a_2920_, 1);
lean_inc_ref(v_f_2953_);
lean_dec_ref_known(v_a_2920_, 2);
v_f_2954_ = lean_ctor_get(v_b_2921_, 1);
lean_inc_ref(v_f_2954_);
lean_dec_ref_known(v_b_2921_, 2);
v_sa_2940_ = v_f_2953_;
v_sb_2941_ = v_f_2954_;
v___y_2942_ = v_a_2922_;
goto v___jp_2939_;
}
else
{
lean_dec_ref_known(v_a_2920_, 2);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 2:
{
if (lean_obj_tag(v_b_2921_) == 2)
{
lean_object* v_s_2955_; lean_object* v_s_2956_; 
v_s_2955_ = lean_ctor_get(v_a_2920_, 1);
lean_inc_ref(v_s_2955_);
lean_dec_ref_known(v_a_2920_, 2);
v_s_2956_ = lean_ctor_get(v_b_2921_, 1);
lean_inc_ref(v_s_2956_);
lean_dec_ref_known(v_b_2921_, 2);
v_sa_2940_ = v_s_2955_;
v_sb_2941_ = v_s_2956_;
v___y_2942_ = v_a_2922_;
goto v___jp_2939_;
}
else
{
lean_dec_ref_known(v_a_2920_, 2);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 3:
{
if (lean_obj_tag(v_b_2921_) == 3)
{
lean_object* v_id_2957_; lean_object* v_d_2958_; lean_object* v_id_2959_; lean_object* v_d_2960_; uint8_t v___x_2961_; 
v_id_2957_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_id_2957_);
v_d_2958_ = lean_ctor_get(v_a_2920_, 2);
lean_inc(v_d_2958_);
lean_dec_ref_known(v_a_2920_, 3);
v_id_2959_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_id_2959_);
v_d_2960_ = lean_ctor_get(v_b_2921_, 2);
lean_inc(v_d_2960_);
lean_dec_ref_known(v_b_2921_, 3);
v___x_2961_ = lean_nat_dec_eq(v_id_2957_, v_id_2959_);
lean_dec(v_id_2959_);
lean_dec(v_id_2957_);
if (v___x_2961_ == 0)
{
lean_object* v___x_2962_; lean_object* v___x_2963_; 
lean_dec(v_d_2960_);
lean_dec(v_d_2958_);
v___x_2962_ = lean_box(v___x_2961_);
v___x_2963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2963_, 0, v___x_2962_);
lean_ctor_set(v___x_2963_, 1, v_a_2922_);
return v___x_2963_;
}
else
{
lean_object* v___x_2964_; 
v___x_2964_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2958_, v_d_2960_, v_a_2922_);
return v___x_2964_;
}
}
else
{
lean_dec_ref_known(v_a_2920_, 3);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 4:
{
if (lean_obj_tag(v_b_2921_) == 4)
{
lean_object* v_d_2965_; lean_object* v_d_2966_; lean_object* v___x_2967_; 
v_d_2965_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_d_2965_);
lean_dec_ref_known(v_a_2920_, 2);
v_d_2966_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_d_2966_);
lean_dec_ref_known(v_b_2921_, 2);
v___x_2967_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2965_, v_d_2966_, v_a_2922_);
return v___x_2967_;
}
else
{
lean_dec_ref_known(v_a_2920_, 2);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 5:
{
if (lean_obj_tag(v_b_2921_) == 5)
{
lean_object* v_d_2968_; lean_object* v_d_2969_; lean_object* v___x_2970_; 
v_d_2968_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_d_2968_);
lean_dec_ref_known(v_a_2920_, 2);
v_d_2969_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_d_2969_);
lean_dec_ref_known(v_b_2921_, 2);
v___x_2970_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2968_, v_d_2969_, v_a_2922_);
return v___x_2970_;
}
else
{
lean_dec_ref_known(v_a_2920_, 2);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 6:
{
if (lean_obj_tag(v_b_2921_) == 6)
{
lean_object* v_n_2971_; uint8_t v_isCumulative_2972_; lean_object* v_d_2973_; lean_object* v_n_2974_; uint8_t v_isCumulative_2975_; lean_object* v_d_2976_; uint8_t v___x_2977_; 
v_n_2971_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_n_2971_);
v_isCumulative_2972_ = lean_ctor_get_uint8(v_a_2920_, sizeof(void*)*3 + 8);
v_d_2973_ = lean_ctor_get(v_a_2920_, 2);
lean_inc(v_d_2973_);
lean_dec_ref_known(v_a_2920_, 3);
v_n_2974_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_n_2974_);
v_isCumulative_2975_ = lean_ctor_get_uint8(v_b_2921_, sizeof(void*)*3 + 8);
v_d_2976_ = lean_ctor_get(v_b_2921_, 2);
lean_inc(v_d_2976_);
lean_dec_ref_known(v_b_2921_, 3);
v___x_2977_ = lean_nat_dec_eq(v_n_2971_, v_n_2974_);
lean_dec(v_n_2974_);
lean_dec(v_n_2971_);
if (v___x_2977_ == 0)
{
lean_dec(v_d_2976_);
lean_dec(v_d_2973_);
goto v___jp_2946_;
}
else
{
if (v_isCumulative_2975_ == 0)
{
if (v_isCumulative_2972_ == 0)
{
lean_object* v___x_2978_; 
v___x_2978_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2973_, v_d_2976_, v_a_2922_);
return v___x_2978_;
}
else
{
lean_dec(v_d_2976_);
lean_dec(v_d_2973_);
goto v___jp_2946_;
}
}
else
{
if (v_isCumulative_2972_ == 0)
{
lean_dec(v_d_2976_);
lean_dec(v_d_2973_);
goto v___jp_2946_;
}
else
{
lean_object* v___x_2979_; 
v___x_2979_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2973_, v_d_2976_, v_a_2922_);
return v___x_2979_;
}
}
}
}
else
{
lean_dec_ref_known(v_a_2920_, 3);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 7:
{
if (lean_obj_tag(v_b_2921_) == 7)
{
lean_object* v_d_2980_; lean_object* v_d_2981_; lean_object* v___x_2982_; 
v_d_2980_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_d_2980_);
lean_dec_ref_known(v_a_2920_, 2);
v_d_2981_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_d_2981_);
lean_dec_ref_known(v_b_2921_, 2);
v___x_2982_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2980_, v_d_2981_, v_a_2922_);
return v___x_2982_;
}
else
{
lean_dec_ref_known(v_a_2920_, 2);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 8:
{
if (lean_obj_tag(v_b_2921_) == 8)
{
uint8_t v_onlyNonCumulative_2983_; 
v_onlyNonCumulative_2983_ = lean_ctor_get_uint8(v_b_2921_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2983_ == 0)
{
uint8_t v_onlyNonCumulative_2984_; 
v_onlyNonCumulative_2984_ = lean_ctor_get_uint8(v_a_2920_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2984_ == 0)
{
lean_object* v_d_2985_; lean_object* v_d_2986_; lean_object* v___x_2987_; 
v_d_2985_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_d_2985_);
lean_dec_ref_known(v_a_2920_, 2);
v_d_2986_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_d_2986_);
lean_dec_ref_known(v_b_2921_, 2);
v___x_2987_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2985_, v_d_2986_, v_a_2922_);
return v___x_2987_;
}
else
{
lean_object* v___x_2988_; lean_object* v___x_2989_; 
lean_dec_ref_known(v_b_2921_, 2);
lean_dec_ref_known(v_a_2920_, 2);
v___x_2988_ = lean_box(v_onlyNonCumulative_2983_);
v___x_2989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2989_, 0, v___x_2988_);
lean_ctor_set(v___x_2989_, 1, v_a_2922_);
return v___x_2989_;
}
}
else
{
uint8_t v_onlyNonCumulative_2990_; 
v_onlyNonCumulative_2990_ = lean_ctor_get_uint8(v_a_2920_, sizeof(void*)*2 + 8);
if (v_onlyNonCumulative_2990_ == 0)
{
lean_object* v___x_2991_; lean_object* v___x_2992_; 
lean_dec_ref_known(v_b_2921_, 2);
lean_dec_ref_known(v_a_2920_, 2);
v___x_2991_ = lean_box(v_onlyNonCumulative_2990_);
v___x_2992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2992_, 0, v___x_2991_);
lean_ctor_set(v___x_2992_, 1, v_a_2922_);
return v___x_2992_;
}
else
{
lean_object* v_d_2993_; lean_object* v_d_2994_; lean_object* v___x_2995_; 
v_d_2993_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_d_2993_);
lean_dec_ref_known(v_a_2920_, 2);
v_d_2994_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_d_2994_);
lean_dec_ref_known(v_b_2921_, 2);
v___x_2995_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2993_, v_d_2994_, v_a_2922_);
return v___x_2995_;
}
}
}
else
{
lean_dec_ref_known(v_a_2920_, 2);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 9:
{
if (lean_obj_tag(v_b_2921_) == 9)
{
lean_object* v_d_2996_; lean_object* v_d_2997_; lean_object* v___x_2998_; 
v_d_2996_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_d_2996_);
lean_dec_ref_known(v_a_2920_, 2);
v_d_2997_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_d_2997_);
lean_dec_ref_known(v_b_2921_, 2);
v___x_2998_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2996_, v_d_2997_, v_a_2922_);
return v___x_2998_;
}
else
{
lean_dec_ref_known(v_a_2920_, 2);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 10:
{
if (lean_obj_tag(v_b_2921_) == 10)
{
lean_object* v_d_2999_; lean_object* v_d_3000_; lean_object* v___x_3001_; 
v_d_2999_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_d_2999_);
lean_dec_ref_known(v_a_2920_, 2);
v_d_3000_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_d_3000_);
lean_dec_ref_known(v_b_2921_, 2);
v___x_3001_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_2999_, v_d_3000_, v_a_2922_);
return v___x_3001_;
}
else
{
lean_dec_ref_known(v_a_2920_, 2);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 11:
{
if (lean_obj_tag(v_b_2921_) == 11)
{
lean_object* v_d_3002_; lean_object* v_d_3003_; lean_object* v___x_3004_; 
v_d_3002_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_d_3002_);
lean_dec_ref_known(v_a_2920_, 2);
v_d_3003_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_d_3003_);
lean_dec_ref_known(v_b_2921_, 2);
v___x_3004_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3002_, v_d_3003_, v_a_2922_);
return v___x_3004_;
}
else
{
lean_dec_ref_known(v_a_2920_, 2);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 12:
{
if (lean_obj_tag(v_b_2921_) == 12)
{
lean_object* v_p_3005_; lean_object* v_p_3006_; lean_object* v_d_3007_; lean_object* v_d_3008_; lean_object* v_id_3009_; lean_object* v_id_3010_; lean_object* v___x_3012_; uint8_t v_isShared_3013_; uint8_t v_isSharedCheck_3020_; 
v_p_3005_ = lean_ctor_get(v_a_2920_, 1);
lean_inc_ref(v_p_3005_);
v_p_3006_ = lean_ctor_get(v_b_2921_, 1);
lean_inc_ref(v_p_3006_);
v_d_3007_ = lean_ctor_get(v_a_2920_, 2);
lean_inc(v_d_3007_);
lean_dec_ref_known(v_a_2920_, 3);
v_d_3008_ = lean_ctor_get(v_b_2921_, 2);
lean_inc(v_d_3008_);
lean_dec_ref_known(v_b_2921_, 3);
v_id_3009_ = lean_ctor_get(v_p_3005_, 1);
lean_inc(v_id_3009_);
lean_dec_ref(v_p_3005_);
v_id_3010_ = lean_ctor_get(v_p_3006_, 1);
v_isSharedCheck_3020_ = !lean_is_exclusive(v_p_3006_);
if (v_isSharedCheck_3020_ == 0)
{
lean_object* v_unused_3021_; 
v_unused_3021_ = lean_ctor_get(v_p_3006_, 0);
lean_dec(v_unused_3021_);
v___x_3012_ = v_p_3006_;
v_isShared_3013_ = v_isSharedCheck_3020_;
goto v_resetjp_3011_;
}
else
{
lean_inc(v_id_3010_);
lean_dec(v_p_3006_);
v___x_3012_ = lean_box(0);
v_isShared_3013_ = v_isSharedCheck_3020_;
goto v_resetjp_3011_;
}
v_resetjp_3011_:
{
uint8_t v___x_3014_; 
v___x_3014_ = lean_name_eq(v_id_3009_, v_id_3010_);
lean_dec(v_id_3010_);
lean_dec(v_id_3009_);
if (v___x_3014_ == 0)
{
lean_object* v___x_3015_; lean_object* v___x_3017_; 
lean_dec(v_d_3008_);
lean_dec(v_d_3007_);
v___x_3015_ = lean_box(v___x_3014_);
if (v_isShared_3013_ == 0)
{
lean_ctor_set(v___x_3012_, 1, v_a_2922_);
lean_ctor_set(v___x_3012_, 0, v___x_3015_);
v___x_3017_ = v___x_3012_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3018_; 
v_reuseFailAlloc_3018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3018_, 0, v___x_3015_);
lean_ctor_set(v_reuseFailAlloc_3018_, 1, v_a_2922_);
v___x_3017_ = v_reuseFailAlloc_3018_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
return v___x_3017_;
}
}
else
{
lean_object* v___x_3019_; 
lean_del_object(v___x_3012_);
v___x_3019_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3007_, v_d_3008_, v_a_2922_);
return v___x_3019_;
}
}
}
else
{
lean_dec_ref_known(v_a_2920_, 3);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 13:
{
if (lean_obj_tag(v_b_2921_) == 13)
{
lean_object* v_cost_3022_; lean_object* v_d_3023_; lean_object* v_cost_3024_; lean_object* v_d_3025_; uint8_t v___x_3026_; 
v_cost_3022_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_cost_3022_);
v_d_3023_ = lean_ctor_get(v_a_2920_, 2);
lean_inc(v_d_3023_);
lean_dec_ref_known(v_a_2920_, 3);
v_cost_3024_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_cost_3024_);
v_d_3025_ = lean_ctor_get(v_b_2921_, 2);
lean_inc(v_d_3025_);
lean_dec_ref_known(v_b_2921_, 3);
v___x_3026_ = l_Lean_Fmt_instBEqDefaultCost_beq___redArg(v_cost_3022_, v_cost_3024_);
lean_dec(v_cost_3024_);
lean_dec(v_cost_3022_);
if (v___x_3026_ == 0)
{
lean_object* v___x_3027_; lean_object* v___x_3028_; 
lean_dec(v_d_3025_);
lean_dec(v_d_3023_);
v___x_3027_ = lean_box(v___x_3026_);
v___x_3028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3028_, 0, v___x_3027_);
lean_ctor_set(v___x_3028_, 1, v_a_2922_);
return v___x_3028_;
}
else
{
lean_object* v___x_3029_; 
v___x_3029_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_d_3023_, v_d_3025_, v_a_2922_);
return v___x_3029_;
}
}
else
{
lean_dec_ref_known(v_a_2920_, 3);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 14:
{
if (lean_obj_tag(v_b_2921_) == 14)
{
lean_object* v_a_3030_; lean_object* v_b_3031_; lean_object* v_a_3032_; lean_object* v_b_3033_; 
v_a_3030_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_a_3030_);
v_b_3031_ = lean_ctor_get(v_a_2920_, 2);
lean_inc(v_b_3031_);
lean_dec_ref_known(v_a_2920_, 3);
v_a_3032_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_a_3032_);
v_b_3033_ = lean_ctor_get(v_b_2921_, 2);
lean_inc(v_b_3033_);
lean_dec_ref_known(v_b_2921_, 3);
v_da1_2929_ = v_a_3030_;
v_da2_2930_ = v_b_3031_;
v_db1_2931_ = v_a_3032_;
v_db2_2932_ = v_b_3033_;
v___y_2933_ = v_a_2922_;
goto v___jp_2928_;
}
else
{
lean_dec_ref_known(v_a_2920_, 3);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
case 15:
{
if (lean_obj_tag(v_b_2921_) == 15)
{
lean_object* v_a_3034_; lean_object* v_b_3035_; lean_object* v_a_3036_; lean_object* v_b_3037_; 
v_a_3034_ = lean_ctor_get(v_a_2920_, 1);
lean_inc(v_a_3034_);
v_b_3035_ = lean_ctor_get(v_a_2920_, 2);
lean_inc(v_b_3035_);
lean_dec_ref_known(v_a_2920_, 3);
v_a_3036_ = lean_ctor_get(v_b_2921_, 1);
lean_inc(v_a_3036_);
v_b_3037_ = lean_ctor_get(v_b_2921_, 2);
lean_inc(v_b_3037_);
lean_dec_ref_known(v_b_2921_, 3);
v_da1_2929_ = v_a_3034_;
v_da2_2930_ = v_b_3035_;
v_db1_2931_ = v_a_3036_;
v_db2_2932_ = v_b_3037_;
v___y_2933_ = v_a_2922_;
goto v___jp_2928_;
}
else
{
lean_dec_ref_known(v_a_2920_, 3);
lean_dec(v_b_2921_);
v___y_2924_ = v_a_2922_;
goto v___jp_2923_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2923_:
{
uint8_t v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; 
v___x_2925_ = 0;
v___x_2926_ = lean_box(v___x_2925_);
v___x_2927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2926_);
lean_ctor_set(v___x_2927_, 1, v___y_2924_);
return v___x_2927_;
}
v___jp_2928_:
{
lean_object* v___x_2934_; lean_object* v_fst_2935_; uint8_t v___x_2936_; 
v___x_2934_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_da1_2929_, v_db1_2931_, v___y_2933_);
v_fst_2935_ = lean_ctor_get(v___x_2934_, 0);
v___x_2936_ = lean_unbox(v_fst_2935_);
if (v___x_2936_ == 0)
{
lean_dec(v_db2_2932_);
lean_dec(v_da2_2930_);
return v___x_2934_;
}
else
{
lean_object* v_snd_2937_; lean_object* v___x_2938_; 
v_snd_2937_ = lean_ctor_get(v___x_2934_, 1);
lean_inc(v_snd_2937_);
lean_dec_ref(v___x_2934_);
v___x_2938_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_da2_2930_, v_db2_2932_, v_snd_2937_);
return v___x_2938_;
}
}
v___jp_2939_:
{
uint8_t v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; 
v___x_2943_ = lean_string_dec_eq(v_sa_2940_, v_sb_2941_);
lean_dec_ref(v_sb_2941_);
lean_dec_ref(v_sa_2940_);
v___x_2944_ = lean_box(v___x_2943_);
v___x_2945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2945_, 0, v___x_2944_);
lean_ctor_set(v___x_2945_, 1, v___y_2942_);
return v___x_2945_;
}
v___jp_2946_:
{
uint8_t v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2947_ = 0;
v___x_2948_ = lean_box(v___x_2947_);
v___x_2949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
lean_ctor_set(v___x_2949_, 1, v_a_2922_);
return v___x_2949_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(lean_object* v_a_3038_, lean_object* v_b_3039_, lean_object* v_a_3040_){
_start:
{
lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v_cacheKey_3043_; lean_object* v___x_3044_; 
lean_inc(v_a_3038_);
v___x_3041_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_a_3038_);
lean_inc(v_b_3039_);
v___x_3042_ = l_Lean_Fmt_PtrKey_ofKey___redArg(v_b_3039_);
v_cacheKey_3043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_cacheKey_3043_, 0, v___x_3041_);
lean_ctor_set(v_cacheKey_3043_, 1, v___x_3042_);
v___x_3044_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_a_3040_, v_cacheKey_3043_);
if (lean_obj_tag(v___x_3044_) == 1)
{
lean_object* v_val_3045_; lean_object* v___x_3046_; 
lean_dec_ref_known(v_cacheKey_3043_, 2);
lean_dec(v_b_3039_);
lean_dec(v_a_3038_);
v_val_3045_ = lean_ctor_get(v___x_3044_, 0);
lean_inc(v_val_3045_);
lean_dec_ref_known(v___x_3044_, 1);
v___x_3046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3046_, 0, v_val_3045_);
lean_ctor_set(v___x_3046_, 1, v_a_3040_);
return v___x_3046_;
}
else
{
lean_object* v___x_3047_; lean_object* v_fst_3048_; lean_object* v_snd_3049_; lean_object* v___x_3051_; uint8_t v_isShared_3052_; uint8_t v_isSharedCheck_3057_; 
lean_dec(v___x_3044_);
v___x_3047_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_go___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__2(v_a_3038_, v_b_3039_, v_a_3040_);
v_fst_3048_ = lean_ctor_get(v___x_3047_, 0);
v_snd_3049_ = lean_ctor_get(v___x_3047_, 1);
v_isSharedCheck_3057_ = !lean_is_exclusive(v___x_3047_);
if (v_isSharedCheck_3057_ == 0)
{
v___x_3051_ = v___x_3047_;
v_isShared_3052_ = v_isSharedCheck_3057_;
goto v_resetjp_3050_;
}
else
{
lean_inc(v_snd_3049_);
lean_inc(v_fst_3048_);
lean_dec(v___x_3047_);
v___x_3051_ = lean_box(0);
v_isShared_3052_ = v_isSharedCheck_3057_;
goto v_resetjp_3050_;
}
v_resetjp_3050_:
{
lean_object* v___x_3053_; lean_object* v___x_3055_; 
lean_inc(v_fst_3048_);
v___x_3053_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(v_snd_3049_, v_cacheKey_3043_, v_fst_3048_);
if (v_isShared_3052_ == 0)
{
lean_ctor_set(v___x_3051_, 1, v___x_3053_);
v___x_3055_ = v___x_3051_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3056_; 
v_reuseFailAlloc_3056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3056_, 0, v_fst_3048_);
lean_ctor_set(v_reuseFailAlloc_3056_, 1, v___x_3053_);
v___x_3055_ = v_reuseFailAlloc_3056_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
return v___x_3055_;
}
}
}
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0(void){
_start:
{
lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; 
v___x_3058_ = lean_box(0);
v___x_3059_ = lean_unsigned_to_nat(16u);
v___x_3060_ = lean_mk_array(v___x_3059_, v___x_3058_);
return v___x_3060_;
}
}
static lean_object* _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1(void){
_start:
{
lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; 
v___x_3061_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0, &l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0_once, _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__0);
v___x_3062_ = lean_unsigned_to_nat(0u);
v___x_3063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3063_, 0, v___x_3062_);
lean_ctor_set(v___x_3063_, 1, v___x_3061_);
return v___x_3063_;
}
}
LEAN_EXPORT uint8_t l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(lean_object* v_a_3064_, lean_object* v_b_3065_){
_start:
{
lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v_fst_3068_; uint8_t v___x_3069_; 
v___x_3066_ = lean_obj_once(&l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1, &l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1_once, _init_l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___closed__1);
v___x_3067_ = l___private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0(v_a_3064_, v_b_3065_, v___x_3066_);
v_fst_3068_ = lean_ctor_get(v___x_3067_, 0);
lean_inc(v_fst_3068_);
lean_dec_ref(v___x_3067_);
v___x_3069_ = lean_unbox(v_fst_3068_);
lean_dec(v_fst_3068_);
return v___x_3069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0___boxed(lean_object* v_a_3070_, lean_object* v_b_3071_){
_start:
{
uint8_t v_res_3072_; lean_object* v_r_3073_; 
v_res_3072_ = l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(v_a_3070_, v_b_3071_);
v_r_3073_ = lean_box(v_res_3072_);
return v_r_3073_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__3(lean_object* v_x_3074_, lean_object* v_x_3075_){
_start:
{
if (!lean_is_scalar(v_x_3075_))
{
lean_object* v_key_3076_; lean_object* v_value_3077_; lean_object* v_tail_3078_; lean_object* v___x_3079_; 
v_key_3076_ = lean_ctor_get(v_x_3075_, 0);
lean_inc(v_key_3076_);
v_value_3077_ = lean_ctor_get(v_x_3075_, 1);
lean_inc(v_value_3077_);
v_tail_3078_ = lean_ctor_get(v_x_3075_, 2);
lean_inc(v_tail_3078_);
lean_dec_ref_known(v_x_3075_, 3);
v___x_3079_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_x_3074_, v_key_3076_, v_value_3077_);
v_x_3074_ = v___x_3079_;
v_x_3075_ = v_tail_3078_;
goto _start;
}
else
{
return v_x_3074_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(lean_object* v_as_3081_, size_t v_i_3082_, size_t v_stop_3083_, lean_object* v_b_3084_){
_start:
{
uint8_t v___x_3085_; 
v___x_3085_ = lean_usize_dec_eq(v_i_3082_, v_stop_3083_);
if (v___x_3085_ == 0)
{
lean_object* v___x_3086_; lean_object* v___x_3087_; size_t v___x_3088_; size_t v___x_3089_; 
v___x_3086_ = lean_array_uget_borrowed(v_as_3081_, v_i_3082_);
lean_inc(v___x_3086_);
v___x_3087_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__3(v_b_3084_, v___x_3086_);
v___x_3088_ = ((size_t)1ULL);
v___x_3089_ = lean_usize_add(v_i_3082_, v___x_3088_);
v_i_3082_ = v___x_3089_;
v_b_3084_ = v___x_3087_;
goto _start;
}
else
{
return v_b_3084_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4___boxed(lean_object* v_as_3091_, lean_object* v_i_3092_, lean_object* v_stop_3093_, lean_object* v_b_3094_){
_start:
{
size_t v_i_boxed_3095_; size_t v_stop_boxed_3096_; lean_object* v_res_3097_; 
v_i_boxed_3095_ = lean_unbox_usize(v_i_3092_);
lean_dec(v_i_3092_);
v_stop_boxed_3096_ = lean_unbox_usize(v_stop_3093_);
lean_dec(v_stop_3093_);
v_res_3097_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(v_as_3091_, v_i_boxed_3095_, v_stop_boxed_3096_, v_b_3094_);
lean_dec_ref(v_as_3091_);
return v_res_3097_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__1(lean_object* v_x_3098_, lean_object* v_x_3099_){
_start:
{
if (!lean_is_scalar(v_x_3099_))
{
lean_object* v_key_3100_; lean_object* v_value_3101_; lean_object* v_tail_3102_; lean_object* v___x_3103_; 
v_key_3100_ = lean_ctor_get(v_x_3099_, 0);
lean_inc(v_key_3100_);
v_value_3101_ = lean_ctor_get(v_x_3099_, 1);
lean_inc(v_value_3101_);
v_tail_3102_ = lean_ctor_get(v_x_3099_, 2);
lean_inc(v_tail_3102_);
lean_dec_ref_known(v_x_3099_, 3);
v___x_3103_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_x_3098_, v_key_3100_, v_value_3101_);
v_x_3098_ = v___x_3103_;
v_x_3099_ = v_tail_3102_;
goto _start;
}
else
{
return v_x_3098_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(lean_object* v_as_3105_, size_t v_i_3106_, size_t v_stop_3107_, lean_object* v_b_3108_){
_start:
{
uint8_t v___x_3109_; 
v___x_3109_ = lean_usize_dec_eq(v_i_3106_, v_stop_3107_);
if (v___x_3109_ == 0)
{
lean_object* v___x_3110_; lean_object* v___x_3111_; size_t v___x_3112_; size_t v___x_3113_; 
v___x_3110_ = lean_array_uget_borrowed(v_as_3105_, v_i_3106_);
lean_inc(v___x_3110_);
v___x_3111_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__1(v_b_3108_, v___x_3110_);
v___x_3112_ = ((size_t)1ULL);
v___x_3113_ = lean_usize_add(v_i_3106_, v___x_3112_);
v_i_3106_ = v___x_3113_;
v_b_3108_ = v___x_3111_;
goto _start;
}
else
{
return v_b_3108_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2___boxed(lean_object* v_as_3115_, lean_object* v_i_3116_, lean_object* v_stop_3117_, lean_object* v_b_3118_){
_start:
{
size_t v_i_boxed_3119_; size_t v_stop_boxed_3120_; lean_object* v_res_3121_; 
v_i_boxed_3119_ = lean_unbox_usize(v_i_3116_);
lean_dec(v_i_3116_);
v_stop_boxed_3120_ = lean_unbox_usize(v_stop_3117_);
lean_dec(v_stop_3117_);
v_res_3121_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(v_as_3115_, v_i_boxed_3119_, v_stop_boxed_3120_, v_b_3118_);
lean_dec_ref(v_as_3115_);
return v_res_3121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(lean_object* v_a_3122_, lean_object* v___x_3123_, lean_object* v_as_3124_, size_t v_sz_3125_, size_t v_i_3126_, lean_object* v_b_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_){
_start:
{
lean_object* v_a_3131_; lean_object* v_a_3132_; uint8_t v___x_3136_; 
v___x_3136_ = lean_usize_dec_lt(v_i_3126_, v_sz_3125_);
if (v___x_3136_ == 0)
{
lean_object* v___x_3137_; 
lean_dec_ref(v_a_3122_);
v___x_3137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3137_, 0, v_b_3127_);
lean_ctor_set(v___x_3137_, 1, v___y_3129_);
return v___x_3137_;
}
else
{
lean_object* v_a_3138_; lean_object* v___x_3139_; 
lean_dec_ref(v___y_3129_);
v_a_3138_ = lean_array_uget_borrowed(v_as_3124_, v_i_3126_);
lean_inc_ref(v_a_3122_);
lean_inc(v_a_3138_);
v___x_3139_ = l_Lean_Fmt_fmt(v_a_3138_, v___y_3128_, v_a_3122_);
if (lean_ptr_tag(v___x_3139_) == 0)
{
lean_object* v_snd_3140_; lean_object* v_snd_3141_; lean_object* v_a_3142_; lean_object* v_missingFormatters_3143_; lean_object* v_a_3144_; lean_object* v_fst_3145_; lean_object* v___x_3147_; uint8_t v_isShared_3148_; uint8_t v_isSharedCheck_3239_; 
v_snd_3140_ = lean_ctor_get(v_b_3127_, 1);
lean_inc(v_snd_3140_);
v_snd_3141_ = lean_ctor_get(v_snd_3140_, 1);
lean_inc(v_snd_3141_);
v_a_3142_ = lean_ctor_get(v___x_3139_, 1);
lean_inc(v_a_3142_);
v_missingFormatters_3143_ = lean_ctor_get(v_a_3142_, 3);
lean_inc_ref(v_missingFormatters_3143_);
v_a_3144_ = lean_ctor_get(v___x_3139_, 0);
lean_inc(v_a_3144_);
lean_dec_ref_known(v___x_3139_, 2);
v_fst_3145_ = lean_ctor_get(v_b_3127_, 0);
v_isSharedCheck_3239_ = !lean_is_exclusive(v_b_3127_);
if (v_isSharedCheck_3239_ == 0)
{
lean_object* v_unused_3240_; 
v_unused_3240_ = lean_ctor_get(v_b_3127_, 1);
lean_dec(v_unused_3240_);
v___x_3147_ = v_b_3127_;
v_isShared_3148_ = v_isSharedCheck_3239_;
goto v_resetjp_3146_;
}
else
{
lean_inc(v_fst_3145_);
lean_dec(v_b_3127_);
v___x_3147_ = lean_box(0);
v_isShared_3148_ = v_isSharedCheck_3239_;
goto v_resetjp_3146_;
}
v_resetjp_3146_:
{
lean_object* v_fst_3149_; lean_object* v___x_3151_; uint8_t v_isShared_3152_; uint8_t v_isSharedCheck_3237_; 
v_fst_3149_ = lean_ctor_get(v_snd_3140_, 0);
v_isSharedCheck_3237_ = !lean_is_exclusive(v_snd_3140_);
if (v_isSharedCheck_3237_ == 0)
{
lean_object* v_unused_3238_; 
v_unused_3238_ = lean_ctor_get(v_snd_3140_, 1);
lean_dec(v_unused_3238_);
v___x_3151_ = v_snd_3140_;
v_isShared_3152_ = v_isSharedCheck_3237_;
goto v_resetjp_3150_;
}
else
{
lean_inc(v_fst_3149_);
lean_dec(v_snd_3140_);
v___x_3151_ = lean_box(0);
v_isShared_3152_ = v_isSharedCheck_3237_;
goto v_resetjp_3150_;
}
v_resetjp_3150_:
{
lean_object* v_fst_3153_; lean_object* v_snd_3154_; lean_object* v___x_3156_; uint8_t v_isShared_3157_; uint8_t v_isSharedCheck_3236_; 
v_fst_3153_ = lean_ctor_get(v_snd_3141_, 0);
v_snd_3154_ = lean_ctor_get(v_snd_3141_, 1);
v_isSharedCheck_3236_ = !lean_is_exclusive(v_snd_3141_);
if (v_isSharedCheck_3236_ == 0)
{
v___x_3156_ = v_snd_3141_;
v_isShared_3157_ = v_isSharedCheck_3236_;
goto v_resetjp_3155_;
}
else
{
lean_inc(v_snd_3154_);
lean_inc(v_fst_3153_);
lean_dec(v_snd_3141_);
v___x_3156_ = lean_box(0);
v_isShared_3157_ = v_isSharedCheck_3236_;
goto v_resetjp_3155_;
}
v_resetjp_3155_:
{
lean_object* v_partialFormatters_3158_; lean_object* v_buckets_3159_; lean_object* v___x_3161_; uint8_t v_isShared_3162_; uint8_t v_isSharedCheck_3234_; 
v_partialFormatters_3158_ = lean_ctor_get(v_a_3142_, 4);
v_buckets_3159_ = lean_ctor_get(v_missingFormatters_3143_, 1);
v_isSharedCheck_3234_ = !lean_is_exclusive(v_missingFormatters_3143_);
if (v_isSharedCheck_3234_ == 0)
{
lean_object* v_unused_3235_; 
v_unused_3235_ = lean_ctor_get(v_missingFormatters_3143_, 0);
lean_dec(v_unused_3235_);
v___x_3161_ = v_missingFormatters_3143_;
v_isShared_3162_ = v_isSharedCheck_3234_;
goto v_resetjp_3160_;
}
else
{
lean_inc(v_buckets_3159_);
lean_dec(v_missingFormatters_3143_);
v___x_3161_ = lean_box(0);
v_isShared_3162_ = v_isSharedCheck_3234_;
goto v_resetjp_3160_;
}
v_resetjp_3160_:
{
lean_object* v___x_3163_; uint8_t v_areFormattedAlike_3164_; lean_object* v___y_3166_; lean_object* v___y_3167_; lean_object* v___y_3222_; lean_object* v___x_3229_; uint8_t v___x_3230_; 
v___x_3163_ = lean_unsigned_to_nat(0u);
v_areFormattedAlike_3164_ = lean_nat_dec_eq(v___x_3123_, v___x_3163_);
v___x_3229_ = lean_array_get_size(v_buckets_3159_);
v___x_3230_ = lean_nat_dec_lt(v___x_3163_, v___x_3229_);
if (v___x_3230_ == 0)
{
lean_dec_ref(v_buckets_3159_);
v___y_3222_ = v_fst_3153_;
goto v___jp_3221_;
}
else
{
size_t v___x_3231_; size_t v___x_3232_; lean_object* v___x_3233_; 
v___x_3231_ = ((size_t)0ULL);
v___x_3232_ = lean_usize_of_nat(v___x_3229_);
v___x_3233_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__4(v_buckets_3159_, v___x_3231_, v___x_3232_, v_fst_3153_);
lean_dec_ref(v_buckets_3159_);
v___y_3222_ = v___x_3233_;
goto v___jp_3221_;
}
v___jp_3165_:
{
uint8_t v___x_3168_; 
lean_inc(v_a_3144_);
v___x_3168_ = l_Lean_Fmt_TaggedDoc_isRawFallback(v_a_3144_);
if (v___x_3168_ == 0)
{
if (lean_obj_tag(v_fst_3145_) == 1)
{
lean_object* v_val_3169_; lean_object* v_fst_3170_; lean_object* v___x_3172_; uint8_t v_isShared_3173_; uint8_t v_isSharedCheck_3196_; 
lean_del_object(v___x_3161_);
lean_del_object(v___x_3147_);
v_val_3169_ = lean_ctor_get(v_fst_3145_, 0);
lean_inc(v_val_3169_);
v_fst_3170_ = lean_ctor_get(v_val_3169_, 0);
v_isSharedCheck_3196_ = !lean_is_exclusive(v_val_3169_);
if (v_isSharedCheck_3196_ == 0)
{
lean_object* v_unused_3197_; 
v_unused_3197_ = lean_ctor_get(v_val_3169_, 1);
lean_dec(v_unused_3197_);
v___x_3172_ = v_val_3169_;
v_isShared_3173_ = v_isSharedCheck_3196_;
goto v_resetjp_3171_;
}
else
{
lean_inc(v_fst_3170_);
lean_dec(v_val_3169_);
v___x_3172_ = lean_box(0);
v_isShared_3173_ = v_isSharedCheck_3196_;
goto v_resetjp_3171_;
}
v_resetjp_3171_:
{
lean_object* v_doc_3174_; lean_object* v_doc_3175_; uint8_t v___x_3176_; 
v_doc_3174_ = lean_ctor_get(v_a_3144_, 0);
lean_inc(v_doc_3174_);
lean_dec(v_a_3144_);
v_doc_3175_ = lean_ctor_get(v_fst_3170_, 0);
lean_inc(v_doc_3175_);
lean_dec(v_fst_3170_);
v___x_3176_ = l_Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0(v_doc_3174_, v_doc_3175_);
if (v___x_3176_ == 0)
{
lean_object* v___x_3178_; 
lean_dec(v_fst_3149_);
if (v_isShared_3173_ == 0)
{
lean_ctor_set(v___x_3172_, 1, v___y_3167_);
lean_ctor_set(v___x_3172_, 0, v___y_3166_);
v___x_3178_ = v___x_3172_;
goto v_reusejp_3177_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v___y_3166_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v___y_3167_);
v___x_3178_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3177_;
}
v_reusejp_3177_:
{
lean_object* v___x_3179_; lean_object* v___x_3181_; 
v___x_3179_ = lean_box(v___x_3168_);
if (v_isShared_3157_ == 0)
{
lean_ctor_set(v___x_3156_, 1, v___x_3178_);
lean_ctor_set(v___x_3156_, 0, v___x_3179_);
v___x_3181_ = v___x_3156_;
goto v_reusejp_3180_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v___x_3179_);
lean_ctor_set(v_reuseFailAlloc_3185_, 1, v___x_3178_);
v___x_3181_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3180_;
}
v_reusejp_3180_:
{
lean_object* v___x_3183_; 
if (v_isShared_3152_ == 0)
{
lean_ctor_set(v___x_3151_, 1, v___x_3181_);
lean_ctor_set(v___x_3151_, 0, v_fst_3145_);
v___x_3183_ = v___x_3151_;
goto v_reusejp_3182_;
}
else
{
lean_object* v_reuseFailAlloc_3184_; 
v_reuseFailAlloc_3184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3184_, 0, v_fst_3145_);
lean_ctor_set(v_reuseFailAlloc_3184_, 1, v___x_3181_);
v___x_3183_ = v_reuseFailAlloc_3184_;
goto v_reusejp_3182_;
}
v_reusejp_3182_:
{
v_a_3131_ = v___x_3183_;
v_a_3132_ = v_a_3142_;
goto v___jp_3130_;
}
}
}
}
else
{
lean_object* v___x_3188_; 
if (v_isShared_3173_ == 0)
{
lean_ctor_set(v___x_3172_, 1, v___y_3167_);
lean_ctor_set(v___x_3172_, 0, v___y_3166_);
v___x_3188_ = v___x_3172_;
goto v_reusejp_3187_;
}
else
{
lean_object* v_reuseFailAlloc_3195_; 
v_reuseFailAlloc_3195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3195_, 0, v___y_3166_);
lean_ctor_set(v_reuseFailAlloc_3195_, 1, v___y_3167_);
v___x_3188_ = v_reuseFailAlloc_3195_;
goto v_reusejp_3187_;
}
v_reusejp_3187_:
{
lean_object* v___x_3190_; 
if (v_isShared_3157_ == 0)
{
lean_ctor_set(v___x_3156_, 1, v___x_3188_);
lean_ctor_set(v___x_3156_, 0, v_fst_3149_);
v___x_3190_ = v___x_3156_;
goto v_reusejp_3189_;
}
else
{
lean_object* v_reuseFailAlloc_3194_; 
v_reuseFailAlloc_3194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3194_, 0, v_fst_3149_);
lean_ctor_set(v_reuseFailAlloc_3194_, 1, v___x_3188_);
v___x_3190_ = v_reuseFailAlloc_3194_;
goto v_reusejp_3189_;
}
v_reusejp_3189_:
{
lean_object* v___x_3192_; 
if (v_isShared_3152_ == 0)
{
lean_ctor_set(v___x_3151_, 1, v___x_3190_);
lean_ctor_set(v___x_3151_, 0, v_fst_3145_);
v___x_3192_ = v___x_3151_;
goto v_reusejp_3191_;
}
else
{
lean_object* v_reuseFailAlloc_3193_; 
v_reuseFailAlloc_3193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3193_, 0, v_fst_3145_);
lean_ctor_set(v_reuseFailAlloc_3193_, 1, v___x_3190_);
v___x_3192_ = v_reuseFailAlloc_3193_;
goto v_reusejp_3191_;
}
v_reusejp_3191_:
{
v_a_3131_ = v___x_3192_;
v_a_3132_ = v_a_3142_;
goto v___jp_3130_;
}
}
}
}
}
}
else
{
lean_object* v___x_3199_; 
lean_dec(v_fst_3145_);
lean_inc(v_a_3142_);
if (v_isShared_3157_ == 0)
{
lean_ctor_set(v___x_3156_, 1, v_a_3142_);
lean_ctor_set(v___x_3156_, 0, v_a_3144_);
v___x_3199_ = v___x_3156_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3210_; 
v_reuseFailAlloc_3210_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3210_, 0, v_a_3144_);
lean_ctor_set(v_reuseFailAlloc_3210_, 1, v_a_3142_);
v___x_3199_ = v_reuseFailAlloc_3210_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
lean_object* v___x_3200_; lean_object* v___x_3202_; 
v___x_3200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3200_, 0, v___x_3199_);
if (v_isShared_3152_ == 0)
{
lean_ctor_set(v___x_3151_, 1, v___y_3167_);
lean_ctor_set(v___x_3151_, 0, v___y_3166_);
v___x_3202_ = v___x_3151_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v___y_3166_);
lean_ctor_set(v_reuseFailAlloc_3209_, 1, v___y_3167_);
v___x_3202_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
lean_object* v___x_3204_; 
if (v_isShared_3148_ == 0)
{
lean_ctor_set(v___x_3147_, 1, v___x_3202_);
lean_ctor_set(v___x_3147_, 0, v_fst_3149_);
v___x_3204_ = v___x_3147_;
goto v_reusejp_3203_;
}
else
{
lean_object* v_reuseFailAlloc_3208_; 
v_reuseFailAlloc_3208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3208_, 0, v_fst_3149_);
lean_ctor_set(v_reuseFailAlloc_3208_, 1, v___x_3202_);
v___x_3204_ = v_reuseFailAlloc_3208_;
goto v_reusejp_3203_;
}
v_reusejp_3203_:
{
lean_object* v___x_3206_; 
if (v_isShared_3162_ == 0)
{
lean_ctor_set(v___x_3161_, 1, v___x_3204_);
lean_ctor_set(v___x_3161_, 0, v___x_3200_);
v___x_3206_ = v___x_3161_;
goto v_reusejp_3205_;
}
else
{
lean_object* v_reuseFailAlloc_3207_; 
v_reuseFailAlloc_3207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3207_, 0, v___x_3200_);
lean_ctor_set(v_reuseFailAlloc_3207_, 1, v___x_3204_);
v___x_3206_ = v_reuseFailAlloc_3207_;
goto v_reusejp_3205_;
}
v_reusejp_3205_:
{
v_a_3131_ = v___x_3206_;
v_a_3132_ = v_a_3142_;
goto v___jp_3130_;
}
}
}
}
}
}
else
{
lean_object* v___x_3212_; 
lean_del_object(v___x_3161_);
lean_dec(v_fst_3149_);
lean_dec(v_a_3144_);
if (v_isShared_3157_ == 0)
{
lean_ctor_set(v___x_3156_, 1, v___y_3167_);
lean_ctor_set(v___x_3156_, 0, v___y_3166_);
v___x_3212_ = v___x_3156_;
goto v_reusejp_3211_;
}
else
{
lean_object* v_reuseFailAlloc_3220_; 
v_reuseFailAlloc_3220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3220_, 0, v___y_3166_);
lean_ctor_set(v_reuseFailAlloc_3220_, 1, v___y_3167_);
v___x_3212_ = v_reuseFailAlloc_3220_;
goto v_reusejp_3211_;
}
v_reusejp_3211_:
{
lean_object* v___x_3213_; lean_object* v___x_3215_; 
v___x_3213_ = lean_box(v_areFormattedAlike_3164_);
if (v_isShared_3152_ == 0)
{
lean_ctor_set(v___x_3151_, 1, v___x_3212_);
lean_ctor_set(v___x_3151_, 0, v___x_3213_);
v___x_3215_ = v___x_3151_;
goto v_reusejp_3214_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v___x_3213_);
lean_ctor_set(v_reuseFailAlloc_3219_, 1, v___x_3212_);
v___x_3215_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3214_;
}
v_reusejp_3214_:
{
lean_object* v___x_3217_; 
if (v_isShared_3148_ == 0)
{
lean_ctor_set(v___x_3147_, 1, v___x_3215_);
v___x_3217_ = v___x_3147_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v_fst_3145_);
lean_ctor_set(v_reuseFailAlloc_3218_, 1, v___x_3215_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
v_a_3131_ = v___x_3217_;
v_a_3132_ = v_a_3142_;
goto v___jp_3130_;
}
}
}
}
}
v___jp_3221_:
{
lean_object* v_buckets_3223_; lean_object* v___x_3224_; uint8_t v___x_3225_; 
v_buckets_3223_ = lean_ctor_get(v_partialFormatters_3158_, 1);
v___x_3224_ = lean_array_get_size(v_buckets_3223_);
v___x_3225_ = lean_nat_dec_lt(v___x_3163_, v___x_3224_);
if (v___x_3225_ == 0)
{
v___y_3166_ = v___y_3222_;
v___y_3167_ = v_snd_3154_;
goto v___jp_3165_;
}
else
{
size_t v___x_3226_; size_t v___x_3227_; lean_object* v___x_3228_; 
v___x_3226_ = ((size_t)0ULL);
v___x_3227_ = lean_usize_of_nat(v___x_3224_);
v___x_3228_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__2(v_buckets_3223_, v___x_3226_, v___x_3227_, v_snd_3154_);
v___y_3166_ = v___y_3222_;
v___y_3167_ = v___x_3228_;
goto v___jp_3165_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3241_; lean_object* v_a_3242_; lean_object* v___x_3244_; uint8_t v_isShared_3245_; uint8_t v_isSharedCheck_3249_; 
lean_dec_ref(v_b_3127_);
lean_dec_ref(v_a_3122_);
v_a_3241_ = lean_ctor_get(v___x_3139_, 0);
v_a_3242_ = lean_ctor_get(v___x_3139_, 1);
v_isSharedCheck_3249_ = !lean_is_exclusive(v___x_3139_);
if (v_isSharedCheck_3249_ == 0)
{
v___x_3244_ = v___x_3139_;
v_isShared_3245_ = v_isSharedCheck_3249_;
goto v_resetjp_3243_;
}
else
{
lean_inc(v_a_3242_);
lean_inc(v_a_3241_);
lean_dec(v___x_3139_);
v___x_3244_ = lean_box(0);
v_isShared_3245_ = v_isSharedCheck_3249_;
goto v_resetjp_3243_;
}
v_resetjp_3243_:
{
lean_object* v___x_3247_; 
if (v_isShared_3245_ == 0)
{
v___x_3247_ = v___x_3244_;
goto v_reusejp_3246_;
}
else
{
lean_object* v_reuseFailAlloc_3248_; 
v_reuseFailAlloc_3248_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3248_, 0, v_a_3241_);
lean_ctor_set(v_reuseFailAlloc_3248_, 1, v_a_3242_);
v___x_3247_ = v_reuseFailAlloc_3248_;
goto v_reusejp_3246_;
}
v_reusejp_3246_:
{
return v___x_3247_;
}
}
}
}
v___jp_3130_:
{
size_t v___x_3133_; size_t v___x_3134_; 
v___x_3133_ = ((size_t)1ULL);
v___x_3134_ = lean_usize_add(v_i_3126_, v___x_3133_);
v_i_3126_ = v___x_3134_;
v_b_3127_ = v_a_3131_;
v___y_3129_ = v_a_3132_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5___boxed(lean_object* v_a_3250_, lean_object* v___x_3251_, lean_object* v_as_3252_, lean_object* v_sz_3253_, lean_object* v_i_3254_, lean_object* v_b_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_){
_start:
{
size_t v_sz_boxed_3258_; size_t v_i_boxed_3259_; lean_object* v_res_3260_; 
v_sz_boxed_3258_ = lean_unbox_usize(v_sz_3253_);
lean_dec(v_sz_3253_);
v_i_boxed_3259_ = lean_unbox_usize(v_i_3254_);
lean_dec(v_i_3254_);
v_res_3260_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(v_a_3250_, v___x_3251_, v_as_3252_, v_sz_boxed_3258_, v_i_boxed_3259_, v_b_3255_, v___y_3256_, v___y_3257_);
lean_dec_ref(v___y_3256_);
lean_dec_ref(v_as_3252_);
lean_dec(v___x_3251_);
return v_res_3260_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(size_t v_sz_3261_, size_t v_i_3262_, lean_object* v_bs_3263_){
_start:
{
uint8_t v___x_3264_; 
v___x_3264_ = lean_usize_dec_lt(v_i_3262_, v_sz_3261_);
if (v___x_3264_ == 0)
{
return v_bs_3263_;
}
else
{
lean_object* v_v_3265_; lean_object* v___x_3266_; lean_object* v_bs_x27_3267_; lean_object* v___x_3268_; size_t v___x_3269_; size_t v___x_3270_; lean_object* v___x_3271_; 
v_v_3265_ = lean_array_uget(v_bs_3263_, v_i_3262_);
v___x_3266_ = lean_unsigned_to_nat(0u);
v_bs_x27_3267_ = lean_array_uset(v_bs_3263_, v_i_3262_, v___x_3266_);
v___x_3268_ = l_Lean_Syntax_getKind(v_v_3265_);
v___x_3269_ = ((size_t)1ULL);
v___x_3270_ = lean_usize_add(v_i_3262_, v___x_3269_);
v___x_3271_ = lean_array_uset(v_bs_x27_3267_, v_i_3262_, v___x_3268_);
v_i_3262_ = v___x_3270_;
v_bs_3263_ = v___x_3271_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6___boxed(lean_object* v_sz_3273_, lean_object* v_i_3274_, lean_object* v_bs_3275_){
_start:
{
size_t v_sz_boxed_3276_; size_t v_i_boxed_3277_; lean_object* v_res_3278_; 
v_sz_boxed_3276_ = lean_unbox_usize(v_sz_3273_);
lean_dec(v_sz_3273_);
v_i_boxed_3277_ = lean_unbox_usize(v_i_3274_);
lean_dec(v_i_3274_);
v_res_3278_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(v_sz_boxed_3276_, v_i_boxed_3277_, v_bs_3275_);
return v_res_3278_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode(lean_object* v_choiceStx_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_){
_start:
{
lean_object* v___x_3282_; lean_object* v___x_3283_; uint8_t v_areFormattedAlike_3284_; 
v___x_3282_ = l_Lean_Syntax_getNumArgs(v_choiceStx_3279_);
v___x_3283_ = lean_unsigned_to_nat(0u);
v_areFormattedAlike_3284_ = lean_nat_dec_eq(v___x_3282_, v___x_3283_);
if (v_areFormattedAlike_3284_ == 0)
{
lean_object* v_toBacktrackableState_3285_; lean_object* v_shareCommonState_3286_; lean_object* v_freshTagId_3287_; lean_object* v_missingFormatters_3288_; lean_object* v_partialFormatters_3289_; lean_object* v_missingChoiceResolutions_3290_; uint8_t v_areFormattedAlike_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; size_t v_sz_3298_; size_t v___x_3299_; lean_object* v___x_3300_; 
v_toBacktrackableState_3285_ = lean_ctor_get(v_a_3281_, 0);
lean_inc_ref(v_toBacktrackableState_3285_);
v_shareCommonState_3286_ = lean_ctor_get(v_a_3281_, 1);
lean_inc(v_shareCommonState_3286_);
v_freshTagId_3287_ = lean_ctor_get(v_a_3281_, 2);
lean_inc(v_freshTagId_3287_);
v_missingFormatters_3288_ = lean_ctor_get(v_a_3281_, 3);
v_partialFormatters_3289_ = lean_ctor_get(v_a_3281_, 4);
v_missingChoiceResolutions_3290_ = lean_ctor_get(v_a_3281_, 5);
lean_inc_ref(v_missingChoiceResolutions_3290_);
v_areFormattedAlike_3291_ = 1;
v___x_3292_ = lean_box(0);
v___x_3293_ = l_Lean_Syntax_getArgs(v_choiceStx_3279_);
lean_inc_ref(v_partialFormatters_3289_);
lean_inc_ref(v_missingFormatters_3288_);
v___x_3294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3294_, 0, v_missingFormatters_3288_);
lean_ctor_set(v___x_3294_, 1, v_partialFormatters_3289_);
v___x_3295_ = lean_box(v_areFormattedAlike_3291_);
v___x_3296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3296_, 0, v___x_3295_);
lean_ctor_set(v___x_3296_, 1, v___x_3294_);
v___x_3297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3297_, 0, v___x_3292_);
lean_ctor_set(v___x_3297_, 1, v___x_3296_);
v_sz_3298_ = lean_array_size(v___x_3293_);
v___x_3299_ = ((size_t)0ULL);
lean_inc_ref(v_a_3281_);
v___x_3300_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__5(v_a_3281_, v___x_3282_, v___x_3293_, v_sz_3298_, v___x_3299_, v___x_3297_, v_a_3280_, v_a_3281_);
lean_dec(v___x_3282_);
if (lean_ptr_tag(v___x_3300_) == 0)
{
lean_object* v_a_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3350_; 
v_a_3301_ = lean_ctor_get(v___x_3300_, 0);
v_isSharedCheck_3350_ = !lean_is_exclusive(v___x_3300_);
if (v_isSharedCheck_3350_ == 0)
{
lean_object* v_unused_3351_; 
v_unused_3351_ = lean_ctor_get(v___x_3300_, 1);
lean_dec(v_unused_3351_);
v___x_3303_ = v___x_3300_;
v_isShared_3304_ = v_isSharedCheck_3350_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_a_3301_);
lean_dec(v___x_3300_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3350_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v_snd_3305_; lean_object* v_snd_3306_; lean_object* v_fst_3307_; lean_object* v_fst_3308_; lean_object* v_fst_3309_; lean_object* v_snd_3310_; lean_object* v___y_3312_; uint8_t v___x_3343_; 
v_snd_3305_ = lean_ctor_get(v_a_3301_, 1);
lean_inc(v_snd_3305_);
v_snd_3306_ = lean_ctor_get(v_snd_3305_, 1);
lean_inc(v_snd_3306_);
v_fst_3307_ = lean_ctor_get(v_a_3301_, 0);
lean_inc(v_fst_3307_);
lean_dec(v_a_3301_);
v_fst_3308_ = lean_ctor_get(v_snd_3305_, 0);
lean_inc(v_fst_3308_);
lean_dec(v_snd_3305_);
v_fst_3309_ = lean_ctor_get(v_snd_3306_, 0);
lean_inc(v_fst_3309_);
v_snd_3310_ = lean_ctor_get(v_snd_3306_, 1);
lean_inc(v_snd_3310_);
lean_dec(v_snd_3306_);
v___x_3343_ = lean_unbox(v_fst_3308_);
lean_dec(v_fst_3308_);
if (v___x_3343_ == 0)
{
lean_dec(v_fst_3307_);
lean_del_object(v___x_3303_);
v___y_3312_ = v_a_3280_;
goto v___jp_3311_;
}
else
{
if (lean_obj_tag(v_fst_3307_) == 1)
{
lean_object* v_val_3344_; lean_object* v_fst_3345_; lean_object* v_snd_3346_; lean_object* v___x_3348_; 
lean_dec(v_snd_3310_);
lean_dec(v_fst_3309_);
lean_dec_ref(v___x_3293_);
lean_dec_ref(v_missingChoiceResolutions_3290_);
lean_dec(v_freshTagId_3287_);
lean_dec(v_shareCommonState_3286_);
lean_dec_ref(v_toBacktrackableState_3285_);
lean_dec(v_choiceStx_3279_);
v_val_3344_ = lean_ctor_get(v_fst_3307_, 0);
lean_inc(v_val_3344_);
lean_dec_ref_known(v_fst_3307_, 1);
v_fst_3345_ = lean_ctor_get(v_val_3344_, 0);
lean_inc(v_fst_3345_);
v_snd_3346_ = lean_ctor_get(v_val_3344_, 1);
lean_inc(v_snd_3346_);
lean_dec(v_val_3344_);
if (v_isShared_3304_ == 0)
{
lean_ctor_set(v___x_3303_, 1, v_snd_3346_);
lean_ctor_set(v___x_3303_, 0, v_fst_3345_);
v___x_3348_ = v___x_3303_;
goto v_reusejp_3347_;
}
else
{
lean_object* v_reuseFailAlloc_3349_; 
v_reuseFailAlloc_3349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3349_, 0, v_fst_3345_);
lean_ctor_set(v_reuseFailAlloc_3349_, 1, v_snd_3346_);
v___x_3348_ = v_reuseFailAlloc_3349_;
goto v_reusejp_3347_;
}
v_reusejp_3347_:
{
return v___x_3348_;
}
}
else
{
lean_dec(v_fst_3307_);
lean_del_object(v___x_3303_);
v___y_3312_ = v_a_3280_;
goto v___jp_3311_;
}
}
v___jp_3311_:
{
lean_object* v___x_3313_; lean_object* v___x_3314_; 
v___x_3313_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3313_, 0, v_toBacktrackableState_3285_);
lean_ctor_set(v___x_3313_, 1, v_shareCommonState_3286_);
lean_ctor_set(v___x_3313_, 2, v_freshTagId_3287_);
lean_ctor_set(v___x_3313_, 3, v_fst_3309_);
lean_ctor_set(v___x_3313_, 4, v_snd_3310_);
lean_ctor_set(v___x_3313_, 5, v_missingChoiceResolutions_3290_);
lean_inc(v_choiceStx_3279_);
v___x_3314_ = l_Lean_Fmt_fmtRaw(v_areFormattedAlike_3291_, v_choiceStx_3279_, v___y_3312_, v___x_3313_);
if (lean_ptr_tag(v___x_3314_) == 0)
{
lean_object* v_a_3315_; lean_object* v_a_3316_; lean_object* v___x_3317_; 
v_a_3315_ = lean_ctor_get(v___x_3314_, 0);
v_a_3316_ = lean_ctor_get(v___x_3314_, 1);
lean_inc(v_a_3316_);
v___x_3317_ = l_Lean_Syntax_getRange_x3f(v_choiceStx_3279_, v_areFormattedAlike_3284_);
lean_dec(v_choiceStx_3279_);
if (lean_obj_tag(v___x_3317_) == 1)
{
lean_object* v___x_3319_; uint8_t v_isShared_3320_; uint8_t v_isSharedCheck_3340_; 
lean_inc(v_a_3315_);
v_isSharedCheck_3340_ = !lean_is_exclusive(v___x_3314_);
if (v_isSharedCheck_3340_ == 0)
{
lean_object* v_unused_3341_; lean_object* v_unused_3342_; 
v_unused_3341_ = lean_ctor_get(v___x_3314_, 1);
lean_dec(v_unused_3341_);
v_unused_3342_ = lean_ctor_get(v___x_3314_, 0);
lean_dec(v_unused_3342_);
v___x_3319_ = v___x_3314_;
v_isShared_3320_ = v_isSharedCheck_3340_;
goto v_resetjp_3318_;
}
else
{
lean_dec(v___x_3314_);
v___x_3319_ = lean_box(0);
v_isShared_3320_ = v_isSharedCheck_3340_;
goto v_resetjp_3318_;
}
v_resetjp_3318_:
{
lean_object* v_val_3321_; lean_object* v_toBacktrackableState_3322_; lean_object* v_shareCommonState_3323_; lean_object* v_freshTagId_3324_; lean_object* v_missingFormatters_3325_; lean_object* v_partialFormatters_3326_; lean_object* v_missingChoiceResolutions_3327_; lean_object* v___x_3329_; uint8_t v_isShared_3330_; uint8_t v_isSharedCheck_3339_; 
v_val_3321_ = lean_ctor_get(v___x_3317_, 0);
lean_inc(v_val_3321_);
lean_dec_ref_known(v___x_3317_, 1);
v_toBacktrackableState_3322_ = lean_ctor_get(v_a_3316_, 0);
v_shareCommonState_3323_ = lean_ctor_get(v_a_3316_, 1);
v_freshTagId_3324_ = lean_ctor_get(v_a_3316_, 2);
v_missingFormatters_3325_ = lean_ctor_get(v_a_3316_, 3);
v_partialFormatters_3326_ = lean_ctor_get(v_a_3316_, 4);
v_missingChoiceResolutions_3327_ = lean_ctor_get(v_a_3316_, 5);
v_isSharedCheck_3339_ = !lean_is_exclusive(v_a_3316_);
if (v_isSharedCheck_3339_ == 0)
{
v___x_3329_ = v_a_3316_;
v_isShared_3330_ = v_isSharedCheck_3339_;
goto v_resetjp_3328_;
}
else
{
lean_inc(v_missingChoiceResolutions_3327_);
lean_inc(v_partialFormatters_3326_);
lean_inc(v_missingFormatters_3325_);
lean_inc(v_freshTagId_3324_);
lean_inc(v_shareCommonState_3323_);
lean_inc(v_toBacktrackableState_3322_);
lean_dec(v_a_3316_);
v___x_3329_ = lean_box(0);
v_isShared_3330_ = v_isSharedCheck_3339_;
goto v_resetjp_3328_;
}
v_resetjp_3328_:
{
lean_object* v___x_3331_; lean_object* v___x_3332_; lean_object* v___x_3334_; 
v___x_3331_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__6(v_sz_3298_, v___x_3299_, v___x_3293_);
v___x_3332_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Fmt_fmtWith_spec__0___redArg(v_missingChoiceResolutions_3327_, v_val_3321_, v___x_3331_);
if (v_isShared_3330_ == 0)
{
lean_ctor_set(v___x_3329_, 5, v___x_3332_);
v___x_3334_ = v___x_3329_;
goto v_reusejp_3333_;
}
else
{
lean_object* v_reuseFailAlloc_3338_; 
v_reuseFailAlloc_3338_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3338_, 0, v_toBacktrackableState_3322_);
lean_ctor_set(v_reuseFailAlloc_3338_, 1, v_shareCommonState_3323_);
lean_ctor_set(v_reuseFailAlloc_3338_, 2, v_freshTagId_3324_);
lean_ctor_set(v_reuseFailAlloc_3338_, 3, v_missingFormatters_3325_);
lean_ctor_set(v_reuseFailAlloc_3338_, 4, v_partialFormatters_3326_);
lean_ctor_set(v_reuseFailAlloc_3338_, 5, v___x_3332_);
v___x_3334_ = v_reuseFailAlloc_3338_;
goto v_reusejp_3333_;
}
v_reusejp_3333_:
{
lean_object* v___x_3336_; 
if (v_isShared_3320_ == 0)
{
lean_ctor_set(v___x_3319_, 1, v___x_3334_);
v___x_3336_ = v___x_3319_;
goto v_reusejp_3335_;
}
else
{
lean_object* v_reuseFailAlloc_3337_; 
v_reuseFailAlloc_3337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3337_, 0, v_a_3315_);
lean_ctor_set(v_reuseFailAlloc_3337_, 1, v___x_3334_);
v___x_3336_ = v_reuseFailAlloc_3337_;
goto v_reusejp_3335_;
}
v_reusejp_3335_:
{
return v___x_3336_;
}
}
}
}
}
else
{
lean_dec(v___x_3317_);
lean_dec(v_a_3316_);
lean_dec_ref(v___x_3293_);
return v___x_3314_;
}
}
else
{
lean_dec_ref(v___x_3293_);
lean_dec(v_choiceStx_3279_);
return v___x_3314_;
}
}
}
}
else
{
lean_object* v_a_3352_; lean_object* v_a_3353_; lean_object* v___x_3355_; uint8_t v_isShared_3356_; uint8_t v_isSharedCheck_3360_; 
lean_dec_ref(v___x_3293_);
lean_dec_ref(v_missingChoiceResolutions_3290_);
lean_dec(v_freshTagId_3287_);
lean_dec(v_shareCommonState_3286_);
lean_dec_ref(v_toBacktrackableState_3285_);
lean_dec(v_choiceStx_3279_);
v_a_3352_ = lean_ctor_get(v___x_3300_, 0);
v_a_3353_ = lean_ctor_get(v___x_3300_, 1);
v_isSharedCheck_3360_ = !lean_is_exclusive(v___x_3300_);
if (v_isSharedCheck_3360_ == 0)
{
v___x_3355_ = v___x_3300_;
v_isShared_3356_ = v_isSharedCheck_3360_;
goto v_resetjp_3354_;
}
else
{
lean_inc(v_a_3353_);
lean_inc(v_a_3352_);
lean_dec(v___x_3300_);
v___x_3355_ = lean_box(0);
v_isShared_3356_ = v_isSharedCheck_3360_;
goto v_resetjp_3354_;
}
v_resetjp_3354_:
{
lean_object* v___x_3358_; 
if (v_isShared_3356_ == 0)
{
v___x_3358_ = v___x_3355_;
goto v_reusejp_3357_;
}
else
{
lean_object* v_reuseFailAlloc_3359_; 
v_reuseFailAlloc_3359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3359_, 0, v_a_3352_);
lean_ctor_set(v_reuseFailAlloc_3359_, 1, v_a_3353_);
v___x_3358_ = v_reuseFailAlloc_3359_;
goto v_reusejp_3357_;
}
v_reusejp_3357_:
{
return v___x_3358_;
}
}
}
}
else
{
lean_object* v___x_3361_; lean_object* v___x_3362_; 
lean_dec(v___x_3282_);
v___x_3361_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__4));
v___x_3362_ = l_Lean_Fmt_TaggedDoc_text___redArg(v___x_3361_, v_choiceStx_3279_, v_a_3281_);
lean_dec(v_choiceStx_3279_);
return v___x_3362_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode___boxed(lean_object* v_choiceStx_3363_, lean_object* v_a_3364_, lean_object* v_a_3365_){
_start:
{
lean_object* v_res_3366_; 
v_res_3366_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode(v_choiceStx_3363_, v_a_3364_, v_a_3365_);
lean_dec_ref(v_a_3364_);
return v_res_3366_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3367_, lean_object* v_m_3368_, lean_object* v_a_3369_){
_start:
{
lean_object* v___x_3370_; 
v___x_3370_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___redArg(v_m_3368_, v_a_3369_);
return v___x_3370_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3371_, lean_object* v_m_3372_, lean_object* v_a_3373_){
_start:
{
lean_object* v_res_3374_; 
v_res_3374_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1(v_00_u03b2_3371_, v_m_3372_, v_a_3373_);
lean_dec_ref(v_a_3373_);
lean_dec_ref(v_m_3372_);
return v_res_3374_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_3375_, lean_object* v_m_3376_, lean_object* v_a_3377_, lean_object* v_b_3378_){
_start:
{
lean_object* v___x_3379_; 
v___x_3379_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3___redArg(v_m_3376_, v_a_3377_, v_b_3378_);
return v___x_3379_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8(lean_object* v_00_u03b2_3380_, lean_object* v_a_3381_, lean_object* v_x_3382_){
_start:
{
lean_object* v___x_3383_; 
v___x_3383_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___redArg(v_a_3381_, v_x_3382_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8___boxed(lean_object* v_00_u03b2_3384_, lean_object* v_a_3385_, lean_object* v_x_3386_){
_start:
{
lean_object* v_res_3387_; 
v_res_3387_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__1_spec__8(v_00_u03b2_3384_, v_a_3385_, v_x_3386_);
lean_dec(v_x_3386_);
lean_dec_ref(v_a_3385_);
return v_res_3387_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11(lean_object* v_00_u03b2_3388_, lean_object* v_a_3389_, lean_object* v_x_3390_){
_start:
{
uint8_t v___x_3391_; 
v___x_3391_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___redArg(v_a_3389_, v_x_3390_);
return v___x_3391_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11___boxed(lean_object* v_00_u03b2_3392_, lean_object* v_a_3393_, lean_object* v_x_3394_){
_start:
{
uint8_t v_res_3395_; lean_object* v_r_3396_; 
v_res_3395_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__11(v_00_u03b2_3392_, v_a_3393_, v_x_3394_);
lean_dec(v_x_3394_);
lean_dec_ref(v_a_3393_);
v_r_3396_ = lean_box(v_res_3395_);
return v_r_3396_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12(lean_object* v_00_u03b2_3397_, lean_object* v_data_3398_){
_start:
{
lean_object* v___x_3399_; 
v___x_3399_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12___redArg(v_data_3398_);
return v___x_3399_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13(lean_object* v_00_u03b2_3400_, lean_object* v_a_3401_, lean_object* v_b_3402_, lean_object* v_x_3403_){
_start:
{
lean_object* v___x_3404_; 
v___x_3404_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__13___redArg(v_a_3401_, v_b_3402_, v_x_3403_);
return v___x_3404_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14(lean_object* v_00_u03b2_3405_, lean_object* v_i_3406_, lean_object* v_source_3407_, lean_object* v_target_3408_){
_start:
{
lean_object* v___x_3409_; 
v___x_3409_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14___redArg(v_i_3406_, v_source_3407_, v_target_3408_);
return v___x_3409_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15(lean_object* v_00_u03b2_3410_, lean_object* v_x_3411_, lean_object* v_x_3412_){
_start:
{
lean_object* v___x_3413_; 
v___x_3413_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Fmt_Core_Basic_0__Lean_Fmt_Doc_beq_goMemoized___at___00Lean_Fmt_Doc_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode_spec__0_spec__0_spec__3_spec__12_spec__14_spec__15___redArg(v_x_3411_, v_x_3412_);
return v___x_3413_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(size_t v_sz_3414_, size_t v_i_3415_, lean_object* v_bs_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
uint8_t v___x_3419_; 
v___x_3419_ = lean_usize_dec_lt(v_i_3415_, v_sz_3414_);
if (v___x_3419_ == 0)
{
lean_object* v___x_3420_; 
v___x_3420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3420_, 0, v_bs_3416_);
lean_ctor_set(v___x_3420_, 1, v___y_3418_);
return v___x_3420_;
}
else
{
lean_object* v_v_3421_; lean_object* v___x_3422_; 
v_v_3421_ = lean_array_uget_borrowed(v_bs_3416_, v_i_3415_);
lean_inc(v_v_3421_);
v___x_3422_ = l_Lean_Fmt_fmt(v_v_3421_, v___y_3417_, v___y_3418_);
if (lean_ptr_tag(v___x_3422_) == 0)
{
lean_object* v_a_3423_; lean_object* v_a_3424_; lean_object* v___x_3425_; lean_object* v_bs_x27_3426_; size_t v___x_3427_; size_t v___x_3428_; lean_object* v___x_3429_; 
v_a_3423_ = lean_ctor_get(v___x_3422_, 0);
lean_inc(v_a_3423_);
v_a_3424_ = lean_ctor_get(v___x_3422_, 1);
lean_inc(v_a_3424_);
lean_dec_ref_known(v___x_3422_, 2);
v___x_3425_ = lean_unsigned_to_nat(0u);
v_bs_x27_3426_ = lean_array_uset(v_bs_3416_, v_i_3415_, v___x_3425_);
v___x_3427_ = ((size_t)1ULL);
v___x_3428_ = lean_usize_add(v_i_3415_, v___x_3427_);
v___x_3429_ = lean_array_uset(v_bs_x27_3426_, v_i_3415_, v_a_3423_);
v_i_3415_ = v___x_3428_;
v_bs_3416_ = v___x_3429_;
v___y_3418_ = v_a_3424_;
goto _start;
}
else
{
lean_object* v_a_3431_; lean_object* v_a_3432_; lean_object* v___x_3434_; uint8_t v_isShared_3435_; uint8_t v_isSharedCheck_3439_; 
lean_dec_ref(v_bs_3416_);
v_a_3431_ = lean_ctor_get(v___x_3422_, 0);
v_a_3432_ = lean_ctor_get(v___x_3422_, 1);
v_isSharedCheck_3439_ = !lean_is_exclusive(v___x_3422_);
if (v_isSharedCheck_3439_ == 0)
{
v___x_3434_ = v___x_3422_;
v_isShared_3435_ = v_isSharedCheck_3439_;
goto v_resetjp_3433_;
}
else
{
lean_inc(v_a_3432_);
lean_inc(v_a_3431_);
lean_dec(v___x_3422_);
v___x_3434_ = lean_box(0);
v_isShared_3435_ = v_isSharedCheck_3439_;
goto v_resetjp_3433_;
}
v_resetjp_3433_:
{
lean_object* v___x_3437_; 
if (v_isShared_3435_ == 0)
{
v___x_3437_ = v___x_3434_;
goto v_reusejp_3436_;
}
else
{
lean_object* v_reuseFailAlloc_3438_; 
v_reuseFailAlloc_3438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3438_, 0, v_a_3431_);
lean_ctor_set(v_reuseFailAlloc_3438_, 1, v_a_3432_);
v___x_3437_ = v_reuseFailAlloc_3438_;
goto v_reusejp_3436_;
}
v_reusejp_3436_:
{
return v___x_3437_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1___boxed(lean_object* v_sz_3440_, lean_object* v_i_3441_, lean_object* v_bs_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_){
_start:
{
size_t v_sz_boxed_3445_; size_t v_i_boxed_3446_; lean_object* v_res_3447_; 
v_sz_boxed_3445_ = lean_unbox_usize(v_sz_3440_);
lean_dec(v_sz_3440_);
v_i_boxed_3446_ = lean_unbox_usize(v_i_3441_);
lean_dec(v_i_3441_);
v_res_3447_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_boxed_3445_, v_i_boxed_3446_, v_bs_3442_, v___y_3443_, v___y_3444_);
lean_dec_ref(v___y_3443_);
return v_res_3447_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_3448_, lean_object* v_x_3449_){
_start:
{
if (!lean_is_scalar(v_x_3449_))
{
lean_object* v_key_3450_; lean_object* v_value_3451_; lean_object* v_tail_3452_; lean_object* v___x_3454_; uint8_t v_isShared_3455_; uint8_t v_isSharedCheck_3478_; 
v_key_3450_ = lean_ctor_get(v_x_3449_, 0);
v_value_3451_ = lean_ctor_get(v_x_3449_, 1);
v_tail_3452_ = lean_ctor_get(v_x_3449_, 2);
v_isSharedCheck_3478_ = !lean_is_exclusive(v_x_3449_);
if (v_isSharedCheck_3478_ == 0)
{
v___x_3454_ = v_x_3449_;
v_isShared_3455_ = v_isSharedCheck_3478_;
goto v_resetjp_3453_;
}
else
{
lean_inc(v_tail_3452_);
lean_inc(v_value_3451_);
lean_inc(v_key_3450_);
lean_dec(v_x_3449_);
v___x_3454_ = lean_box(0);
v_isShared_3455_ = v_isSharedCheck_3478_;
goto v_resetjp_3453_;
}
v_resetjp_3453_:
{
lean_object* v___x_3456_; uint64_t v___y_3458_; 
v___x_3456_ = lean_array_get_size(v_x_3448_);
if (lean_obj_tag(v_key_3450_) == 0)
{
uint64_t v___x_3476_; 
v___x_3476_ = 1723ULL;
v___y_3458_ = v___x_3476_;
goto v___jp_3457_;
}
else
{
uint64_t v_hash_3477_; 
v_hash_3477_ = lean_ctor_get_uint64(v_key_3450_, sizeof(void*)*2);
v___y_3458_ = v_hash_3477_;
goto v___jp_3457_;
}
v___jp_3457_:
{
uint64_t v___x_3459_; uint64_t v___x_3460_; uint64_t v_fold_3461_; uint64_t v___x_3462_; uint64_t v___x_3463_; uint64_t v___x_3464_; size_t v___x_3465_; size_t v___x_3466_; size_t v___x_3467_; size_t v___x_3468_; size_t v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3472_; 
v___x_3459_ = 32ULL;
v___x_3460_ = lean_uint64_shift_right(v___y_3458_, v___x_3459_);
v_fold_3461_ = lean_uint64_xor(v___y_3458_, v___x_3460_);
v___x_3462_ = 16ULL;
v___x_3463_ = lean_uint64_shift_right(v_fold_3461_, v___x_3462_);
v___x_3464_ = lean_uint64_xor(v_fold_3461_, v___x_3463_);
v___x_3465_ = lean_uint64_to_usize(v___x_3464_);
v___x_3466_ = lean_usize_of_nat(v___x_3456_);
v___x_3467_ = ((size_t)1ULL);
v___x_3468_ = lean_usize_sub(v___x_3466_, v___x_3467_);
v___x_3469_ = lean_usize_land(v___x_3465_, v___x_3468_);
v___x_3470_ = lean_array_uget_borrowed(v_x_3448_, v___x_3469_);
lean_inc(v___x_3470_);
if (v_isShared_3455_ == 0)
{
lean_ctor_set(v___x_3454_, 2, v___x_3470_);
v___x_3472_ = v___x_3454_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3475_; 
v_reuseFailAlloc_3475_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3475_, 0, v_key_3450_);
lean_ctor_set(v_reuseFailAlloc_3475_, 1, v_value_3451_);
lean_ctor_set(v_reuseFailAlloc_3475_, 2, v___x_3470_);
v___x_3472_ = v_reuseFailAlloc_3475_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
lean_object* v___x_3473_; 
v___x_3473_ = lean_array_uset(v_x_3448_, v___x_3469_, v___x_3472_);
v_x_3448_ = v___x_3473_;
v_x_3449_ = v_tail_3452_;
goto _start;
}
}
}
}
else
{
return v_x_3448_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(lean_object* v_i_3479_, lean_object* v_source_3480_, lean_object* v_target_3481_){
_start:
{
lean_object* v___x_3482_; uint8_t v___x_3483_; 
v___x_3482_ = lean_array_get_size(v_source_3480_);
v___x_3483_ = lean_nat_dec_lt(v_i_3479_, v___x_3482_);
if (v___x_3483_ == 0)
{
lean_dec_ref(v_source_3480_);
lean_dec(v_i_3479_);
return v_target_3481_;
}
else
{
lean_object* v_xs_3484_; lean_object* v_es_3485_; lean_object* v___x_3486_; lean_object* v_source_3487_; lean_object* v_target_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; 
v_xs_3484_ = lean_ensure_exclusive_array(v_source_3480_);
v_es_3485_ = lean_array_fget_borrowed(v_xs_3484_, v_i_3479_);
v___x_3486_ = lean_box(0);
v_source_3487_ = lean_array_fset_exclusive_no_dec(v_xs_3484_, v_i_3479_, v___x_3486_);
v_target_3488_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(v_target_3481_, v_es_3485_);
v___x_3489_ = lean_unsigned_to_nat(1u);
v___x_3490_ = lean_nat_add(v_i_3479_, v___x_3489_);
lean_dec(v_i_3479_);
v_i_3479_ = v___x_3490_;
v_source_3480_ = v_source_3487_;
v_target_3481_ = v_target_3488_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(lean_object* v_data_3492_){
_start:
{
lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v_nbuckets_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; 
v___x_3493_ = lean_array_get_size(v_data_3492_);
v___x_3494_ = lean_unsigned_to_nat(2u);
v_nbuckets_3495_ = lean_nat_mul(v___x_3493_, v___x_3494_);
v___x_3496_ = lean_unsigned_to_nat(0u);
v___x_3497_ = lean_box(0);
v___x_3498_ = lean_mk_array(v_nbuckets_3495_, v___x_3497_);
v___x_3499_ = lean_array_propagate_mark(v_data_3492_, v___x_3498_);
v___x_3500_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(v___x_3496_, v_data_3492_, v___x_3499_);
return v___x_3500_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(lean_object* v_m_3501_, lean_object* v_a_3502_, lean_object* v_b_3503_){
_start:
{
lean_object* v_size_3504_; lean_object* v_buckets_3505_; lean_object* v___x_3506_; uint64_t v___y_3508_; 
v_size_3504_ = lean_ctor_get(v_m_3501_, 0);
v_buckets_3505_ = lean_ctor_get(v_m_3501_, 1);
v___x_3506_ = lean_array_get_size(v_buckets_3505_);
if (lean_obj_tag(v_a_3502_) == 0)
{
uint64_t v___x_3545_; 
v___x_3545_ = 1723ULL;
v___y_3508_ = v___x_3545_;
goto v___jp_3507_;
}
else
{
uint64_t v_hash_3546_; 
v_hash_3546_ = lean_ctor_get_uint64(v_a_3502_, sizeof(void*)*2);
v___y_3508_ = v_hash_3546_;
goto v___jp_3507_;
}
v___jp_3507_:
{
uint64_t v___x_3509_; uint64_t v___x_3510_; uint64_t v_fold_3511_; uint64_t v___x_3512_; uint64_t v___x_3513_; uint64_t v___x_3514_; size_t v___x_3515_; size_t v___x_3516_; size_t v___x_3517_; size_t v___x_3518_; size_t v___x_3519_; lean_object* v_bkt_3520_; uint8_t v___x_3521_; 
v___x_3509_ = 32ULL;
v___x_3510_ = lean_uint64_shift_right(v___y_3508_, v___x_3509_);
v_fold_3511_ = lean_uint64_xor(v___y_3508_, v___x_3510_);
v___x_3512_ = 16ULL;
v___x_3513_ = lean_uint64_shift_right(v_fold_3511_, v___x_3512_);
v___x_3514_ = lean_uint64_xor(v_fold_3511_, v___x_3513_);
v___x_3515_ = lean_uint64_to_usize(v___x_3514_);
v___x_3516_ = lean_usize_of_nat(v___x_3506_);
v___x_3517_ = ((size_t)1ULL);
v___x_3518_ = lean_usize_sub(v___x_3516_, v___x_3517_);
v___x_3519_ = lean_usize_land(v___x_3515_, v___x_3518_);
v_bkt_3520_ = lean_array_uget_borrowed(v_buckets_3505_, v___x_3519_);
v___x_3521_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain_spec__0_spec__0___redArg(v_a_3502_, v_bkt_3520_);
if (v___x_3521_ == 0)
{
lean_object* v___x_3523_; uint8_t v_isShared_3524_; uint8_t v_isSharedCheck_3542_; 
lean_inc_ref(v_buckets_3505_);
lean_inc(v_size_3504_);
v_isSharedCheck_3542_ = !lean_is_exclusive(v_m_3501_);
if (v_isSharedCheck_3542_ == 0)
{
lean_object* v_unused_3543_; lean_object* v_unused_3544_; 
v_unused_3543_ = lean_ctor_get(v_m_3501_, 1);
lean_dec(v_unused_3543_);
v_unused_3544_ = lean_ctor_get(v_m_3501_, 0);
lean_dec(v_unused_3544_);
v___x_3523_ = v_m_3501_;
v_isShared_3524_ = v_isSharedCheck_3542_;
goto v_resetjp_3522_;
}
else
{
lean_dec(v_m_3501_);
v___x_3523_ = lean_box(0);
v_isShared_3524_ = v_isSharedCheck_3542_;
goto v_resetjp_3522_;
}
v_resetjp_3522_:
{
lean_object* v___x_3525_; lean_object* v_size_x27_3526_; lean_object* v___x_3527_; lean_object* v_buckets_x27_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; uint8_t v___x_3534_; 
v___x_3525_ = lean_unsigned_to_nat(1u);
v_size_x27_3526_ = lean_nat_add(v_size_3504_, v___x_3525_);
lean_dec(v_size_3504_);
lean_inc(v_bkt_3520_);
v___x_3527_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3527_, 0, v_a_3502_);
lean_ctor_set(v___x_3527_, 1, v_b_3503_);
lean_ctor_set(v___x_3527_, 2, v_bkt_3520_);
v_buckets_x27_3528_ = lean_array_uset(v_buckets_3505_, v___x_3519_, v___x_3527_);
v___x_3529_ = lean_unsigned_to_nat(4u);
v___x_3530_ = lean_nat_mul(v_size_x27_3526_, v___x_3529_);
v___x_3531_ = lean_unsigned_to_nat(3u);
v___x_3532_ = lean_nat_div(v___x_3530_, v___x_3531_);
lean_dec(v___x_3530_);
v___x_3533_ = lean_array_get_size(v_buckets_x27_3528_);
v___x_3534_ = lean_nat_dec_le(v___x_3532_, v___x_3533_);
lean_dec(v___x_3532_);
if (v___x_3534_ == 0)
{
lean_object* v_val_3535_; lean_object* v___x_3537_; 
v_val_3535_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(v_buckets_x27_3528_);
if (v_isShared_3524_ == 0)
{
lean_ctor_set(v___x_3523_, 1, v_val_3535_);
lean_ctor_set(v___x_3523_, 0, v_size_x27_3526_);
v___x_3537_ = v___x_3523_;
goto v_reusejp_3536_;
}
else
{
lean_object* v_reuseFailAlloc_3538_; 
v_reuseFailAlloc_3538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3538_, 0, v_size_x27_3526_);
lean_ctor_set(v_reuseFailAlloc_3538_, 1, v_val_3535_);
v___x_3537_ = v_reuseFailAlloc_3538_;
goto v_reusejp_3536_;
}
v_reusejp_3536_:
{
return v___x_3537_;
}
}
else
{
lean_object* v___x_3540_; 
if (v_isShared_3524_ == 0)
{
lean_ctor_set(v___x_3523_, 1, v_buckets_x27_3528_);
lean_ctor_set(v___x_3523_, 0, v_size_x27_3526_);
v___x_3540_ = v___x_3523_;
goto v_reusejp_3539_;
}
else
{
lean_object* v_reuseFailAlloc_3541_; 
v_reuseFailAlloc_3541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3541_, 0, v_size_x27_3526_);
lean_ctor_set(v_reuseFailAlloc_3541_, 1, v_buckets_x27_3528_);
v___x_3540_ = v_reuseFailAlloc_3541_;
goto v_reusejp_3539_;
}
v_reusejp_3539_:
{
return v___x_3540_;
}
}
}
}
else
{
lean_dec(v_b_3503_);
lean_dec(v_a_3502_);
return v_m_3501_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixOperator(lean_object* v_op_3547_, lean_object* v_stx_3548_, lean_object* v_a_3549_, lean_object* v_a_3550_){
_start:
{
uint8_t v_sparse_3551_; uint8_t v_separateFinalOperand_3552_; lean_object* v_precs_x3f_3553_; lean_object* v_extendedChainKinds_3554_; lean_object* v___x_3556_; uint8_t v_isShared_3557_; uint8_t v_isSharedCheck_3595_; 
v_sparse_3551_ = lean_ctor_get_uint8(v_op_3547_, sizeof(void*)*2);
v_separateFinalOperand_3552_ = lean_ctor_get_uint8(v_op_3547_, sizeof(void*)*2 + 1);
v_precs_x3f_3553_ = lean_ctor_get(v_op_3547_, 0);
v_extendedChainKinds_3554_ = lean_ctor_get(v_op_3547_, 1);
v_isSharedCheck_3595_ = !lean_is_exclusive(v_op_3547_);
if (v_isSharedCheck_3595_ == 0)
{
v___x_3556_ = v_op_3547_;
v_isShared_3557_ = v_isSharedCheck_3595_;
goto v_resetjp_3555_;
}
else
{
lean_inc(v_extendedChainKinds_3554_);
lean_inc(v_precs_x3f_3553_);
lean_dec(v_op_3547_);
v___x_3556_ = lean_box(0);
v_isShared_3557_ = v_isSharedCheck_3595_;
goto v_resetjp_3555_;
}
v_resetjp_3555_:
{
lean_object* v_env_3558_; lean_object* v_opts_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3564_; 
v_env_3558_ = lean_ctor_get(v_a_3549_, 0);
v_opts_3559_ = lean_ctor_get(v_a_3549_, 3);
lean_inc(v_stx_3548_);
v___x_3560_ = l_Lean_Syntax_getKind(v_stx_3548_);
v___x_3561_ = lean_box(0);
v___x_3562_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(v_extendedChainKinds_3554_, v___x_3560_, v___x_3561_);
if (v_isShared_3557_ == 0)
{
lean_ctor_set(v___x_3556_, 1, v___x_3562_);
v___x_3564_ = v___x_3556_;
goto v_reusejp_3563_;
}
else
{
lean_object* v_reuseFailAlloc_3594_; 
v_reuseFailAlloc_3594_ = lean_alloc_ctor(0, 2, 2);
lean_ctor_set(v_reuseFailAlloc_3594_, 0, v_precs_x3f_3553_);
lean_ctor_set(v_reuseFailAlloc_3594_, 1, v___x_3562_);
lean_ctor_set_uint8(v_reuseFailAlloc_3594_, sizeof(void*)*2, v_sparse_3551_);
lean_ctor_set_uint8(v_reuseFailAlloc_3594_, sizeof(void*)*2 + 1, v_separateFinalOperand_3552_);
v___x_3564_ = v_reuseFailAlloc_3594_;
goto v_reusejp_3563_;
}
v_reusejp_3563_:
{
lean_object* v___x_3565_; size_t v_sz_3566_; size_t v___x_3567_; lean_object* v___x_3568_; 
v___x_3565_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_collectInfixOperatorChain(v_env_3558_, v_opts_3559_, v___x_3564_, v_stx_3548_);
lean_dec_ref(v___x_3564_);
v_sz_3566_ = lean_array_size(v___x_3565_);
v___x_3567_ = ((size_t)0ULL);
v___x_3568_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_3566_, v___x_3567_, v___x_3565_, v_a_3549_, v_a_3550_);
if (lean_ptr_tag(v___x_3568_) == 0)
{
lean_object* v_a_3569_; lean_object* v_a_3570_; lean_object* v___x_3572_; uint8_t v_isShared_3573_; uint8_t v_isSharedCheck_3584_; 
v_a_3569_ = lean_ctor_get(v___x_3568_, 0);
v_a_3570_ = lean_ctor_get(v___x_3568_, 1);
v_isSharedCheck_3584_ = !lean_is_exclusive(v___x_3568_);
if (v_isSharedCheck_3584_ == 0)
{
v___x_3572_ = v___x_3568_;
v_isShared_3573_ = v_isSharedCheck_3584_;
goto v_resetjp_3571_;
}
else
{
lean_inc(v_a_3570_);
lean_inc(v_a_3569_);
lean_dec(v___x_3568_);
v___x_3572_ = lean_box(0);
v_isShared_3573_ = v_isSharedCheck_3584_;
goto v_resetjp_3571_;
}
v_resetjp_3571_:
{
lean_object* v___y_3575_; uint8_t v___x_3580_; 
v___x_3580_ = 1;
if (v_sparse_3551_ == 0)
{
lean_object* v___x_3581_; 
v___x_3581_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_3581_, 0, v___x_3580_);
lean_ctor_set_uint8(v___x_3581_, 1, v_sparse_3551_);
lean_ctor_set_uint8(v___x_3581_, 2, v___x_3580_);
lean_ctor_set_uint8(v___x_3581_, 3, v___x_3580_);
v___y_3575_ = v___x_3581_;
goto v___jp_3574_;
}
else
{
uint8_t v___x_3582_; lean_object* v___x_3583_; 
v___x_3582_ = 0;
v___x_3583_ = lean_alloc_ctor(1, 0, 5);
lean_ctor_set_uint8(v___x_3583_, 0, v___x_3580_);
lean_ctor_set_uint8(v___x_3583_, 1, v___x_3582_);
lean_ctor_set_uint8(v___x_3583_, 2, v___x_3580_);
lean_ctor_set_uint8(v___x_3583_, 3, v___x_3582_);
lean_ctor_set_uint8(v___x_3583_, 4, v_separateFinalOperand_3552_);
v___y_3575_ = v___x_3583_;
goto v___jp_3574_;
}
v___jp_3574_:
{
lean_object* v___x_3576_; lean_object* v___x_3578_; 
v___x_3576_ = l_Lean_Fmt_Layouts_infixOperator(v_a_3569_, v___y_3575_);
lean_dec_ref(v___y_3575_);
if (v_isShared_3573_ == 0)
{
lean_ctor_set(v___x_3572_, 0, v___x_3576_);
v___x_3578_ = v___x_3572_;
goto v_reusejp_3577_;
}
else
{
lean_object* v_reuseFailAlloc_3579_; 
v_reuseFailAlloc_3579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3579_, 0, v___x_3576_);
lean_ctor_set(v_reuseFailAlloc_3579_, 1, v_a_3570_);
v___x_3578_ = v_reuseFailAlloc_3579_;
goto v_reusejp_3577_;
}
v_reusejp_3577_:
{
return v___x_3578_;
}
}
}
}
else
{
lean_object* v_a_3585_; lean_object* v_a_3586_; lean_object* v___x_3588_; uint8_t v_isShared_3589_; uint8_t v_isSharedCheck_3593_; 
v_a_3585_ = lean_ctor_get(v___x_3568_, 0);
v_a_3586_ = lean_ctor_get(v___x_3568_, 1);
v_isSharedCheck_3593_ = !lean_is_exclusive(v___x_3568_);
if (v_isSharedCheck_3593_ == 0)
{
v___x_3588_ = v___x_3568_;
v_isShared_3589_ = v_isSharedCheck_3593_;
goto v_resetjp_3587_;
}
else
{
lean_inc(v_a_3586_);
lean_inc(v_a_3585_);
lean_dec(v___x_3568_);
v___x_3588_ = lean_box(0);
v_isShared_3589_ = v_isSharedCheck_3593_;
goto v_resetjp_3587_;
}
v_resetjp_3587_:
{
lean_object* v___x_3591_; 
if (v_isShared_3589_ == 0)
{
v___x_3591_ = v___x_3588_;
goto v_reusejp_3590_;
}
else
{
lean_object* v_reuseFailAlloc_3592_; 
v_reuseFailAlloc_3592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3592_, 0, v_a_3585_);
lean_ctor_set(v_reuseFailAlloc_3592_, 1, v_a_3586_);
v___x_3591_ = v_reuseFailAlloc_3592_;
goto v_reusejp_3590_;
}
v_reusejp_3590_:
{
return v___x_3591_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtInfixOperator___boxed(lean_object* v_op_3596_, lean_object* v_stx_3597_, lean_object* v_a_3598_, lean_object* v_a_3599_){
_start:
{
lean_object* v_res_3600_; 
v_res_3600_ = l_Lean_Fmt_fmtInfixOperator(v_op_3596_, v_stx_3597_, v_a_3598_, v_a_3599_);
lean_dec_ref(v_a_3598_);
return v_res_3600_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0(lean_object* v_00_u03b2_3601_, lean_object* v_m_3602_, lean_object* v_a_3603_, lean_object* v_b_3604_){
_start:
{
lean_object* v___x_3605_; 
v___x_3605_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0___redArg(v_m_3602_, v_a_3603_, v_b_3604_);
return v___x_3605_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0(lean_object* v_00_u03b2_3606_, lean_object* v_data_3607_){
_start:
{
lean_object* v___x_3608_; 
v___x_3608_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0___redArg(v_data_3607_);
return v___x_3608_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3609_, lean_object* v_i_3610_, lean_object* v_source_3611_, lean_object* v_target_3612_){
_start:
{
lean_object* v___x_3613_; 
v___x_3613_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1___redArg(v_i_3610_, v_source_3611_, v_target_3612_);
return v___x_3613_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_3614_, lean_object* v_x_3615_, lean_object* v_x_3616_){
_start:
{
lean_object* v___x_3617_; 
v___x_3617_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Fmt_fmtInfixOperator_spec__0_spec__0_spec__1_spec__3___redArg(v_x_3615_, v_x_3616_);
return v___x_3617_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(lean_object* v_x_3618_, lean_object* v_x_3619_){
_start:
{
if (!lean_is_scalar(v_x_3618_))
{
if (!lean_is_scalar(v_x_3619_))
{
lean_object* v_val_3623_; lean_object* v_val_3624_; uint8_t v___x_3625_; 
v_val_3623_ = lean_ctor_get(v_x_3618_, 0);
v_val_3624_ = lean_ctor_get(v_x_3619_, 0);
v___x_3625_ = lean_string_dec_eq(v_val_3623_, v_val_3624_);
return v___x_3625_;
}
else
{
uint8_t v___x_3622_; 
v___x_3622_ = 0;
return v___x_3622_;
}
}
else
{
if (!lean_is_scalar(v_x_3619_))
{
uint8_t v___x_3621_; 
v___x_3621_ = 0;
return v___x_3621_;
}
else
{
uint8_t v___x_3620_; 
v___x_3620_ = 1;
return v___x_3620_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0___boxed(lean_object* v_x_3626_, lean_object* v_x_3627_){
_start:
{
uint8_t v_res_3628_; lean_object* v_r_3629_; 
v_res_3628_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v_x_3626_, v_x_3627_);
lean_dec(v_x_3627_);
lean_dec(v_x_3626_);
v_r_3629_ = lean_box(v_res_3628_);
return v_r_3629_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(lean_object* v_msg_3630_){
_start:
{
lean_object* v___x_3631_; lean_object* v___x_3632_; 
v___x_3631_ = l_String_instInhabitedSlice;
v___x_3632_ = lean_panic_fn_borrowed(v___x_3631_, v_msg_3630_);
return v___x_3632_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(lean_object* v_s_3633_, lean_object* v_a_3634_, uint8_t v_b_3635_){
_start:
{
lean_object* v_str_3636_; lean_object* v_startInclusive_3637_; lean_object* v_endExclusive_3638_; lean_object* v___x_3639_; uint8_t v_decide_3640_; 
v_str_3636_ = lean_ctor_get(v_s_3633_, 0);
v_startInclusive_3637_ = lean_ctor_get(v_s_3633_, 1);
v_endExclusive_3638_ = lean_ctor_get(v_s_3633_, 2);
v___x_3639_ = lean_nat_sub(v_endExclusive_3638_, v_startInclusive_3637_);
v_decide_3640_ = lean_nat_dec_eq(v_a_3634_, v___x_3639_);
lean_dec(v___x_3639_);
if (v_decide_3640_ == 0)
{
lean_object* v___x_3641_; uint32_t v___x_3642_; uint32_t v___x_3643_; uint8_t v___x_3644_; 
v___x_3641_ = lean_nat_add(v_startInclusive_3637_, v_a_3634_);
lean_dec(v_a_3634_);
v___x_3642_ = lean_string_utf8_get_fast(v_str_3636_, v___x_3641_);
v___x_3643_ = l_Lean_idEndEscape;
v___x_3644_ = lean_uint32_dec_eq(v___x_3642_, v___x_3643_);
if (v___x_3644_ == 0)
{
lean_object* v___x_3645_; lean_object* v___x_3646_; 
v___x_3645_ = lean_string_utf8_next_fast(v_str_3636_, v___x_3641_);
lean_dec(v___x_3641_);
v___x_3646_ = lean_nat_sub(v___x_3645_, v_startInclusive_3637_);
v_a_3634_ = v___x_3646_;
v_b_3635_ = v___x_3644_;
goto _start;
}
else
{
lean_dec(v___x_3641_);
return v___x_3644_;
}
}
else
{
lean_dec(v_a_3634_);
return v_b_3635_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg___boxed(lean_object* v_s_3648_, lean_object* v_a_3649_, lean_object* v_b_3650_){
_start:
{
uint8_t v_b_boxed_3651_; uint8_t v_res_3652_; lean_object* v_r_3653_; 
v_b_boxed_3651_ = lean_unbox(v_b_3650_);
v_res_3652_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3648_, v_a_3649_, v_b_boxed_3651_);
lean_dec_ref(v_s_3648_);
v_r_3653_ = lean_box(v_res_3652_);
return v_r_3653_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(lean_object* v_s_3654_){
_start:
{
lean_object* v_searcher_3655_; uint8_t v___x_3656_; uint8_t v___x_3657_; 
v_searcher_3655_ = lean_unsigned_to_nat(0u);
v___x_3656_ = 0;
v___x_3657_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3654_, v_searcher_3655_, v___x_3656_);
return v___x_3657_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1___boxed(lean_object* v_s_3658_){
_start:
{
uint8_t v_res_3659_; lean_object* v_r_3660_; 
v_res_3659_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v_s_3658_);
lean_dec_ref(v_s_3658_);
v_r_3660_ = lean_box(v_res_3659_);
return v_r_3660_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(lean_object* v_s_3661_, lean_object* v_pos_3662_){
_start:
{
lean_object* v_str_3663_; lean_object* v_startInclusive_3664_; lean_object* v_endExclusive_3665_; lean_object* v___x_3666_; lean_object* v___x_3673_; lean_object* v___x_3674_; uint8_t v_decide_3675_; 
v_str_3663_ = lean_ctor_get(v_s_3661_, 0);
v_startInclusive_3664_ = lean_ctor_get(v_s_3661_, 1);
v_endExclusive_3665_ = lean_ctor_get(v_s_3661_, 2);
v___x_3666_ = lean_nat_add(v_startInclusive_3664_, v_pos_3662_);
v___x_3673_ = lean_unsigned_to_nat(0u);
v___x_3674_ = lean_nat_sub(v_endExclusive_3665_, v___x_3666_);
v_decide_3675_ = lean_nat_dec_eq(v___x_3673_, v___x_3674_);
lean_dec(v___x_3674_);
if (v_decide_3675_ == 0)
{
uint32_t v___x_3676_; uint32_t v___x_3698_; uint8_t v___x_3699_; 
v___x_3676_ = lean_string_utf8_get_fast(v_str_3663_, v___x_3666_);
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
goto v___jp_3667_;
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
lean_dec(v___x_3666_);
return v_pos_3662_;
}
else
{
goto v___jp_3667_;
}
}
else
{
goto v___jp_3667_;
}
}
else
{
goto v___jp_3667_;
}
}
else
{
goto v___jp_3667_;
}
}
else
{
goto v___jp_3667_;
}
}
else
{
goto v___jp_3667_;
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
goto v___jp_3667_;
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
goto v___jp_3667_;
}
}
}
}
else
{
lean_dec(v___x_3666_);
return v_pos_3662_;
}
v___jp_3667_:
{
lean_object* v___x_3668_; lean_object* v___x_3669_; lean_object* v___x_3670_; uint8_t v___x_3671_; 
v___x_3668_ = lean_string_utf8_next_fast(v_str_3663_, v___x_3666_);
v___x_3669_ = lean_nat_sub(v___x_3668_, v___x_3666_);
lean_dec(v___x_3666_);
v___x_3670_ = lean_nat_add(v_pos_3662_, v___x_3669_);
lean_dec(v___x_3669_);
v___x_3671_ = lean_nat_dec_lt(v_pos_3662_, v___x_3670_);
if (v___x_3671_ == 0)
{
lean_dec(v___x_3670_);
return v_pos_3662_;
}
else
{
lean_dec(v_pos_3662_);
v_pos_3662_ = v___x_3670_;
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
if (lean_ptr_tag(v___x_3727_) == 0)
{
lean_object* v_a_3728_; lean_object* v_a_3729_; lean_object* v___x_3730_; lean_object* v___y_3732_; lean_object* v___y_3767_; lean_object* v_startInclusive_3768_; lean_object* v_endExclusive_3769_; uint32_t v___y_3789_; uint32_t v___y_3794_; uint32_t v___y_3800_; lean_object* v___x_3814_; uint8_t v___x_3815_; 
v_a_3728_ = lean_ctor_get(v___x_3727_, 0);
lean_inc(v_a_3728_);
v_a_3729_ = lean_ctor_get(v___x_3727_, 1);
lean_inc(v_a_3729_);
lean_dec_ref_known(v___x_3727_, 2);
v___x_3730_ = l_Lean_Syntax_getAtomVal(v_a_3728_);
v___x_3814_ = lean_string_utf8_byte_size(v___x_3730_);
v___x_3815_ = lean_nat_dec_lt(v___x_3726_, v___x_3814_);
if (v___x_3815_ == 0)
{
lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; 
v___x_3816_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3817_ = lean_string_append(v___x_3816_, v___x_3730_);
v___x_3818_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3819_ = lean_string_append(v___x_3817_, v___x_3818_);
v___x_3820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3820_, 0, v___x_3819_);
v___y_3732_ = v___x_3820_;
goto v___jp_3731_;
}
else
{
uint8_t v_c_3821_; uint8_t v___x_3830_; uint8_t v___x_3831_; 
v_c_3821_ = lean_string_get_byte_fast(v___x_3730_, v___x_3726_);
v___x_3830_ = 97;
v___x_3831_ = lean_uint8_dec_le(v___x_3830_, v_c_3821_);
if (v___x_3831_ == 0)
{
goto v___jp_3825_;
}
else
{
uint8_t v___x_3832_; uint8_t v___x_3833_; 
v___x_3832_ = 122;
v___x_3833_ = lean_uint8_dec_le(v_c_3821_, v___x_3832_);
if (v___x_3833_ == 0)
{
goto v___jp_3825_;
}
else
{
goto v___jp_3810_;
}
}
v___jp_3822_:
{
uint8_t v___x_3823_; uint8_t v___x_3824_; 
v___x_3823_ = 95;
v___x_3824_ = lean_uint8_dec_eq(v_c_3821_, v___x_3823_);
if (v___x_3824_ == 0)
{
goto v___jp_3805_;
}
else
{
goto v___jp_3810_;
}
}
v___jp_3825_:
{
uint8_t v___x_3826_; uint8_t v___x_3827_; 
v___x_3826_ = 65;
v___x_3827_ = lean_uint8_dec_le(v___x_3826_, v_c_3821_);
if (v___x_3827_ == 0)
{
goto v___jp_3822_;
}
else
{
uint8_t v___x_3828_; uint8_t v___x_3829_; 
v___x_3828_ = 90;
v___x_3829_ = lean_uint8_dec_le(v_c_3821_, v___x_3828_);
if (v___x_3829_ == 0)
{
goto v___jp_3822_;
}
else
{
goto v___jp_3810_;
}
}
}
}
v___jp_3731_:
{
lean_object* v___x_3733_; 
v___x_3733_ = l_Lean_Fmt_fmt(v_a_3728_, v_a_3712_, v_a_3729_);
if (lean_ptr_tag(v___x_3733_) == 0)
{
lean_object* v_a_3734_; lean_object* v_a_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; 
v_a_3734_ = lean_ctor_get(v___x_3733_, 0);
lean_inc(v_a_3734_);
v_a_3735_ = lean_ctor_get(v___x_3733_, 1);
lean_inc(v_a_3735_);
lean_dec_ref_known(v___x_3733_, 2);
v___x_3736_ = lean_unsigned_to_nat(1u);
v___x_3737_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3711_, v___x_3736_, v_a_3735_);
if (lean_ptr_tag(v___x_3737_) == 0)
{
lean_object* v_a_3738_; lean_object* v_a_3739_; lean_object* v___x_3740_; 
v_a_3738_ = lean_ctor_get(v___x_3737_, 0);
lean_inc(v_a_3738_);
v_a_3739_ = lean_ctor_get(v___x_3737_, 1);
lean_inc(v_a_3739_);
lean_dec_ref_known(v___x_3737_, 2);
v___x_3740_ = l_Lean_Fmt_fmt(v_a_3738_, v_a_3712_, v_a_3739_);
if (lean_ptr_tag(v___x_3740_) == 0)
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
lean_object* v___x_3806_; uint8_t v_decide_3807_; 
v___x_3806_ = lean_string_utf8_byte_size(v___x_3730_);
v_decide_3807_ = lean_nat_dec_eq(v___x_3726_, v___x_3806_);
if (v_decide_3807_ == 0)
{
uint32_t v___x_3808_; 
v___x_3808_ = lean_string_utf8_get_fast(v___x_3730_, v___x_3726_);
v___y_3800_ = v___x_3808_;
goto v___jp_3799_;
}
else
{
uint32_t v___x_3809_; 
v___x_3809_ = 65;
v___y_3800_ = v___x_3809_;
goto v___jp_3799_;
}
}
v___jp_3810_:
{
lean_object* v___x_3811_; uint8_t v___x_3812_; 
v___x_3811_ = lean_unsigned_to_nat(1u);
v___x_3812_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v___x_3730_, v___x_3811_);
if (v___x_3812_ == 0)
{
goto v___jp_3805_;
}
else
{
lean_object* v___x_3813_; 
lean_inc_ref(v___x_3730_);
v___x_3813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3813_, 0, v___x_3730_);
v___y_3732_ = v___x_3813_;
goto v___jp_3731_;
}
}
}
else
{
lean_object* v_a_3834_; lean_object* v_a_3835_; lean_object* v___x_3837_; uint8_t v_isShared_3838_; uint8_t v_isSharedCheck_3842_; 
v_a_3834_ = lean_ctor_get(v___x_3727_, 0);
v_a_3835_ = lean_ctor_get(v___x_3727_, 1);
v_isSharedCheck_3842_ = !lean_is_exclusive(v___x_3727_);
if (v_isSharedCheck_3842_ == 0)
{
v___x_3837_ = v___x_3727_;
v_isShared_3838_ = v_isSharedCheck_3842_;
goto v_resetjp_3836_;
}
else
{
lean_inc(v_a_3835_);
lean_inc(v_a_3834_);
lean_dec(v___x_3727_);
v___x_3837_ = lean_box(0);
v_isShared_3838_ = v_isSharedCheck_3842_;
goto v_resetjp_3836_;
}
v_resetjp_3836_:
{
lean_object* v___x_3840_; 
if (v_isShared_3838_ == 0)
{
v___x_3840_ = v___x_3837_;
goto v_reusejp_3839_;
}
else
{
lean_object* v_reuseFailAlloc_3841_; 
v_reuseFailAlloc_3841_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3841_, 0, v_a_3834_);
lean_ctor_set(v_reuseFailAlloc_3841_, 1, v_a_3835_);
v___x_3840_ = v_reuseFailAlloc_3841_;
goto v_reusejp_3839_;
}
v_reusejp_3839_:
{
return v___x_3840_;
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
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPrefixOperator___boxed(lean_object* v_stx_3843_, lean_object* v_a_3844_, lean_object* v_a_3845_){
_start:
{
lean_object* v_res_3846_; 
v_res_3846_ = l_Lean_Fmt_fmtPrefixOperator(v_stx_3843_, v_a_3844_, v_a_3845_);
lean_dec_ref(v_a_3844_);
lean_dec(v_stx_3843_);
return v_res_3846_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1(lean_object* v_s_3847_, lean_object* v_inst_3848_, lean_object* v_R_3849_, lean_object* v_a_3850_, uint8_t v_b_3851_, lean_object* v_c_3852_){
_start:
{
uint8_t v___x_3853_; 
v___x_3853_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___redArg(v_s_3847_, v_a_3850_, v_b_3851_);
return v___x_3853_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1___boxed(lean_object* v_s_3854_, lean_object* v_inst_3855_, lean_object* v_R_3856_, lean_object* v_a_3857_, lean_object* v_b_3858_, lean_object* v_c_3859_){
_start:
{
uint8_t v_b_boxed_3860_; uint8_t v_res_3861_; lean_object* v_r_3862_; 
v_b_boxed_3860_ = lean_unbox(v_b_3858_);
v_res_3861_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1_spec__1(v_s_3854_, v_inst_3855_, v_R_3856_, v_a_3857_, v_b_boxed_3860_, v_c_3859_);
lean_dec_ref(v_s_3854_);
v_r_3862_ = lean_box(v_res_3861_);
return v_r_3862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixOperator(lean_object* v_stx_3863_, lean_object* v_a_3864_, lean_object* v_a_3865_){
_start:
{
lean_object* v___x_3866_; lean_object* v___x_3867_; uint8_t v___x_3868_; 
v___x_3866_ = l_Lean_Syntax_getNumArgs(v_stx_3863_);
v___x_3867_ = lean_unsigned_to_nat(2u);
v___x_3868_ = lean_nat_dec_eq(v___x_3866_, v___x_3867_);
lean_dec(v___x_3866_);
if (v___x_3868_ == 0)
{
lean_object* v___x_3869_; lean_object* v___x_3870_; 
v___x_3869_ = l_Lean_Fmt_Error_partialFormatter;
v___x_3870_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3870_, 0, v___x_3869_);
lean_ctor_set(v___x_3870_, 1, v_a_3865_);
return v___x_3870_;
}
else
{
lean_object* v___x_3871_; lean_object* v___x_3872_; 
v___x_3871_ = lean_unsigned_to_nat(0u);
v___x_3872_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3863_, v___x_3871_, v_a_3865_);
if (lean_ptr_tag(v___x_3872_) == 0)
{
lean_object* v_a_3873_; lean_object* v_a_3874_; lean_object* v___x_3875_; 
v_a_3873_ = lean_ctor_get(v___x_3872_, 0);
lean_inc(v_a_3873_);
v_a_3874_ = lean_ctor_get(v___x_3872_, 1);
lean_inc(v_a_3874_);
lean_dec_ref_known(v___x_3872_, 2);
v___x_3875_ = l_Lean_Fmt_fmt(v_a_3873_, v_a_3864_, v_a_3874_);
if (lean_ptr_tag(v___x_3875_) == 0)
{
lean_object* v_a_3876_; lean_object* v_a_3877_; lean_object* v___x_3879_; uint8_t v_isShared_3880_; uint8_t v_isSharedCheck_3988_; 
v_a_3876_ = lean_ctor_get(v___x_3875_, 0);
v_a_3877_ = lean_ctor_get(v___x_3875_, 1);
v_isSharedCheck_3988_ = !lean_is_exclusive(v___x_3875_);
if (v_isSharedCheck_3988_ == 0)
{
v___x_3879_ = v___x_3875_;
v_isShared_3880_ = v_isSharedCheck_3988_;
goto v_resetjp_3878_;
}
else
{
lean_inc(v_a_3877_);
lean_inc(v_a_3876_);
lean_dec(v___x_3875_);
v___x_3879_ = lean_box(0);
v_isShared_3880_ = v_isSharedCheck_3988_;
goto v_resetjp_3878_;
}
v_resetjp_3878_:
{
lean_object* v___y_3882_; lean_object* v___y_3883_; uint8_t v___y_3884_; lean_object* v___x_3889_; lean_object* v___x_3890_; 
v___x_3889_ = lean_unsigned_to_nat(1u);
v___x_3890_ = l_Lean_Fmt_getStxArg_x21___redArg(v_stx_3863_, v___x_3889_, v_a_3877_);
if (lean_ptr_tag(v___x_3890_) == 0)
{
lean_object* v_a_3891_; lean_object* v_a_3892_; lean_object* v___x_3893_; lean_object* v___y_3895_; lean_object* v___y_3914_; lean_object* v_startInclusive_3915_; lean_object* v_endExclusive_3916_; uint32_t v___y_3935_; uint32_t v___y_3940_; uint32_t v___y_3946_; lean_object* v___x_3959_; uint8_t v___x_3960_; 
v_a_3891_ = lean_ctor_get(v___x_3890_, 0);
lean_inc(v_a_3891_);
v_a_3892_ = lean_ctor_get(v___x_3890_, 1);
lean_inc(v_a_3892_);
lean_dec_ref_known(v___x_3890_, 2);
v___x_3893_ = l_Lean_Syntax_getAtomVal(v_a_3891_);
v___x_3959_ = lean_string_utf8_byte_size(v___x_3893_);
v___x_3960_ = lean_nat_dec_lt(v___x_3871_, v___x_3959_);
if (v___x_3960_ == 0)
{
lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; lean_object* v___x_3964_; lean_object* v___x_3965_; 
v___x_3961_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3962_ = lean_string_append(v___x_3961_, v___x_3893_);
v___x_3963_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3964_ = lean_string_append(v___x_3962_, v___x_3963_);
v___x_3965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3965_, 0, v___x_3964_);
v___y_3895_ = v___x_3965_;
goto v___jp_3894_;
}
else
{
uint8_t v_c_3966_; uint8_t v___x_3975_; uint8_t v___x_3976_; 
v_c_3966_ = lean_string_get_byte_fast(v___x_3893_, v___x_3871_);
v___x_3975_ = 97;
v___x_3976_ = lean_uint8_dec_le(v___x_3975_, v_c_3966_);
if (v___x_3976_ == 0)
{
goto v___jp_3970_;
}
else
{
uint8_t v___x_3977_; uint8_t v___x_3978_; 
v___x_3977_ = 122;
v___x_3978_ = lean_uint8_dec_le(v_c_3966_, v___x_3977_);
if (v___x_3978_ == 0)
{
goto v___jp_3970_;
}
else
{
goto v___jp_3956_;
}
}
v___jp_3967_:
{
uint8_t v___x_3968_; uint8_t v___x_3969_; 
v___x_3968_ = 95;
v___x_3969_ = lean_uint8_dec_eq(v_c_3966_, v___x_3968_);
if (v___x_3969_ == 0)
{
goto v___jp_3951_;
}
else
{
goto v___jp_3956_;
}
}
v___jp_3970_:
{
uint8_t v___x_3971_; uint8_t v___x_3972_; 
v___x_3971_ = 65;
v___x_3972_ = lean_uint8_dec_le(v___x_3971_, v_c_3966_);
if (v___x_3972_ == 0)
{
goto v___jp_3967_;
}
else
{
uint8_t v___x_3973_; uint8_t v___x_3974_; 
v___x_3973_ = 90;
v___x_3974_ = lean_uint8_dec_le(v_c_3966_, v___x_3973_);
if (v___x_3974_ == 0)
{
goto v___jp_3967_;
}
else
{
goto v___jp_3956_;
}
}
}
}
v___jp_3894_:
{
lean_object* v___x_3896_; 
v___x_3896_ = l_Lean_Fmt_fmt(v_a_3891_, v_a_3864_, v_a_3892_);
if (lean_ptr_tag(v___x_3896_) == 0)
{
lean_object* v_a_3897_; lean_object* v_a_3898_; lean_object* v___x_3899_; uint8_t v___x_3900_; 
v_a_3897_ = lean_ctor_get(v___x_3896_, 0);
lean_inc(v_a_3897_);
v_a_3898_ = lean_ctor_get(v___x_3896_, 1);
lean_inc(v_a_3898_);
lean_dec_ref_known(v___x_3896_, 2);
v___x_3899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3899_, 0, v___x_3893_);
v___x_3900_ = l_instBEqOption_beq___at___00Lean_Fmt_fmtPrefixOperator_spec__0(v___y_3895_, v___x_3899_);
lean_dec_ref_known(v___x_3899_, 1);
lean_dec(v___y_3895_);
if (v___x_3900_ == 0)
{
uint8_t v___x_3901_; 
v___x_3901_ = 0;
v___y_3882_ = v_a_3898_;
v___y_3883_ = v_a_3897_;
v___y_3884_ = v___x_3901_;
goto v___jp_3881_;
}
else
{
uint8_t v___x_3902_; 
v___x_3902_ = 1;
v___y_3882_ = v_a_3898_;
v___y_3883_ = v_a_3897_;
v___y_3884_ = v___x_3902_;
goto v___jp_3881_;
}
}
else
{
lean_dec(v___y_3895_);
lean_dec_ref(v___x_3893_);
lean_del_object(v___x_3879_);
lean_dec(v_a_3876_);
return v___x_3896_;
}
}
v___jp_3903_:
{
lean_object* v___x_3904_; lean_object* v___x_3905_; uint8_t v___x_3906_; 
v___x_3904_ = lean_string_utf8_byte_size(v___x_3893_);
lean_inc_ref(v___x_3893_);
v___x_3905_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3905_, 0, v___x_3893_);
lean_ctor_set(v___x_3905_, 1, v___x_3871_);
lean_ctor_set(v___x_3905_, 2, v___x_3904_);
v___x_3906_ = l_String_Slice_contains___at___00Lean_Fmt_fmtPrefixOperator_spec__1(v___x_3905_);
lean_dec_ref_known(v___x_3905_, 3);
if (v___x_3906_ == 0)
{
lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; 
v___x_3907_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__0, &l_Lean_Fmt_fmtPrefixOperator___closed__0_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__0);
v___x_3908_ = lean_string_append(v___x_3907_, v___x_3893_);
v___x_3909_ = lean_obj_once(&l_Lean_Fmt_fmtPrefixOperator___closed__1, &l_Lean_Fmt_fmtPrefixOperator___closed__1_once, _init_l_Lean_Fmt_fmtPrefixOperator___closed__1);
v___x_3910_ = lean_string_append(v___x_3908_, v___x_3909_);
v___x_3911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3911_, 0, v___x_3910_);
v___y_3895_ = v___x_3911_;
goto v___jp_3894_;
}
else
{
lean_object* v___x_3912_; 
v___x_3912_ = lean_box(0);
v___y_3895_ = v___x_3912_;
goto v___jp_3894_;
}
}
v___jp_3913_:
{
lean_object* v___x_3917_; lean_object* v___x_3918_; uint8_t v_decide_3919_; 
v___x_3917_ = l_String_Slice_Pos_skipWhile___at___00Lean_Fmt_fmtPrefixOperator_spec__2(v___y_3914_, v___x_3871_);
lean_dec_ref(v___y_3914_);
v___x_3918_ = lean_nat_sub(v_endExclusive_3916_, v_startInclusive_3915_);
lean_dec(v_startInclusive_3915_);
lean_dec(v_endExclusive_3916_);
v_decide_3919_ = lean_nat_dec_eq(v___x_3917_, v___x_3918_);
lean_dec(v___x_3918_);
lean_dec(v___x_3917_);
if (v_decide_3919_ == 0)
{
goto v___jp_3903_;
}
else
{
lean_object* v___x_3920_; 
lean_inc_ref(v___x_3893_);
v___x_3920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3920_, 0, v___x_3893_);
v___y_3895_ = v___x_3920_;
goto v___jp_3894_;
}
}
v___jp_3921_:
{
lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v_startInclusive_3924_; lean_object* v_endExclusive_3925_; 
v___x_3922_ = lean_obj_once(&l_Lean_Fmt_getLineInfo_x21___closed__9, &l_Lean_Fmt_getLineInfo_x21___closed__9_once, _init_l_Lean_Fmt_getLineInfo_x21___closed__9);
v___x_3923_ = l_panic___at___00Lean_Fmt_fmtPrefixOperator_spec__3(v___x_3922_);
v_startInclusive_3924_ = lean_ctor_get(v___x_3923_, 1);
lean_inc(v_startInclusive_3924_);
v_endExclusive_3925_ = lean_ctor_get(v___x_3923_, 2);
lean_inc(v_endExclusive_3925_);
v___y_3914_ = v___x_3923_;
v_startInclusive_3915_ = v_startInclusive_3924_;
v_endExclusive_3916_ = v_endExclusive_3925_;
goto v___jp_3913_;
}
v___jp_3926_:
{
lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; uint8_t v___x_3930_; 
v___x_3927_ = lean_string_utf8_byte_size(v___x_3893_);
lean_inc_ref(v___x_3893_);
v___x_3928_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3928_, 0, v___x_3893_);
lean_ctor_set(v___x_3928_, 1, v___x_3871_);
lean_ctor_set(v___x_3928_, 2, v___x_3927_);
v___x_3929_ = l_Substring_Raw_nextn(v___x_3928_, v___x_3889_, v___x_3871_);
lean_dec_ref_known(v___x_3928_, 3);
v___x_3930_ = lean_string_is_valid_pos(v___x_3893_, v___x_3929_);
if (v___x_3930_ == 0)
{
lean_dec(v___x_3929_);
goto v___jp_3921_;
}
else
{
uint8_t v___x_3931_; 
v___x_3931_ = lean_string_is_valid_pos(v___x_3893_, v___x_3927_);
if (v___x_3931_ == 0)
{
lean_dec(v___x_3929_);
goto v___jp_3921_;
}
else
{
uint8_t v___x_3932_; 
v___x_3932_ = lean_nat_dec_le(v___x_3929_, v___x_3927_);
if (v___x_3932_ == 0)
{
lean_dec(v___x_3929_);
goto v___jp_3921_;
}
else
{
lean_object* v___x_3933_; 
lean_inc(v___x_3929_);
lean_inc_ref(v___x_3893_);
v___x_3933_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3933_, 0, v___x_3893_);
lean_ctor_set(v___x_3933_, 1, v___x_3929_);
lean_ctor_set(v___x_3933_, 2, v___x_3927_);
v___y_3914_ = v___x_3933_;
v_startInclusive_3915_ = v___x_3929_;
v_endExclusive_3916_ = v___x_3927_;
goto v___jp_3913_;
}
}
}
}
v___jp_3934_:
{
uint32_t v___x_3936_; uint8_t v___x_3937_; 
v___x_3936_ = 95;
v___x_3937_ = lean_uint32_dec_eq(v___y_3935_, v___x_3936_);
if (v___x_3937_ == 0)
{
uint8_t v___x_3938_; 
v___x_3938_ = l_Lean_isLetterLike(v___y_3935_);
if (v___x_3938_ == 0)
{
goto v___jp_3903_;
}
else
{
goto v___jp_3926_;
}
}
else
{
goto v___jp_3926_;
}
}
v___jp_3939_:
{
uint32_t v___x_3941_; uint8_t v___x_3942_; 
v___x_3941_ = 97;
v___x_3942_ = lean_uint32_dec_le(v___x_3941_, v___y_3940_);
if (v___x_3942_ == 0)
{
v___y_3935_ = v___y_3940_;
goto v___jp_3934_;
}
else
{
uint32_t v___x_3943_; uint8_t v___x_3944_; 
v___x_3943_ = 122;
v___x_3944_ = lean_uint32_dec_le(v___y_3940_, v___x_3943_);
if (v___x_3944_ == 0)
{
v___y_3935_ = v___y_3940_;
goto v___jp_3934_;
}
else
{
goto v___jp_3926_;
}
}
}
v___jp_3945_:
{
uint32_t v___x_3947_; uint8_t v___x_3948_; 
v___x_3947_ = 65;
v___x_3948_ = lean_uint32_dec_le(v___x_3947_, v___y_3946_);
if (v___x_3948_ == 0)
{
v___y_3940_ = v___y_3946_;
goto v___jp_3939_;
}
else
{
uint32_t v___x_3949_; uint8_t v___x_3950_; 
v___x_3949_ = 90;
v___x_3950_ = lean_uint32_dec_le(v___y_3946_, v___x_3949_);
if (v___x_3950_ == 0)
{
v___y_3940_ = v___y_3946_;
goto v___jp_3939_;
}
else
{
goto v___jp_3926_;
}
}
}
v___jp_3951_:
{
lean_object* v___x_3952_; uint8_t v_decide_3953_; 
v___x_3952_ = lean_string_utf8_byte_size(v___x_3893_);
v_decide_3953_ = lean_nat_dec_eq(v___x_3871_, v___x_3952_);
if (v_decide_3953_ == 0)
{
uint32_t v___x_3954_; 
v___x_3954_ = lean_string_utf8_get_fast(v___x_3893_, v___x_3871_);
v___y_3946_ = v___x_3954_;
goto v___jp_3945_;
}
else
{
uint32_t v___x_3955_; 
v___x_3955_ = 65;
v___y_3946_ = v___x_3955_;
goto v___jp_3945_;
}
}
v___jp_3956_:
{
uint8_t v___x_3957_; 
v___x_3957_ = l___private_Init_Data_ToString_Name_0__Lean_Name_needsNoEscapeAsciiRest(v___x_3893_, v___x_3889_);
if (v___x_3957_ == 0)
{
goto v___jp_3951_;
}
else
{
lean_object* v___x_3958_; 
lean_inc_ref(v___x_3893_);
v___x_3958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3958_, 0, v___x_3893_);
v___y_3895_ = v___x_3958_;
goto v___jp_3894_;
}
}
}
else
{
lean_object* v_a_3979_; lean_object* v_a_3980_; lean_object* v___x_3982_; uint8_t v_isShared_3983_; uint8_t v_isSharedCheck_3987_; 
lean_del_object(v___x_3879_);
lean_dec(v_a_3876_);
v_a_3979_ = lean_ctor_get(v___x_3890_, 0);
v_a_3980_ = lean_ctor_get(v___x_3890_, 1);
v_isSharedCheck_3987_ = !lean_is_exclusive(v___x_3890_);
if (v_isSharedCheck_3987_ == 0)
{
v___x_3982_ = v___x_3890_;
v_isShared_3983_ = v_isSharedCheck_3987_;
goto v_resetjp_3981_;
}
else
{
lean_inc(v_a_3980_);
lean_inc(v_a_3979_);
lean_dec(v___x_3890_);
v___x_3982_ = lean_box(0);
v_isShared_3983_ = v_isSharedCheck_3987_;
goto v_resetjp_3981_;
}
v_resetjp_3981_:
{
lean_object* v___x_3985_; 
if (v_isShared_3983_ == 0)
{
v___x_3985_ = v___x_3982_;
goto v_reusejp_3984_;
}
else
{
lean_object* v_reuseFailAlloc_3986_; 
v_reuseFailAlloc_3986_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3986_, 0, v_a_3979_);
lean_ctor_set(v_reuseFailAlloc_3986_, 1, v_a_3980_);
v___x_3985_ = v_reuseFailAlloc_3986_;
goto v_reusejp_3984_;
}
v_reusejp_3984_:
{
return v___x_3985_;
}
}
}
v___jp_3881_:
{
lean_object* v___x_3885_; lean_object* v___x_3887_; 
v___x_3885_ = l_Lean_Fmt_Layouts_postfixOperator(v_a_3876_, v___y_3883_, v___y_3884_);
if (v_isShared_3880_ == 0)
{
lean_ctor_set(v___x_3879_, 1, v___y_3882_);
lean_ctor_set(v___x_3879_, 0, v___x_3885_);
v___x_3887_ = v___x_3879_;
goto v_reusejp_3886_;
}
else
{
lean_object* v_reuseFailAlloc_3888_; 
v_reuseFailAlloc_3888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3888_, 0, v___x_3885_);
lean_ctor_set(v_reuseFailAlloc_3888_, 1, v___y_3882_);
v___x_3887_ = v_reuseFailAlloc_3888_;
goto v_reusejp_3886_;
}
v_reusejp_3886_:
{
return v___x_3887_;
}
}
}
}
else
{
return v___x_3875_;
}
}
else
{
lean_object* v_a_3989_; lean_object* v_a_3990_; lean_object* v___x_3992_; uint8_t v_isShared_3993_; uint8_t v_isSharedCheck_3997_; 
v_a_3989_ = lean_ctor_get(v___x_3872_, 0);
v_a_3990_ = lean_ctor_get(v___x_3872_, 1);
v_isSharedCheck_3997_ = !lean_is_exclusive(v___x_3872_);
if (v_isSharedCheck_3997_ == 0)
{
v___x_3992_ = v___x_3872_;
v_isShared_3993_ = v_isSharedCheck_3997_;
goto v_resetjp_3991_;
}
else
{
lean_inc(v_a_3990_);
lean_inc(v_a_3989_);
lean_dec(v___x_3872_);
v___x_3992_ = lean_box(0);
v_isShared_3993_ = v_isSharedCheck_3997_;
goto v_resetjp_3991_;
}
v_resetjp_3991_:
{
lean_object* v___x_3995_; 
if (v_isShared_3993_ == 0)
{
v___x_3995_ = v___x_3992_;
goto v_reusejp_3994_;
}
else
{
lean_object* v_reuseFailAlloc_3996_; 
v_reuseFailAlloc_3996_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3996_, 0, v_a_3989_);
lean_ctor_set(v_reuseFailAlloc_3996_, 1, v_a_3990_);
v___x_3995_ = v_reuseFailAlloc_3996_;
goto v_reusejp_3994_;
}
v_reusejp_3994_:
{
return v___x_3995_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtPostfixOperator___boxed(lean_object* v_stx_3998_, lean_object* v_a_3999_, lean_object* v_a_4000_){
_start:
{
lean_object* v_res_4001_; 
v_res_4001_ = l_Lean_Fmt_fmtPostfixOperator(v_stx_3998_, v_a_3999_, v_a_4000_);
lean_dec_ref(v_a_3999_);
lean_dec(v_stx_3998_);
return v_res_4001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(size_t v_sz_4002_, size_t v_i_4003_, lean_object* v_bs_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_){
_start:
{
uint8_t v___x_4007_; 
v___x_4007_ = lean_usize_dec_lt(v_i_4003_, v_sz_4002_);
if (v___x_4007_ == 0)
{
lean_object* v___x_4008_; 
v___x_4008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4008_, 0, v_bs_4004_);
lean_ctor_set(v___x_4008_, 1, v___y_4006_);
return v___x_4008_;
}
else
{
lean_object* v_v_4009_; lean_object* v_elseTk_4010_; lean_object* v_ifTk_4011_; lean_object* v_cond_4012_; lean_object* v_thenTk_4013_; lean_object* v_body_4014_; lean_object* v___x_4016_; uint8_t v_isShared_4017_; uint8_t v_isSharedCheck_4075_; 
v_v_4009_ = lean_array_uget(v_bs_4004_, v_i_4003_);
v_elseTk_4010_ = lean_ctor_get(v_v_4009_, 0);
v_ifTk_4011_ = lean_ctor_get(v_v_4009_, 1);
v_cond_4012_ = lean_ctor_get(v_v_4009_, 2);
v_thenTk_4013_ = lean_ctor_get(v_v_4009_, 3);
v_body_4014_ = lean_ctor_get(v_v_4009_, 4);
v_isSharedCheck_4075_ = !lean_is_exclusive(v_v_4009_);
if (v_isSharedCheck_4075_ == 0)
{
v___x_4016_ = v_v_4009_;
v_isShared_4017_ = v_isSharedCheck_4075_;
goto v_resetjp_4015_;
}
else
{
lean_inc(v_body_4014_);
lean_inc(v_thenTk_4013_);
lean_inc(v_cond_4012_);
lean_inc(v_ifTk_4011_);
lean_inc(v_elseTk_4010_);
lean_dec(v_v_4009_);
v___x_4016_ = lean_box(0);
v_isShared_4017_ = v_isSharedCheck_4075_;
goto v_resetjp_4015_;
}
v_resetjp_4015_:
{
lean_object* v___x_4018_; 
v___x_4018_ = l_Lean_Fmt_fmt(v_elseTk_4010_, v___y_4005_, v___y_4006_);
if (lean_ptr_tag(v___x_4018_) == 0)
{
lean_object* v_a_4019_; lean_object* v_a_4020_; lean_object* v___x_4021_; 
v_a_4019_ = lean_ctor_get(v___x_4018_, 0);
lean_inc(v_a_4019_);
v_a_4020_ = lean_ctor_get(v___x_4018_, 1);
lean_inc(v_a_4020_);
lean_dec_ref_known(v___x_4018_, 2);
v___x_4021_ = l_Lean_Fmt_fmt(v_ifTk_4011_, v___y_4005_, v_a_4020_);
if (lean_ptr_tag(v___x_4021_) == 0)
{
lean_object* v_a_4022_; lean_object* v_a_4023_; lean_object* v___x_4024_; 
v_a_4022_ = lean_ctor_get(v___x_4021_, 0);
lean_inc(v_a_4022_);
v_a_4023_ = lean_ctor_get(v___x_4021_, 1);
lean_inc(v_a_4023_);
lean_dec_ref_known(v___x_4021_, 2);
v___x_4024_ = l_Lean_Fmt_fmt(v_thenTk_4013_, v___y_4005_, v_a_4023_);
if (lean_ptr_tag(v___x_4024_) == 0)
{
lean_object* v_a_4025_; lean_object* v_a_4026_; lean_object* v___x_4027_; 
v_a_4025_ = lean_ctor_get(v___x_4024_, 0);
lean_inc(v_a_4025_);
v_a_4026_ = lean_ctor_get(v___x_4024_, 1);
lean_inc(v_a_4026_);
lean_dec_ref_known(v___x_4024_, 2);
v___x_4027_ = l_Lean_Fmt_fmt(v_body_4014_, v___y_4005_, v_a_4026_);
if (lean_ptr_tag(v___x_4027_) == 0)
{
lean_object* v_a_4028_; lean_object* v_a_4029_; lean_object* v___x_4030_; lean_object* v_bs_x27_4031_; lean_object* v___x_4033_; 
v_a_4028_ = lean_ctor_get(v___x_4027_, 0);
lean_inc(v_a_4028_);
v_a_4029_ = lean_ctor_get(v___x_4027_, 1);
lean_inc(v_a_4029_);
lean_dec_ref_known(v___x_4027_, 2);
v___x_4030_ = lean_unsigned_to_nat(0u);
v_bs_x27_4031_ = lean_array_uset(v_bs_4004_, v_i_4003_, v___x_4030_);
if (v_isShared_4017_ == 0)
{
lean_ctor_set(v___x_4016_, 4, v_a_4028_);
lean_ctor_set(v___x_4016_, 3, v_a_4025_);
lean_ctor_set(v___x_4016_, 1, v_a_4022_);
lean_ctor_set(v___x_4016_, 0, v_a_4019_);
v___x_4033_ = v___x_4016_;
goto v_reusejp_4032_;
}
else
{
lean_object* v_reuseFailAlloc_4038_; 
v_reuseFailAlloc_4038_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4038_, 0, v_a_4019_);
lean_ctor_set(v_reuseFailAlloc_4038_, 1, v_a_4022_);
lean_ctor_set(v_reuseFailAlloc_4038_, 2, v_cond_4012_);
lean_ctor_set(v_reuseFailAlloc_4038_, 3, v_a_4025_);
lean_ctor_set(v_reuseFailAlloc_4038_, 4, v_a_4028_);
v___x_4033_ = v_reuseFailAlloc_4038_;
goto v_reusejp_4032_;
}
v_reusejp_4032_:
{
size_t v___x_4034_; size_t v___x_4035_; lean_object* v___x_4036_; 
v___x_4034_ = ((size_t)1ULL);
v___x_4035_ = lean_usize_add(v_i_4003_, v___x_4034_);
v___x_4036_ = lean_array_uset(v_bs_x27_4031_, v_i_4003_, v___x_4033_);
v_i_4003_ = v___x_4035_;
v_bs_4004_ = v___x_4036_;
v___y_4006_ = v_a_4029_;
goto _start;
}
}
else
{
lean_object* v_a_4039_; lean_object* v_a_4040_; lean_object* v___x_4042_; uint8_t v_isShared_4043_; uint8_t v_isSharedCheck_4047_; 
lean_dec(v_a_4025_);
lean_dec(v_a_4022_);
lean_dec(v_a_4019_);
lean_del_object(v___x_4016_);
lean_dec_ref(v_cond_4012_);
lean_dec_ref(v_bs_4004_);
v_a_4039_ = lean_ctor_get(v___x_4027_, 0);
v_a_4040_ = lean_ctor_get(v___x_4027_, 1);
v_isSharedCheck_4047_ = !lean_is_exclusive(v___x_4027_);
if (v_isSharedCheck_4047_ == 0)
{
v___x_4042_ = v___x_4027_;
v_isShared_4043_ = v_isSharedCheck_4047_;
goto v_resetjp_4041_;
}
else
{
lean_inc(v_a_4040_);
lean_inc(v_a_4039_);
lean_dec(v___x_4027_);
v___x_4042_ = lean_box(0);
v_isShared_4043_ = v_isSharedCheck_4047_;
goto v_resetjp_4041_;
}
v_resetjp_4041_:
{
lean_object* v___x_4045_; 
if (v_isShared_4043_ == 0)
{
v___x_4045_ = v___x_4042_;
goto v_reusejp_4044_;
}
else
{
lean_object* v_reuseFailAlloc_4046_; 
v_reuseFailAlloc_4046_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4046_, 0, v_a_4039_);
lean_ctor_set(v_reuseFailAlloc_4046_, 1, v_a_4040_);
v___x_4045_ = v_reuseFailAlloc_4046_;
goto v_reusejp_4044_;
}
v_reusejp_4044_:
{
return v___x_4045_;
}
}
}
}
else
{
lean_object* v_a_4048_; lean_object* v_a_4049_; lean_object* v___x_4051_; uint8_t v_isShared_4052_; uint8_t v_isSharedCheck_4056_; 
lean_dec(v_a_4022_);
lean_dec(v_a_4019_);
lean_del_object(v___x_4016_);
lean_dec(v_body_4014_);
lean_dec_ref(v_cond_4012_);
lean_dec_ref(v_bs_4004_);
v_a_4048_ = lean_ctor_get(v___x_4024_, 0);
v_a_4049_ = lean_ctor_get(v___x_4024_, 1);
v_isSharedCheck_4056_ = !lean_is_exclusive(v___x_4024_);
if (v_isSharedCheck_4056_ == 0)
{
v___x_4051_ = v___x_4024_;
v_isShared_4052_ = v_isSharedCheck_4056_;
goto v_resetjp_4050_;
}
else
{
lean_inc(v_a_4049_);
lean_inc(v_a_4048_);
lean_dec(v___x_4024_);
v___x_4051_ = lean_box(0);
v_isShared_4052_ = v_isSharedCheck_4056_;
goto v_resetjp_4050_;
}
v_resetjp_4050_:
{
lean_object* v___x_4054_; 
if (v_isShared_4052_ == 0)
{
v___x_4054_ = v___x_4051_;
goto v_reusejp_4053_;
}
else
{
lean_object* v_reuseFailAlloc_4055_; 
v_reuseFailAlloc_4055_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4055_, 0, v_a_4048_);
lean_ctor_set(v_reuseFailAlloc_4055_, 1, v_a_4049_);
v___x_4054_ = v_reuseFailAlloc_4055_;
goto v_reusejp_4053_;
}
v_reusejp_4053_:
{
return v___x_4054_;
}
}
}
}
else
{
lean_object* v_a_4057_; lean_object* v_a_4058_; lean_object* v___x_4060_; uint8_t v_isShared_4061_; uint8_t v_isSharedCheck_4065_; 
lean_dec(v_a_4019_);
lean_del_object(v___x_4016_);
lean_dec(v_body_4014_);
lean_dec(v_thenTk_4013_);
lean_dec_ref(v_cond_4012_);
lean_dec_ref(v_bs_4004_);
v_a_4057_ = lean_ctor_get(v___x_4021_, 0);
v_a_4058_ = lean_ctor_get(v___x_4021_, 1);
v_isSharedCheck_4065_ = !lean_is_exclusive(v___x_4021_);
if (v_isSharedCheck_4065_ == 0)
{
v___x_4060_ = v___x_4021_;
v_isShared_4061_ = v_isSharedCheck_4065_;
goto v_resetjp_4059_;
}
else
{
lean_inc(v_a_4058_);
lean_inc(v_a_4057_);
lean_dec(v___x_4021_);
v___x_4060_ = lean_box(0);
v_isShared_4061_ = v_isSharedCheck_4065_;
goto v_resetjp_4059_;
}
v_resetjp_4059_:
{
lean_object* v___x_4063_; 
if (v_isShared_4061_ == 0)
{
v___x_4063_ = v___x_4060_;
goto v_reusejp_4062_;
}
else
{
lean_object* v_reuseFailAlloc_4064_; 
v_reuseFailAlloc_4064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4064_, 0, v_a_4057_);
lean_ctor_set(v_reuseFailAlloc_4064_, 1, v_a_4058_);
v___x_4063_ = v_reuseFailAlloc_4064_;
goto v_reusejp_4062_;
}
v_reusejp_4062_:
{
return v___x_4063_;
}
}
}
}
else
{
lean_object* v_a_4066_; lean_object* v_a_4067_; lean_object* v___x_4069_; uint8_t v_isShared_4070_; uint8_t v_isSharedCheck_4074_; 
lean_del_object(v___x_4016_);
lean_dec(v_body_4014_);
lean_dec(v_thenTk_4013_);
lean_dec_ref(v_cond_4012_);
lean_dec(v_ifTk_4011_);
lean_dec_ref(v_bs_4004_);
v_a_4066_ = lean_ctor_get(v___x_4018_, 0);
v_a_4067_ = lean_ctor_get(v___x_4018_, 1);
v_isSharedCheck_4074_ = !lean_is_exclusive(v___x_4018_);
if (v_isSharedCheck_4074_ == 0)
{
v___x_4069_ = v___x_4018_;
v_isShared_4070_ = v_isSharedCheck_4074_;
goto v_resetjp_4068_;
}
else
{
lean_inc(v_a_4067_);
lean_inc(v_a_4066_);
lean_dec(v___x_4018_);
v___x_4069_ = lean_box(0);
v_isShared_4070_ = v_isSharedCheck_4074_;
goto v_resetjp_4068_;
}
v_resetjp_4068_:
{
lean_object* v___x_4072_; 
if (v_isShared_4070_ == 0)
{
v___x_4072_ = v___x_4069_;
goto v_reusejp_4071_;
}
else
{
lean_object* v_reuseFailAlloc_4073_; 
v_reuseFailAlloc_4073_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4073_, 0, v_a_4066_);
lean_ctor_set(v_reuseFailAlloc_4073_, 1, v_a_4067_);
v___x_4072_ = v_reuseFailAlloc_4073_;
goto v_reusejp_4071_;
}
v_reusejp_4071_:
{
return v___x_4072_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1___boxed(lean_object* v_sz_4076_, lean_object* v_i_4077_, lean_object* v_bs_4078_, lean_object* v___y_4079_, lean_object* v___y_4080_){
_start:
{
size_t v_sz_boxed_4081_; size_t v_i_boxed_4082_; lean_object* v_res_4083_; 
v_sz_boxed_4081_ = lean_unbox_usize(v_sz_4076_);
lean_dec(v_sz_4076_);
v_i_boxed_4082_ = lean_unbox_usize(v_i_4077_);
lean_dec(v_i_4077_);
v_res_4083_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(v_sz_boxed_4081_, v_i_boxed_4082_, v_bs_4078_, v___y_4079_, v___y_4080_);
lean_dec_ref(v___y_4079_);
return v_res_4083_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(lean_object* v_a_4084_, lean_object* v_x_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_){
_start:
{
lean_object* v___x_4088_; lean_object* v___x_4089_; 
v___x_4088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4088_, 0, v_a_4084_);
v___x_4089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4089_, 0, v___x_4088_);
lean_ctor_set(v___x_4089_, 1, v___y_4087_);
return v___x_4089_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0___boxed(lean_object* v_a_4090_, lean_object* v_x_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_){
_start:
{
lean_object* v_res_4094_; 
v_res_4094_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4090_, v_x_4091_, v___y_4092_, v___y_4093_);
lean_dec_ref(v___y_4092_);
lean_dec_ref(v_x_4091_);
return v_res_4094_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(lean_object* v___x_4095_, lean_object* v_val_4096_, lean_object* v_elseIfs_4097_, lean_object* v_ifTk_4098_, lean_object* v_cond_4099_, lean_object* v_thenTk_4100_, lean_object* v_thenBody_4101_, lean_object* v_a_4102_, lean_object* v_____r_4103_, lean_object* v_elseBody_4104_, lean_object* v___y_4105_, lean_object* v___y_4106_){
_start:
{
lean_object* v___x_4107_; lean_object* v___x_4108_; 
lean_inc(v_elseBody_4104_);
v___x_4107_ = l_Lean_Syntax_getKind(v_elseBody_4104_);
v___x_4108_ = l_Lean_Fmt_getConditionalFormatter_x3f(v___x_4095_, v___x_4107_);
lean_dec(v___x_4107_);
if (lean_obj_tag(v___x_4108_) == 1)
{
lean_object* v_val_4109_; lean_object* v___x_4111_; uint8_t v_isShared_4112_; uint8_t v_isSharedCheck_4169_; 
v_val_4109_ = lean_ctor_get(v___x_4108_, 0);
v_isSharedCheck_4169_ = !lean_is_exclusive(v___x_4108_);
if (v_isSharedCheck_4169_ == 0)
{
v___x_4111_ = v___x_4108_;
v_isShared_4112_ = v_isSharedCheck_4169_;
goto v_resetjp_4110_;
}
else
{
lean_inc(v_val_4109_);
lean_dec(v___x_4108_);
v___x_4111_ = lean_box(0);
v_isShared_4112_ = v_isSharedCheck_4169_;
goto v_resetjp_4110_;
}
v_resetjp_4110_:
{
lean_object* v___x_4113_; 
lean_inc_ref(v___y_4105_);
v___x_4113_ = lean_apply_3(v_val_4109_, v_elseBody_4104_, v___y_4105_, v___y_4106_);
if (lean_ptr_tag(v___x_4113_) == 0)
{
lean_object* v_a_4114_; 
v_a_4114_ = lean_ctor_get(v___x_4113_, 0);
lean_inc(v_a_4114_);
if (lean_obj_tag(v_a_4114_) == 1)
{
lean_object* v_val_4115_; lean_object* v___x_4117_; uint8_t v_isShared_4118_; uint8_t v_isSharedCheck_4147_; 
lean_del_object(v___x_4111_);
lean_dec_ref(v_a_4102_);
v_val_4115_ = lean_ctor_get(v_a_4114_, 0);
v_isSharedCheck_4147_ = !lean_is_exclusive(v_a_4114_);
if (v_isSharedCheck_4147_ == 0)
{
v___x_4117_ = v_a_4114_;
v_isShared_4118_ = v_isSharedCheck_4147_;
goto v_resetjp_4116_;
}
else
{
lean_inc(v_val_4115_);
lean_dec(v_a_4114_);
v___x_4117_ = lean_box(0);
v_isShared_4118_ = v_isSharedCheck_4147_;
goto v_resetjp_4116_;
}
v_resetjp_4116_:
{
lean_object* v_a_4119_; lean_object* v___x_4121_; uint8_t v_isShared_4122_; uint8_t v_isSharedCheck_4145_; 
v_a_4119_ = lean_ctor_get(v___x_4113_, 1);
v_isSharedCheck_4145_ = !lean_is_exclusive(v___x_4113_);
if (v_isSharedCheck_4145_ == 0)
{
lean_object* v_unused_4146_; 
v_unused_4146_ = lean_ctor_get(v___x_4113_, 0);
lean_dec(v_unused_4146_);
v___x_4121_ = v___x_4113_;
v_isShared_4122_ = v_isSharedCheck_4145_;
goto v_resetjp_4120_;
}
else
{
lean_inc(v_a_4119_);
lean_dec(v___x_4113_);
v___x_4121_ = lean_box(0);
v_isShared_4122_ = v_isSharedCheck_4145_;
goto v_resetjp_4120_;
}
v_resetjp_4120_:
{
lean_object* v_ifTk_4123_; lean_object* v_cond_4124_; lean_object* v_thenTk_4125_; lean_object* v_thenBody_4126_; lean_object* v_elseTk_x3f_4127_; lean_object* v_elseBody_x3f_4128_; lean_object* v___x_4130_; uint8_t v_isShared_4131_; uint8_t v_isSharedCheck_4143_; 
v_ifTk_4123_ = lean_ctor_get(v_val_4115_, 0);
v_cond_4124_ = lean_ctor_get(v_val_4115_, 1);
v_thenTk_4125_ = lean_ctor_get(v_val_4115_, 2);
v_thenBody_4126_ = lean_ctor_get(v_val_4115_, 3);
v_elseTk_x3f_4127_ = lean_ctor_get(v_val_4115_, 5);
v_elseBody_x3f_4128_ = lean_ctor_get(v_val_4115_, 6);
v_isSharedCheck_4143_ = !lean_is_exclusive(v_val_4115_);
if (v_isSharedCheck_4143_ == 0)
{
lean_object* v_unused_4144_; 
v_unused_4144_ = lean_ctor_get(v_val_4115_, 4);
lean_dec(v_unused_4144_);
v___x_4130_ = v_val_4115_;
v_isShared_4131_ = v_isSharedCheck_4143_;
goto v_resetjp_4129_;
}
else
{
lean_inc(v_elseBody_x3f_4128_);
lean_inc(v_elseTk_x3f_4127_);
lean_inc(v_thenBody_4126_);
lean_inc(v_thenTk_4125_);
lean_inc(v_cond_4124_);
lean_inc(v_ifTk_4123_);
lean_dec(v_val_4115_);
v___x_4130_ = lean_box(0);
v_isShared_4131_ = v_isSharedCheck_4143_;
goto v_resetjp_4129_;
}
v_resetjp_4129_:
{
lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4135_; 
v___x_4132_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4132_, 0, v_val_4096_);
lean_ctor_set(v___x_4132_, 1, v_ifTk_4123_);
lean_ctor_set(v___x_4132_, 2, v_cond_4124_);
lean_ctor_set(v___x_4132_, 3, v_thenTk_4125_);
lean_ctor_set(v___x_4132_, 4, v_thenBody_4126_);
v___x_4133_ = lean_array_push(v_elseIfs_4097_, v___x_4132_);
if (v_isShared_4131_ == 0)
{
lean_ctor_set(v___x_4130_, 4, v___x_4133_);
lean_ctor_set(v___x_4130_, 3, v_thenBody_4101_);
lean_ctor_set(v___x_4130_, 2, v_thenTk_4100_);
lean_ctor_set(v___x_4130_, 1, v_cond_4099_);
lean_ctor_set(v___x_4130_, 0, v_ifTk_4098_);
v___x_4135_ = v___x_4130_;
goto v_reusejp_4134_;
}
else
{
lean_object* v_reuseFailAlloc_4142_; 
v_reuseFailAlloc_4142_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_4142_, 0, v_ifTk_4098_);
lean_ctor_set(v_reuseFailAlloc_4142_, 1, v_cond_4099_);
lean_ctor_set(v_reuseFailAlloc_4142_, 2, v_thenTk_4100_);
lean_ctor_set(v_reuseFailAlloc_4142_, 3, v_thenBody_4101_);
lean_ctor_set(v_reuseFailAlloc_4142_, 4, v___x_4133_);
lean_ctor_set(v_reuseFailAlloc_4142_, 5, v_elseTk_x3f_4127_);
lean_ctor_set(v_reuseFailAlloc_4142_, 6, v_elseBody_x3f_4128_);
v___x_4135_ = v_reuseFailAlloc_4142_;
goto v_reusejp_4134_;
}
v_reusejp_4134_:
{
lean_object* v___x_4137_; 
if (v_isShared_4118_ == 0)
{
lean_ctor_set(v___x_4117_, 0, v___x_4135_);
v___x_4137_ = v___x_4117_;
goto v_reusejp_4136_;
}
else
{
lean_object* v_reuseFailAlloc_4141_; 
v_reuseFailAlloc_4141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4141_, 0, v___x_4135_);
v___x_4137_ = v_reuseFailAlloc_4141_;
goto v_reusejp_4136_;
}
v_reusejp_4136_:
{
lean_object* v___x_4139_; 
if (v_isShared_4122_ == 0)
{
lean_ctor_set(v___x_4121_, 0, v___x_4137_);
v___x_4139_ = v___x_4121_;
goto v_reusejp_4138_;
}
else
{
lean_object* v_reuseFailAlloc_4140_; 
v_reuseFailAlloc_4140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4140_, 0, v___x_4137_);
lean_ctor_set(v_reuseFailAlloc_4140_, 1, v_a_4119_);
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
}
}
else
{
lean_object* v_a_4148_; lean_object* v___x_4150_; uint8_t v_isShared_4151_; uint8_t v_isSharedCheck_4158_; 
lean_dec(v_a_4114_);
lean_dec(v_thenBody_4101_);
lean_dec(v_thenTk_4100_);
lean_dec_ref(v_cond_4099_);
lean_dec(v_ifTk_4098_);
lean_dec_ref(v_elseIfs_4097_);
lean_dec(v_val_4096_);
v_a_4148_ = lean_ctor_get(v___x_4113_, 1);
v_isSharedCheck_4158_ = !lean_is_exclusive(v___x_4113_);
if (v_isSharedCheck_4158_ == 0)
{
lean_object* v_unused_4159_; 
v_unused_4159_ = lean_ctor_get(v___x_4113_, 0);
lean_dec(v_unused_4159_);
v___x_4150_ = v___x_4113_;
v_isShared_4151_ = v_isSharedCheck_4158_;
goto v_resetjp_4149_;
}
else
{
lean_inc(v_a_4148_);
lean_dec(v___x_4113_);
v___x_4150_ = lean_box(0);
v_isShared_4151_ = v_isSharedCheck_4158_;
goto v_resetjp_4149_;
}
v_resetjp_4149_:
{
lean_object* v___x_4153_; 
if (v_isShared_4112_ == 0)
{
lean_ctor_set_tag(v___x_4111_, 0);
lean_ctor_set(v___x_4111_, 0, v_a_4102_);
v___x_4153_ = v___x_4111_;
goto v_reusejp_4152_;
}
else
{
lean_object* v_reuseFailAlloc_4157_; 
v_reuseFailAlloc_4157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4157_, 0, v_a_4102_);
v___x_4153_ = v_reuseFailAlloc_4157_;
goto v_reusejp_4152_;
}
v_reusejp_4152_:
{
lean_object* v___x_4155_; 
if (v_isShared_4151_ == 0)
{
lean_ctor_set(v___x_4150_, 0, v___x_4153_);
v___x_4155_ = v___x_4150_;
goto v_reusejp_4154_;
}
else
{
lean_object* v_reuseFailAlloc_4156_; 
v_reuseFailAlloc_4156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4156_, 0, v___x_4153_);
lean_ctor_set(v_reuseFailAlloc_4156_, 1, v_a_4148_);
v___x_4155_ = v_reuseFailAlloc_4156_;
goto v_reusejp_4154_;
}
v_reusejp_4154_:
{
return v___x_4155_;
}
}
}
}
}
else
{
lean_object* v_a_4160_; lean_object* v_a_4161_; lean_object* v___x_4163_; uint8_t v_isShared_4164_; uint8_t v_isSharedCheck_4168_; 
lean_del_object(v___x_4111_);
lean_dec_ref(v_a_4102_);
lean_dec(v_thenBody_4101_);
lean_dec(v_thenTk_4100_);
lean_dec_ref(v_cond_4099_);
lean_dec(v_ifTk_4098_);
lean_dec_ref(v_elseIfs_4097_);
lean_dec(v_val_4096_);
v_a_4160_ = lean_ctor_get(v___x_4113_, 0);
v_a_4161_ = lean_ctor_get(v___x_4113_, 1);
v_isSharedCheck_4168_ = !lean_is_exclusive(v___x_4113_);
if (v_isSharedCheck_4168_ == 0)
{
v___x_4163_ = v___x_4113_;
v_isShared_4164_ = v_isSharedCheck_4168_;
goto v_resetjp_4162_;
}
else
{
lean_inc(v_a_4161_);
lean_inc(v_a_4160_);
lean_dec(v___x_4113_);
v___x_4163_ = lean_box(0);
v_isShared_4164_ = v_isSharedCheck_4168_;
goto v_resetjp_4162_;
}
v_resetjp_4162_:
{
lean_object* v___x_4166_; 
if (v_isShared_4164_ == 0)
{
v___x_4166_ = v___x_4163_;
goto v_reusejp_4165_;
}
else
{
lean_object* v_reuseFailAlloc_4167_; 
v_reuseFailAlloc_4167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4167_, 0, v_a_4160_);
lean_ctor_set(v_reuseFailAlloc_4167_, 1, v_a_4161_);
v___x_4166_ = v_reuseFailAlloc_4167_;
goto v_reusejp_4165_;
}
v_reusejp_4165_:
{
return v___x_4166_;
}
}
}
}
}
else
{
lean_object* v___x_4170_; lean_object* v___x_4171_; 
lean_dec(v___x_4108_);
lean_dec(v_elseBody_4104_);
lean_dec(v_thenBody_4101_);
lean_dec(v_thenTk_4100_);
lean_dec_ref(v_cond_4099_);
lean_dec(v_ifTk_4098_);
lean_dec_ref(v_elseIfs_4097_);
lean_dec(v_val_4096_);
v___x_4170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4170_, 0, v_a_4102_);
v___x_4171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4171_, 0, v___x_4170_);
lean_ctor_set(v___x_4171_, 1, v___y_4106_);
return v___x_4171_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1___boxed(lean_object* v___x_4172_, lean_object* v_val_4173_, lean_object* v_elseIfs_4174_, lean_object* v_ifTk_4175_, lean_object* v_cond_4176_, lean_object* v_thenTk_4177_, lean_object* v_thenBody_4178_, lean_object* v_a_4179_, lean_object* v_____r_4180_, lean_object* v_elseBody_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_){
_start:
{
lean_object* v_res_4184_; 
v_res_4184_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4172_, v_val_4173_, v_elseIfs_4174_, v_ifTk_4175_, v_cond_4176_, v_thenTk_4177_, v_thenBody_4178_, v_a_4179_, v_____r_4180_, v_elseBody_4181_, v___y_4182_, v___y_4183_);
lean_dec_ref(v___y_4182_);
lean_dec_ref(v___x_4172_);
return v_res_4184_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(lean_object* v___x_4199_, lean_object* v_a_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_){
_start:
{
lean_object* v___y_4204_; lean_object* v_elseTk_x3f_4228_; 
v_elseTk_x3f_4228_ = lean_ctor_get(v_a_4200_, 5);
if (lean_obj_tag(v_elseTk_x3f_4228_) == 1)
{
lean_object* v_elseBody_x3f_4229_; 
v_elseBody_x3f_4229_ = lean_ctor_get(v_a_4200_, 6);
if (lean_obj_tag(v_elseBody_x3f_4229_) == 1)
{
lean_object* v_ifTk_4230_; lean_object* v_cond_4231_; lean_object* v_thenTk_4232_; lean_object* v_thenBody_4233_; lean_object* v_elseIfs_4234_; lean_object* v_val_4235_; lean_object* v_val_4236_; lean_object* v___x_4237_; uint8_t v___x_4238_; 
v_ifTk_4230_ = lean_ctor_get(v_a_4200_, 0);
lean_inc(v_ifTk_4230_);
v_cond_4231_ = lean_ctor_get(v_a_4200_, 1);
lean_inc_ref(v_cond_4231_);
v_thenTk_4232_ = lean_ctor_get(v_a_4200_, 2);
lean_inc(v_thenTk_4232_);
v_thenBody_4233_ = lean_ctor_get(v_a_4200_, 3);
lean_inc(v_thenBody_4233_);
v_elseIfs_4234_ = lean_ctor_get(v_a_4200_, 4);
lean_inc_ref(v_elseIfs_4234_);
v_val_4235_ = lean_ctor_get(v_elseTk_x3f_4228_, 0);
lean_inc(v_val_4235_);
v_val_4236_ = lean_ctor_get(v_elseBody_x3f_4229_, 0);
v___x_4237_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__3));
lean_inc(v_val_4236_);
v___x_4238_ = l_Lean_Syntax_isOfKind(v_val_4236_, v___x_4237_);
if (v___x_4238_ == 0)
{
lean_object* v___x_4239_; lean_object* v___x_4240_; 
lean_inc(v_val_4236_);
v___x_4239_ = lean_box(0);
v___x_4240_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4199_, v_val_4235_, v_elseIfs_4234_, v_ifTk_4230_, v_cond_4231_, v_thenTk_4232_, v_thenBody_4233_, v_a_4200_, v___x_4239_, v_val_4236_, v___y_4201_, v___y_4202_);
v___y_4204_ = v___x_4240_;
goto v___jp_4203_;
}
else
{
lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; uint8_t v___x_4244_; 
v___x_4241_ = lean_unsigned_to_nat(0u);
v___x_4242_ = l_Lean_Syntax_getArg(v_val_4236_, v___x_4241_);
v___x_4243_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___closed__5));
lean_inc(v___x_4242_);
v___x_4244_ = l_Lean_Syntax_isOfKind(v___x_4242_, v___x_4243_);
if (v___x_4244_ == 0)
{
lean_object* v___x_4245_; lean_object* v___x_4246_; 
lean_inc(v_val_4236_);
lean_dec(v___x_4242_);
v___x_4245_ = lean_box(0);
v___x_4246_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4199_, v_val_4235_, v_elseIfs_4234_, v_ifTk_4230_, v_cond_4231_, v_thenTk_4232_, v_thenBody_4233_, v_a_4200_, v___x_4245_, v_val_4236_, v___y_4201_, v___y_4202_);
v___y_4204_ = v___x_4246_;
goto v___jp_4203_;
}
else
{
lean_object* v___x_4247_; lean_object* v___x_4248_; uint8_t v___x_4249_; 
v___x_4247_ = l_Lean_Syntax_getArg(v___x_4242_, v___x_4241_);
lean_dec(v___x_4242_);
v___x_4248_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_4247_);
v___x_4249_ = l_Lean_Syntax_matchesNull(v___x_4247_, v___x_4248_);
if (v___x_4249_ == 0)
{
lean_object* v___x_4250_; lean_object* v___x_4251_; 
lean_inc(v_val_4236_);
lean_dec(v___x_4247_);
v___x_4250_ = lean_box(0);
v___x_4251_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4199_, v_val_4235_, v_elseIfs_4234_, v_ifTk_4230_, v_cond_4231_, v_thenTk_4232_, v_thenBody_4233_, v_a_4200_, v___x_4250_, v_val_4236_, v___y_4201_, v___y_4202_);
v___y_4204_ = v___x_4251_;
goto v___jp_4203_;
}
else
{
lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; 
v___x_4252_ = l_Lean_Syntax_getArg(v___x_4247_, v___x_4241_);
lean_dec(v___x_4247_);
v___x_4253_ = lean_box(0);
v___x_4254_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__1(v___x_4199_, v_val_4235_, v_elseIfs_4234_, v_ifTk_4230_, v_cond_4231_, v_thenTk_4232_, v_thenBody_4233_, v_a_4200_, v___x_4253_, v___x_4252_, v___y_4201_, v___y_4202_);
v___y_4204_ = v___x_4254_;
goto v___jp_4203_;
}
}
}
}
else
{
lean_object* v___x_4255_; lean_object* v___x_4256_; 
lean_inc(v_elseBody_x3f_4229_);
lean_inc_ref(v_elseTk_x3f_4228_);
v___x_4255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4255_, 0, v_elseTk_x3f_4228_);
lean_ctor_set(v___x_4255_, 1, v_elseBody_x3f_4229_);
v___x_4256_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4200_, v___x_4255_, v___y_4201_, v___y_4202_);
lean_dec_ref_known(v___x_4255_, 2);
v___y_4204_ = v___x_4256_;
goto v___jp_4203_;
}
}
else
{
lean_object* v_elseBody_x3f_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; 
v_elseBody_x3f_4257_ = lean_ctor_get(v_a_4200_, 6);
lean_inc(v_elseBody_x3f_4257_);
lean_inc(v_elseTk_x3f_4228_);
v___x_4258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4258_, 0, v_elseTk_x3f_4228_);
lean_ctor_set(v___x_4258_, 1, v_elseBody_x3f_4257_);
v___x_4259_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___lam__0(v_a_4200_, v___x_4258_, v___y_4201_, v___y_4202_);
lean_dec_ref_known(v___x_4258_, 2);
v___y_4204_ = v___x_4259_;
goto v___jp_4203_;
}
v___jp_4203_:
{
if (lean_ptr_tag(v___y_4204_) == 0)
{
lean_object* v_a_4205_; 
v_a_4205_ = lean_ctor_get(v___y_4204_, 0);
lean_inc(v_a_4205_);
if (lean_obj_tag(v_a_4205_) == 0)
{
lean_object* v_a_4206_; lean_object* v___x_4208_; uint8_t v_isShared_4209_; uint8_t v_isSharedCheck_4214_; 
v_a_4206_ = lean_ctor_get(v___y_4204_, 1);
v_isSharedCheck_4214_ = !lean_is_exclusive(v___y_4204_);
if (v_isSharedCheck_4214_ == 0)
{
lean_object* v_unused_4215_; 
v_unused_4215_ = lean_ctor_get(v___y_4204_, 0);
lean_dec(v_unused_4215_);
v___x_4208_ = v___y_4204_;
v_isShared_4209_ = v_isSharedCheck_4214_;
goto v_resetjp_4207_;
}
else
{
lean_inc(v_a_4206_);
lean_dec(v___y_4204_);
v___x_4208_ = lean_box(0);
v_isShared_4209_ = v_isSharedCheck_4214_;
goto v_resetjp_4207_;
}
v_resetjp_4207_:
{
lean_object* v_a_4210_; lean_object* v___x_4212_; 
v_a_4210_ = lean_ctor_get(v_a_4205_, 0);
lean_inc(v_a_4210_);
lean_dec_ref_known(v_a_4205_, 1);
if (v_isShared_4209_ == 0)
{
lean_ctor_set(v___x_4208_, 0, v_a_4210_);
v___x_4212_ = v___x_4208_;
goto v_reusejp_4211_;
}
else
{
lean_object* v_reuseFailAlloc_4213_; 
v_reuseFailAlloc_4213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4213_, 0, v_a_4210_);
lean_ctor_set(v_reuseFailAlloc_4213_, 1, v_a_4206_);
v___x_4212_ = v_reuseFailAlloc_4213_;
goto v_reusejp_4211_;
}
v_reusejp_4211_:
{
return v___x_4212_;
}
}
}
else
{
lean_object* v_a_4216_; lean_object* v_a_4217_; 
v_a_4216_ = lean_ctor_get(v___y_4204_, 1);
lean_inc(v_a_4216_);
lean_dec_ref_known(v___y_4204_, 2);
v_a_4217_ = lean_ctor_get(v_a_4205_, 0);
lean_inc(v_a_4217_);
lean_dec_ref_known(v_a_4205_, 1);
v_a_4200_ = v_a_4217_;
v___y_4202_ = v_a_4216_;
goto _start;
}
}
else
{
lean_object* v_a_4219_; lean_object* v_a_4220_; lean_object* v___x_4222_; uint8_t v_isShared_4223_; uint8_t v_isSharedCheck_4227_; 
v_a_4219_ = lean_ctor_get(v___y_4204_, 0);
v_a_4220_ = lean_ctor_get(v___y_4204_, 1);
v_isSharedCheck_4227_ = !lean_is_exclusive(v___y_4204_);
if (v_isSharedCheck_4227_ == 0)
{
v___x_4222_ = v___y_4204_;
v_isShared_4223_ = v_isSharedCheck_4227_;
goto v_resetjp_4221_;
}
else
{
lean_inc(v_a_4220_);
lean_inc(v_a_4219_);
lean_dec(v___y_4204_);
v___x_4222_ = lean_box(0);
v_isShared_4223_ = v_isSharedCheck_4227_;
goto v_resetjp_4221_;
}
v_resetjp_4221_:
{
lean_object* v___x_4225_; 
if (v_isShared_4223_ == 0)
{
v___x_4225_ = v___x_4222_;
goto v_reusejp_4224_;
}
else
{
lean_object* v_reuseFailAlloc_4226_; 
v_reuseFailAlloc_4226_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4226_, 0, v_a_4219_);
lean_ctor_set(v_reuseFailAlloc_4226_, 1, v_a_4220_);
v___x_4225_ = v_reuseFailAlloc_4226_;
goto v_reusejp_4224_;
}
v_reusejp_4224_:
{
return v___x_4225_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg___boxed(lean_object* v___x_4260_, lean_object* v_a_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_){
_start:
{
lean_object* v_res_4264_; 
v_res_4264_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v___x_4260_, v_a_4261_, v___y_4262_, v___y_4263_);
lean_dec_ref(v___y_4262_);
lean_dec_ref(v___x_4260_);
return v_res_4264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConditional(lean_object* v_initialFmt_4265_, lean_object* v_stx_4266_, lean_object* v_a_4267_, lean_object* v_a_4268_){
_start:
{
lean_object* v___y_4270_; uint8_t v___y_4271_; lean_object* v___y_4272_; lean_object* v___y_4273_; lean_object* v___y_4274_; lean_object* v___y_4275_; lean_object* v___y_4276_; lean_object* v___y_4277_; lean_object* v___y_4278_; uint8_t v___y_4282_; lean_object* v___y_4283_; lean_object* v___y_4284_; lean_object* v___y_4285_; lean_object* v___y_4286_; lean_object* v___y_4287_; lean_object* v___y_4288_; lean_object* v___y_4289_; lean_object* v___y_4290_; lean_object* v_env_4296_; lean_object* v___x_4297_; 
v_env_4296_ = lean_ctor_get(v_a_4267_, 0);
lean_inc_ref(v_a_4267_);
lean_inc(v_stx_4266_);
v___x_4297_ = lean_apply_3(v_initialFmt_4265_, v_stx_4266_, v_a_4267_, v_a_4268_);
if (lean_ptr_tag(v___x_4297_) == 0)
{
lean_object* v_a_4298_; 
v_a_4298_ = lean_ctor_get(v___x_4297_, 0);
lean_inc(v_a_4298_);
if (lean_obj_tag(v_a_4298_) == 1)
{
lean_object* v_a_4299_; lean_object* v_val_4300_; lean_object* v___x_4301_; 
v_a_4299_ = lean_ctor_get(v___x_4297_, 1);
lean_inc(v_a_4299_);
lean_dec_ref_known(v___x_4297_, 2);
v_val_4300_ = lean_ctor_get(v_a_4298_, 0);
lean_inc(v_val_4300_);
lean_dec_ref_known(v_a_4298_, 1);
v___x_4301_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtConditional_hasNewline(v_stx_4266_, v_a_4267_, v_a_4299_);
lean_dec(v_stx_4266_);
if (lean_ptr_tag(v___x_4301_) == 0)
{
lean_object* v_a_4302_; lean_object* v_a_4303_; uint8_t v___y_4305_; uint8_t v___x_4355_; 
v_a_4302_ = lean_ctor_get(v___x_4301_, 0);
lean_inc(v_a_4302_);
v_a_4303_ = lean_ctor_get(v___x_4301_, 1);
lean_inc(v_a_4303_);
lean_dec_ref_known(v___x_4301_, 2);
v___x_4355_ = lean_unbox(v_a_4302_);
lean_dec(v_a_4302_);
if (v___x_4355_ == 0)
{
uint8_t v___x_4356_; 
v___x_4356_ = 1;
v___y_4305_ = v___x_4356_;
goto v___jp_4304_;
}
else
{
uint8_t v___x_4357_; 
v___x_4357_ = 0;
v___y_4305_ = v___x_4357_;
goto v___jp_4304_;
}
v___jp_4304_:
{
lean_object* v___x_4306_; 
v___x_4306_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v_env_4296_, v_val_4300_, v_a_4267_, v_a_4303_);
if (lean_ptr_tag(v___x_4306_) == 0)
{
lean_object* v_a_4307_; lean_object* v_a_4308_; lean_object* v_ifTk_4309_; lean_object* v_cond_4310_; lean_object* v_thenTk_4311_; lean_object* v_thenBody_4312_; lean_object* v_elseIfs_4313_; lean_object* v_elseTk_x3f_4314_; lean_object* v_elseBody_x3f_4315_; lean_object* v___x_4316_; 
v_a_4307_ = lean_ctor_get(v___x_4306_, 0);
lean_inc(v_a_4307_);
v_a_4308_ = lean_ctor_get(v___x_4306_, 1);
lean_inc(v_a_4308_);
lean_dec_ref_known(v___x_4306_, 2);
v_ifTk_4309_ = lean_ctor_get(v_a_4307_, 0);
lean_inc(v_ifTk_4309_);
v_cond_4310_ = lean_ctor_get(v_a_4307_, 1);
lean_inc_ref(v_cond_4310_);
v_thenTk_4311_ = lean_ctor_get(v_a_4307_, 2);
lean_inc(v_thenTk_4311_);
v_thenBody_4312_ = lean_ctor_get(v_a_4307_, 3);
lean_inc(v_thenBody_4312_);
v_elseIfs_4313_ = lean_ctor_get(v_a_4307_, 4);
lean_inc_ref(v_elseIfs_4313_);
v_elseTk_x3f_4314_ = lean_ctor_get(v_a_4307_, 5);
lean_inc(v_elseTk_x3f_4314_);
v_elseBody_x3f_4315_ = lean_ctor_get(v_a_4307_, 6);
lean_inc(v_elseBody_x3f_4315_);
lean_dec(v_a_4307_);
v___x_4316_ = l_Lean_Fmt_fmt(v_ifTk_4309_, v_a_4267_, v_a_4308_);
if (lean_ptr_tag(v___x_4316_) == 0)
{
lean_object* v_a_4317_; lean_object* v_a_4318_; lean_object* v___x_4319_; 
v_a_4317_ = lean_ctor_get(v___x_4316_, 0);
lean_inc(v_a_4317_);
v_a_4318_ = lean_ctor_get(v___x_4316_, 1);
lean_inc(v_a_4318_);
lean_dec_ref_known(v___x_4316_, 2);
v___x_4319_ = l_Lean_Fmt_fmt(v_thenTk_4311_, v_a_4267_, v_a_4318_);
if (lean_ptr_tag(v___x_4319_) == 0)
{
lean_object* v_a_4320_; lean_object* v_a_4321_; lean_object* v___x_4322_; 
v_a_4320_ = lean_ctor_get(v___x_4319_, 0);
lean_inc(v_a_4320_);
v_a_4321_ = lean_ctor_get(v___x_4319_, 1);
lean_inc(v_a_4321_);
lean_dec_ref_known(v___x_4319_, 2);
v___x_4322_ = l_Lean_Fmt_fmt(v_thenBody_4312_, v_a_4267_, v_a_4321_);
if (lean_ptr_tag(v___x_4322_) == 0)
{
lean_object* v_a_4323_; lean_object* v_a_4324_; size_t v_sz_4325_; size_t v___x_4326_; lean_object* v___x_4327_; 
v_a_4323_ = lean_ctor_get(v___x_4322_, 0);
lean_inc(v_a_4323_);
v_a_4324_ = lean_ctor_get(v___x_4322_, 1);
lean_inc(v_a_4324_);
lean_dec_ref_known(v___x_4322_, 2);
v_sz_4325_ = lean_array_size(v_elseIfs_4313_);
v___x_4326_ = ((size_t)0ULL);
v___x_4327_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtConditional_spec__1(v_sz_4325_, v___x_4326_, v_elseIfs_4313_, v_a_4267_, v_a_4324_);
if (lean_ptr_tag(v___x_4327_) == 0)
{
if (!lean_is_scalar(v_elseTk_x3f_4314_))
{
lean_object* v_a_4331_; lean_object* v_a_4332_; lean_object* v_val_4333_; lean_object* v___x_4334_; 
v_a_4331_ = lean_ctor_get(v___x_4327_, 0);
lean_inc(v_a_4331_);
v_a_4332_ = lean_ctor_get(v___x_4327_, 1);
lean_inc(v_a_4332_);
lean_dec_ref_known(v___x_4327_, 2);
v_val_4333_ = lean_ctor_get(v_elseTk_x3f_4314_, 0);
lean_inc(v_val_4333_);
lean_dec_ref_known(v_elseTk_x3f_4314_, 1);
v___x_4334_ = l_Lean_Fmt_fmt(v_val_4333_, v_a_4267_, v_a_4332_);
if (lean_ptr_tag(v___x_4334_) == 0)
{
lean_object* v_a_4335_; lean_object* v_a_4336_; 
v_a_4335_ = lean_ctor_get(v___x_4334_, 0);
lean_inc(v_a_4335_);
v_a_4336_ = lean_ctor_get(v___x_4334_, 1);
lean_inc(v_a_4336_);
lean_dec_ref_known(v___x_4334_, 2);
v___y_4282_ = v___y_4305_;
v___y_4283_ = v_a_4336_;
v___y_4284_ = v_a_4323_;
v___y_4285_ = v_elseBody_x3f_4315_;
v___y_4286_ = v_a_4320_;
v___y_4287_ = v_a_4331_;
v___y_4288_ = v_cond_4310_;
v___y_4289_ = v_a_4317_;
v___y_4290_ = v_a_4335_;
goto v___jp_4281_;
}
else
{
lean_dec(v_a_4331_);
lean_dec(v_a_4323_);
lean_dec(v_a_4320_);
lean_dec(v_a_4317_);
lean_dec(v_elseBody_x3f_4315_);
lean_dec_ref(v_cond_4310_);
return v___x_4334_;
}
}
else
{
lean_object* v_a_4328_; lean_object* v_a_4329_; lean_object* v___x_4330_; 
v_a_4328_ = lean_ctor_get(v___x_4327_, 0);
lean_inc(v_a_4328_);
v_a_4329_ = lean_ctor_get(v___x_4327_, 1);
lean_inc(v_a_4329_);
lean_dec_ref_known(v___x_4327_, 2);
v___x_4330_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4282_ = v___y_4305_;
v___y_4283_ = v_a_4329_;
v___y_4284_ = v_a_4323_;
v___y_4285_ = v_elseBody_x3f_4315_;
v___y_4286_ = v_a_4320_;
v___y_4287_ = v_a_4328_;
v___y_4288_ = v_cond_4310_;
v___y_4289_ = v_a_4317_;
v___y_4290_ = v___x_4330_;
goto v___jp_4281_;
}
}
else
{
lean_object* v_a_4337_; lean_object* v_a_4338_; lean_object* v___x_4340_; uint8_t v_isShared_4341_; uint8_t v_isSharedCheck_4345_; 
lean_dec(v_a_4323_);
lean_dec(v_a_4320_);
lean_dec(v_a_4317_);
lean_dec(v_elseBody_x3f_4315_);
lean_dec(v_elseTk_x3f_4314_);
lean_dec_ref(v_cond_4310_);
v_a_4337_ = lean_ctor_get(v___x_4327_, 0);
v_a_4338_ = lean_ctor_get(v___x_4327_, 1);
v_isSharedCheck_4345_ = !lean_is_exclusive(v___x_4327_);
if (v_isSharedCheck_4345_ == 0)
{
v___x_4340_ = v___x_4327_;
v_isShared_4341_ = v_isSharedCheck_4345_;
goto v_resetjp_4339_;
}
else
{
lean_inc(v_a_4338_);
lean_inc(v_a_4337_);
lean_dec(v___x_4327_);
v___x_4340_ = lean_box(0);
v_isShared_4341_ = v_isSharedCheck_4345_;
goto v_resetjp_4339_;
}
v_resetjp_4339_:
{
lean_object* v___x_4343_; 
if (v_isShared_4341_ == 0)
{
v___x_4343_ = v___x_4340_;
goto v_reusejp_4342_;
}
else
{
lean_object* v_reuseFailAlloc_4344_; 
v_reuseFailAlloc_4344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4344_, 0, v_a_4337_);
lean_ctor_set(v_reuseFailAlloc_4344_, 1, v_a_4338_);
v___x_4343_ = v_reuseFailAlloc_4344_;
goto v_reusejp_4342_;
}
v_reusejp_4342_:
{
return v___x_4343_;
}
}
}
}
else
{
lean_dec(v_a_4320_);
lean_dec(v_a_4317_);
lean_dec(v_elseBody_x3f_4315_);
lean_dec(v_elseTk_x3f_4314_);
lean_dec_ref(v_elseIfs_4313_);
lean_dec_ref(v_cond_4310_);
return v___x_4322_;
}
}
else
{
lean_dec(v_a_4317_);
lean_dec(v_elseBody_x3f_4315_);
lean_dec(v_elseTk_x3f_4314_);
lean_dec_ref(v_elseIfs_4313_);
lean_dec(v_thenBody_4312_);
lean_dec_ref(v_cond_4310_);
return v___x_4319_;
}
}
else
{
lean_dec(v_elseBody_x3f_4315_);
lean_dec(v_elseTk_x3f_4314_);
lean_dec_ref(v_elseIfs_4313_);
lean_dec(v_thenBody_4312_);
lean_dec(v_thenTk_4311_);
lean_dec_ref(v_cond_4310_);
return v___x_4316_;
}
}
else
{
lean_object* v_a_4346_; lean_object* v_a_4347_; lean_object* v___x_4349_; uint8_t v_isShared_4350_; uint8_t v_isSharedCheck_4354_; 
v_a_4346_ = lean_ctor_get(v___x_4306_, 0);
v_a_4347_ = lean_ctor_get(v___x_4306_, 1);
v_isSharedCheck_4354_ = !lean_is_exclusive(v___x_4306_);
if (v_isSharedCheck_4354_ == 0)
{
v___x_4349_ = v___x_4306_;
v_isShared_4350_ = v_isSharedCheck_4354_;
goto v_resetjp_4348_;
}
else
{
lean_inc(v_a_4347_);
lean_inc(v_a_4346_);
lean_dec(v___x_4306_);
v___x_4349_ = lean_box(0);
v_isShared_4350_ = v_isSharedCheck_4354_;
goto v_resetjp_4348_;
}
v_resetjp_4348_:
{
lean_object* v___x_4352_; 
if (v_isShared_4350_ == 0)
{
v___x_4352_ = v___x_4349_;
goto v_reusejp_4351_;
}
else
{
lean_object* v_reuseFailAlloc_4353_; 
v_reuseFailAlloc_4353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4353_, 0, v_a_4346_);
lean_ctor_set(v_reuseFailAlloc_4353_, 1, v_a_4347_);
v___x_4352_ = v_reuseFailAlloc_4353_;
goto v_reusejp_4351_;
}
v_reusejp_4351_:
{
return v___x_4352_;
}
}
}
}
}
else
{
lean_object* v_a_4358_; lean_object* v_a_4359_; lean_object* v___x_4361_; uint8_t v_isShared_4362_; uint8_t v_isSharedCheck_4366_; 
lean_dec(v_val_4300_);
v_a_4358_ = lean_ctor_get(v___x_4301_, 0);
v_a_4359_ = lean_ctor_get(v___x_4301_, 1);
v_isSharedCheck_4366_ = !lean_is_exclusive(v___x_4301_);
if (v_isSharedCheck_4366_ == 0)
{
v___x_4361_ = v___x_4301_;
v_isShared_4362_ = v_isSharedCheck_4366_;
goto v_resetjp_4360_;
}
else
{
lean_inc(v_a_4359_);
lean_inc(v_a_4358_);
lean_dec(v___x_4301_);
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
else
{
lean_object* v_a_4367_; lean_object* v___x_4369_; uint8_t v_isShared_4370_; uint8_t v_isSharedCheck_4375_; 
lean_dec(v_a_4298_);
lean_dec(v_stx_4266_);
v_a_4367_ = lean_ctor_get(v___x_4297_, 1);
v_isSharedCheck_4375_ = !lean_is_exclusive(v___x_4297_);
if (v_isSharedCheck_4375_ == 0)
{
lean_object* v_unused_4376_; 
v_unused_4376_ = lean_ctor_get(v___x_4297_, 0);
lean_dec(v_unused_4376_);
v___x_4369_ = v___x_4297_;
v_isShared_4370_ = v_isSharedCheck_4375_;
goto v_resetjp_4368_;
}
else
{
lean_inc(v_a_4367_);
lean_dec(v___x_4297_);
v___x_4369_ = lean_box(0);
v_isShared_4370_ = v_isSharedCheck_4375_;
goto v_resetjp_4368_;
}
v_resetjp_4368_:
{
lean_object* v___x_4371_; lean_object* v___x_4373_; 
v___x_4371_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_4370_ == 0)
{
lean_ctor_set_tag(v___x_4369_, 1);
lean_ctor_set(v___x_4369_, 0, v___x_4371_);
v___x_4373_ = v___x_4369_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4374_; 
v_reuseFailAlloc_4374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4374_, 0, v___x_4371_);
lean_ctor_set(v_reuseFailAlloc_4374_, 1, v_a_4367_);
v___x_4373_ = v_reuseFailAlloc_4374_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
return v___x_4373_;
}
}
}
}
else
{
lean_object* v_a_4377_; lean_object* v_a_4378_; lean_object* v___x_4380_; uint8_t v_isShared_4381_; uint8_t v_isSharedCheck_4385_; 
lean_dec(v_stx_4266_);
v_a_4377_ = lean_ctor_get(v___x_4297_, 0);
v_a_4378_ = lean_ctor_get(v___x_4297_, 1);
v_isSharedCheck_4385_ = !lean_is_exclusive(v___x_4297_);
if (v_isSharedCheck_4385_ == 0)
{
v___x_4380_ = v___x_4297_;
v_isShared_4381_ = v_isSharedCheck_4385_;
goto v_resetjp_4379_;
}
else
{
lean_inc(v_a_4378_);
lean_inc(v_a_4377_);
lean_dec(v___x_4297_);
v___x_4380_ = lean_box(0);
v_isShared_4381_ = v_isSharedCheck_4385_;
goto v_resetjp_4379_;
}
v_resetjp_4379_:
{
lean_object* v___x_4383_; 
if (v_isShared_4381_ == 0)
{
v___x_4383_ = v___x_4380_;
goto v_reusejp_4382_;
}
else
{
lean_object* v_reuseFailAlloc_4384_; 
v_reuseFailAlloc_4384_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4384_, 0, v_a_4377_);
lean_ctor_set(v_reuseFailAlloc_4384_, 1, v_a_4378_);
v___x_4383_ = v_reuseFailAlloc_4384_;
goto v_reusejp_4382_;
}
v_reusejp_4382_:
{
return v___x_4383_;
}
}
}
v___jp_4269_:
{
lean_object* v___x_4279_; lean_object* v___x_4280_; 
v___x_4279_ = l_Lean_Fmt_Layouts_conditional(v___y_4277_, v___y_4276_, v___y_4274_, v___y_4273_, v___y_4275_, v___y_4272_, v___y_4278_, v___y_4271_);
lean_dec_ref(v___y_4275_);
v___x_4280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4280_, 0, v___x_4279_);
lean_ctor_set(v___x_4280_, 1, v___y_4270_);
return v___x_4280_;
}
v___jp_4281_:
{
if (!lean_is_scalar(v___y_4285_))
{
lean_object* v_val_4292_; lean_object* v___x_4293_; 
v_val_4292_ = lean_ctor_get(v___y_4285_, 0);
lean_inc(v_val_4292_);
lean_dec_ref_known(v___y_4285_, 1);
v___x_4293_ = l_Lean_Fmt_fmt(v_val_4292_, v_a_4267_, v___y_4283_);
if (lean_ptr_tag(v___x_4293_) == 0)
{
lean_object* v_a_4294_; lean_object* v_a_4295_; 
v_a_4294_ = lean_ctor_get(v___x_4293_, 0);
lean_inc(v_a_4294_);
v_a_4295_ = lean_ctor_get(v___x_4293_, 1);
lean_inc(v_a_4295_);
lean_dec_ref_known(v___x_4293_, 2);
v___y_4270_ = v_a_4295_;
v___y_4271_ = v___y_4282_;
v___y_4272_ = v___y_4290_;
v___y_4273_ = v___y_4284_;
v___y_4274_ = v___y_4286_;
v___y_4275_ = v___y_4287_;
v___y_4276_ = v___y_4288_;
v___y_4277_ = v___y_4289_;
v___y_4278_ = v_a_4294_;
goto v___jp_4269_;
}
else
{
lean_dec_ref(v___y_4290_);
lean_dec_ref(v___y_4289_);
lean_dec_ref(v___y_4288_);
lean_dec_ref(v___y_4287_);
lean_dec_ref(v___y_4286_);
lean_dec_ref(v___y_4284_);
return v___x_4293_;
}
}
else
{
lean_object* v___x_4291_; 
v___x_4291_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4270_ = v___y_4283_;
v___y_4271_ = v___y_4282_;
v___y_4272_ = v___y_4290_;
v___y_4273_ = v___y_4284_;
v___y_4274_ = v___y_4286_;
v___y_4275_ = v___y_4287_;
v___y_4276_ = v___y_4288_;
v___y_4277_ = v___y_4289_;
v___y_4278_ = v___x_4291_;
goto v___jp_4269_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtConditional___boxed(lean_object* v_initialFmt_4386_, lean_object* v_stx_4387_, lean_object* v_a_4388_, lean_object* v_a_4389_){
_start:
{
lean_object* v_res_4390_; 
v_res_4390_ = l_Lean_Fmt_fmtConditional(v_initialFmt_4386_, v_stx_4387_, v_a_4388_, v_a_4389_);
lean_dec_ref(v_a_4388_);
return v_res_4390_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0(lean_object* v___x_4391_, lean_object* v_inst_4392_, lean_object* v_a_4393_, lean_object* v___y_4394_, lean_object* v___y_4395_){
_start:
{
lean_object* v___x_4396_; 
v___x_4396_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___redArg(v___x_4391_, v_a_4393_, v___y_4394_, v___y_4395_);
return v___x_4396_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0___boxed(lean_object* v___x_4397_, lean_object* v_inst_4398_, lean_object* v_a_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_){
_start:
{
lean_object* v_res_4402_; 
v_res_4402_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Fmt_fmtConditional_spec__0(v___x_4397_, v_inst_4398_, v_a_4399_, v___y_4400_, v___y_4401_);
lean_dec_ref(v___y_4400_);
lean_dec_ref(v___x_4397_);
return v_res_4402_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(size_t v_sz_4403_, size_t v_i_4404_, lean_object* v_bs_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_){
_start:
{
uint8_t v___x_4408_; 
v___x_4408_ = lean_usize_dec_lt(v_i_4404_, v_sz_4403_);
if (v___x_4408_ == 0)
{
lean_object* v___x_4409_; 
v___x_4409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4409_, 0, v_bs_4405_);
lean_ctor_set(v___x_4409_, 1, v___y_4407_);
return v___x_4409_;
}
else
{
lean_object* v_v_4410_; size_t v_sz_4411_; size_t v___x_4412_; lean_object* v___x_4413_; 
v_v_4410_ = lean_array_uget_borrowed(v_bs_4405_, v_i_4404_);
v_sz_4411_ = lean_array_size(v_v_4410_);
v___x_4412_ = ((size_t)0ULL);
lean_inc(v_v_4410_);
v___x_4413_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_4411_, v___x_4412_, v_v_4410_, v___y_4406_, v___y_4407_);
if (lean_ptr_tag(v___x_4413_) == 0)
{
lean_object* v_a_4414_; lean_object* v_a_4415_; lean_object* v___x_4416_; lean_object* v_bs_x27_4417_; size_t v___x_4418_; size_t v___x_4419_; lean_object* v___x_4420_; 
v_a_4414_ = lean_ctor_get(v___x_4413_, 0);
lean_inc(v_a_4414_);
v_a_4415_ = lean_ctor_get(v___x_4413_, 1);
lean_inc(v_a_4415_);
lean_dec_ref_known(v___x_4413_, 2);
v___x_4416_ = lean_unsigned_to_nat(0u);
v_bs_x27_4417_ = lean_array_uset(v_bs_4405_, v_i_4404_, v___x_4416_);
v___x_4418_ = ((size_t)1ULL);
v___x_4419_ = lean_usize_add(v_i_4404_, v___x_4418_);
v___x_4420_ = lean_array_uset(v_bs_x27_4417_, v_i_4404_, v_a_4414_);
v_i_4404_ = v___x_4419_;
v_bs_4405_ = v___x_4420_;
v___y_4407_ = v_a_4415_;
goto _start;
}
else
{
lean_dec_ref(v_bs_4405_);
return v___x_4413_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0___boxed(lean_object* v_sz_4422_, lean_object* v_i_4423_, lean_object* v_bs_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_){
_start:
{
size_t v_sz_boxed_4427_; size_t v_i_boxed_4428_; lean_object* v_res_4429_; 
v_sz_boxed_4427_ = lean_unbox_usize(v_sz_4422_);
lean_dec(v_sz_4422_);
v_i_boxed_4428_ = lean_unbox_usize(v_i_4423_);
lean_dec(v_i_4423_);
v_res_4429_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(v_sz_boxed_4427_, v_i_boxed_4428_, v_bs_4424_, v___y_4425_, v___y_4426_);
lean_dec_ref(v___y_4425_);
return v_res_4429_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(size_t v_sz_4430_, size_t v_i_4431_, lean_object* v_bs_4432_, lean_object* v___y_4433_, lean_object* v___y_4434_){
_start:
{
uint8_t v___x_4435_; 
v___x_4435_ = lean_usize_dec_lt(v_i_4431_, v_sz_4430_);
if (v___x_4435_ == 0)
{
lean_object* v___x_4436_; 
v___x_4436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4436_, 0, v_bs_4432_);
lean_ctor_set(v___x_4436_, 1, v___y_4434_);
return v___x_4436_;
}
else
{
lean_object* v_v_4437_; size_t v_sz_4438_; size_t v___x_4439_; lean_object* v___x_4440_; 
v_v_4437_ = lean_array_uget_borrowed(v_bs_4432_, v_i_4431_);
v_sz_4438_ = lean_array_size(v_v_4437_);
v___x_4439_ = ((size_t)0ULL);
lean_inc(v_v_4437_);
v___x_4440_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__0(v_sz_4438_, v___x_4439_, v_v_4437_, v___y_4433_, v___y_4434_);
if (lean_ptr_tag(v___x_4440_) == 0)
{
lean_object* v_a_4441_; lean_object* v_a_4442_; lean_object* v___x_4443_; lean_object* v_bs_x27_4444_; size_t v___x_4445_; size_t v___x_4446_; lean_object* v___x_4447_; 
v_a_4441_ = lean_ctor_get(v___x_4440_, 0);
lean_inc(v_a_4441_);
v_a_4442_ = lean_ctor_get(v___x_4440_, 1);
lean_inc(v_a_4442_);
lean_dec_ref_known(v___x_4440_, 2);
v___x_4443_ = lean_unsigned_to_nat(0u);
v_bs_x27_4444_ = lean_array_uset(v_bs_4432_, v_i_4431_, v___x_4443_);
v___x_4445_ = ((size_t)1ULL);
v___x_4446_ = lean_usize_add(v_i_4431_, v___x_4445_);
v___x_4447_ = lean_array_uset(v_bs_x27_4444_, v_i_4431_, v_a_4441_);
v_i_4431_ = v___x_4446_;
v_bs_4432_ = v___x_4447_;
v___y_4434_ = v_a_4442_;
goto _start;
}
else
{
lean_dec_ref(v_bs_4432_);
return v___x_4440_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1___boxed(lean_object* v_sz_4449_, lean_object* v_i_4450_, lean_object* v_bs_4451_, lean_object* v___y_4452_, lean_object* v___y_4453_){
_start:
{
size_t v_sz_boxed_4454_; size_t v_i_boxed_4455_; lean_object* v_res_4456_; 
v_sz_boxed_4454_ = lean_unbox_usize(v_sz_4449_);
lean_dec(v_sz_4449_);
v_i_boxed_4455_ = lean_unbox_usize(v_i_4450_);
lean_dec(v_i_4450_);
v_res_4456_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(v_sz_boxed_4454_, v_i_boxed_4455_, v_bs_4451_, v___y_4452_, v___y_4453_);
lean_dec_ref(v___y_4452_);
return v_res_4456_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderGroups(lean_object* v_bgs_4457_, lean_object* v_a_4458_, lean_object* v_a_4459_){
_start:
{
size_t v_sz_4460_; size_t v___x_4461_; lean_object* v___x_4462_; 
v_sz_4460_ = lean_array_size(v_bgs_4457_);
v___x_4461_ = ((size_t)0ULL);
v___x_4462_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtBinderGroups_spec__1(v_sz_4460_, v___x_4461_, v_bgs_4457_, v_a_4458_, v_a_4459_);
return v___x_4462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtBinderGroups___boxed(lean_object* v_bgs_4463_, lean_object* v_a_4464_, lean_object* v_a_4465_){
_start:
{
lean_object* v_res_4466_; 
v_res_4466_ = l_Lean_Fmt_fmtBinderGroups(v_bgs_4463_, v_a_4464_, v_a_4465_);
lean_dec_ref(v_a_4464_);
return v_res_4466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithBinderPred(lean_object* v_lhs_4467_, lean_object* v_rhs_4468_, lean_object* v_a_4469_, lean_object* v_a_4470_){
_start:
{
lean_object* v___x_4471_; 
v___x_4471_ = l_Lean_Fmt_fmt(v_lhs_4467_, v_a_4469_, v_a_4470_);
if (lean_ptr_tag(v___x_4471_) == 0)
{
lean_object* v_a_4472_; lean_object* v_a_4473_; lean_object* v___x_4474_; 
v_a_4472_ = lean_ctor_get(v___x_4471_, 0);
lean_inc(v_a_4472_);
v_a_4473_ = lean_ctor_get(v___x_4471_, 1);
lean_inc(v_a_4473_);
lean_dec_ref_known(v___x_4471_, 2);
v___x_4474_ = l_Lean_Fmt_fmt(v_rhs_4468_, v_a_4469_, v_a_4473_);
if (lean_ptr_tag(v___x_4474_) == 0)
{
lean_object* v_a_4475_; lean_object* v_a_4476_; lean_object* v___x_4478_; uint8_t v_isShared_4479_; uint8_t v_isSharedCheck_4490_; 
v_a_4475_ = lean_ctor_get(v___x_4474_, 0);
v_a_4476_ = lean_ctor_get(v___x_4474_, 1);
v_isSharedCheck_4490_ = !lean_is_exclusive(v___x_4474_);
if (v_isSharedCheck_4490_ == 0)
{
v___x_4478_ = v___x_4474_;
v_isShared_4479_ = v_isSharedCheck_4490_;
goto v_resetjp_4477_;
}
else
{
lean_inc(v_a_4476_);
lean_inc(v_a_4475_);
lean_dec(v___x_4474_);
v___x_4478_ = lean_box(0);
v_isShared_4479_ = v_isSharedCheck_4490_;
goto v_resetjp_4477_;
}
v_resetjp_4477_:
{
lean_object* v___x_4480_; lean_object* v___x_4481_; lean_object* v___x_4482_; lean_object* v___x_4483_; uint8_t v___x_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; lean_object* v___x_4488_; 
v___x_4480_ = lean_unsigned_to_nat(2u);
v___x_4481_ = lean_mk_empty_array_with_capacity(v___x_4480_);
v___x_4482_ = lean_array_push(v___x_4481_, v_a_4472_);
v___x_4483_ = lean_array_push(v___x_4482_, v_a_4475_);
v___x_4484_ = 1;
v___x_4485_ = l_Lean_Fmt_Layouts_horizontalOrVertical(v___x_4483_, v___x_4484_);
lean_dec_ref(v___x_4483_);
v___x_4486_ = l_Lean_Fmt_TaggedDoc_nested(v___x_4485_);
if (v_isShared_4479_ == 0)
{
lean_ctor_set(v___x_4478_, 0, v___x_4486_);
v___x_4488_ = v___x_4478_;
goto v_reusejp_4487_;
}
else
{
lean_object* v_reuseFailAlloc_4489_; 
v_reuseFailAlloc_4489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4489_, 0, v___x_4486_);
lean_ctor_set(v_reuseFailAlloc_4489_, 1, v_a_4476_);
v___x_4488_ = v_reuseFailAlloc_4489_;
goto v_reusejp_4487_;
}
v_reusejp_4487_:
{
return v___x_4488_;
}
}
}
else
{
lean_dec(v_a_4472_);
return v___x_4474_;
}
}
else
{
lean_dec(v_rhs_4468_);
return v___x_4471_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWithBinderPred___boxed(lean_object* v_lhs_4491_, lean_object* v_rhs_4492_, lean_object* v_a_4493_, lean_object* v_a_4494_){
_start:
{
lean_object* v_res_4495_; 
v_res_4495_ = l_Lean_Fmt_fmtWithBinderPred(v_lhs_4491_, v_rhs_4492_, v_a_4493_, v_a_4494_);
lean_dec_ref(v_a_4493_);
return v_res_4495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifierHead(lean_object* v_head_4496_, lean_object* v_a_4497_, lean_object* v_a_4498_){
_start:
{
lean_object* v_quantifier_4499_; lean_object* v_binders_4500_; lean_object* v_typeAscriptionTk_x3f_4501_; lean_object* v_type_x3f_4502_; lean_object* v_commaTk_4503_; lean_object* v___x_4505_; uint8_t v_isShared_4506_; uint8_t v_isSharedCheck_4616_; 
v_quantifier_4499_ = lean_ctor_get(v_head_4496_, 0);
v_binders_4500_ = lean_ctor_get(v_head_4496_, 1);
v_typeAscriptionTk_x3f_4501_ = lean_ctor_get(v_head_4496_, 2);
v_type_x3f_4502_ = lean_ctor_get(v_head_4496_, 3);
v_commaTk_4503_ = lean_ctor_get(v_head_4496_, 4);
v_isSharedCheck_4616_ = !lean_is_exclusive(v_head_4496_);
if (v_isSharedCheck_4616_ == 0)
{
v___x_4505_ = v_head_4496_;
v_isShared_4506_ = v_isSharedCheck_4616_;
goto v_resetjp_4504_;
}
else
{
lean_inc(v_commaTk_4503_);
lean_inc(v_type_x3f_4502_);
lean_inc(v_typeAscriptionTk_x3f_4501_);
lean_inc(v_binders_4500_);
lean_inc(v_quantifier_4499_);
lean_dec(v_head_4496_);
v___x_4505_ = lean_box(0);
v_isShared_4506_ = v_isSharedCheck_4616_;
goto v_resetjp_4504_;
}
v_resetjp_4504_:
{
lean_object* v___x_4507_; 
v___x_4507_ = l_Lean_Fmt_fmt(v_quantifier_4499_, v_a_4497_, v_a_4498_);
if (lean_ptr_tag(v___x_4507_) == 0)
{
lean_object* v_a_4508_; lean_object* v_a_4509_; lean_object* v___y_4511_; lean_object* v___y_4512_; lean_object* v___y_4513_; lean_object* v___y_4514_; lean_object* v___y_4515_; lean_object* v___y_4539_; lean_object* v___y_4540_; lean_object* v___y_4541_; lean_object* v___y_4542_; lean_object* v_binderGroups_4558_; lean_object* v___y_4559_; lean_object* v___y_4560_; 
v_a_4508_ = lean_ctor_get(v___x_4507_, 0);
lean_inc(v_a_4508_);
v_a_4509_ = lean_ctor_get(v___x_4507_, 1);
lean_inc(v_a_4509_);
lean_dec_ref_known(v___x_4507_, 2);
if (lean_ptr_tag(v_binders_4500_) == 0)
{
lean_object* v_group_4575_; lean_object* v___x_4576_; 
v_group_4575_ = lean_ctor_get(v_binders_4500_, 0);
lean_inc_ref(v_group_4575_);
lean_dec_ref_known(v_binders_4500_, 1);
v___x_4576_ = l_Lean_Fmt_fmtBinderGroups(v_group_4575_, v_a_4497_, v_a_4509_);
if (lean_ptr_tag(v___x_4576_) == 0)
{
lean_object* v_a_4577_; lean_object* v_a_4578_; 
v_a_4577_ = lean_ctor_get(v___x_4576_, 0);
lean_inc(v_a_4577_);
v_a_4578_ = lean_ctor_get(v___x_4576_, 1);
lean_inc(v_a_4578_);
lean_dec_ref_known(v___x_4576_, 2);
v_binderGroups_4558_ = v_a_4577_;
v___y_4559_ = v_a_4497_;
v___y_4560_ = v_a_4578_;
goto v___jp_4557_;
}
else
{
lean_object* v_a_4579_; lean_object* v_a_4580_; lean_object* v___x_4582_; uint8_t v_isShared_4583_; uint8_t v_isSharedCheck_4587_; 
lean_dec(v_a_4508_);
lean_del_object(v___x_4505_);
lean_dec(v_commaTk_4503_);
lean_dec(v_type_x3f_4502_);
lean_dec(v_typeAscriptionTk_x3f_4501_);
v_a_4579_ = lean_ctor_get(v___x_4576_, 0);
v_a_4580_ = lean_ctor_get(v___x_4576_, 1);
v_isSharedCheck_4587_ = !lean_is_exclusive(v___x_4576_);
if (v_isSharedCheck_4587_ == 0)
{
v___x_4582_ = v___x_4576_;
v_isShared_4583_ = v_isSharedCheck_4587_;
goto v_resetjp_4581_;
}
else
{
lean_inc(v_a_4580_);
lean_inc(v_a_4579_);
lean_dec(v___x_4576_);
v___x_4582_ = lean_box(0);
v_isShared_4583_ = v_isSharedCheck_4587_;
goto v_resetjp_4581_;
}
v_resetjp_4581_:
{
lean_object* v___x_4585_; 
if (v_isShared_4583_ == 0)
{
v___x_4585_ = v___x_4582_;
goto v_reusejp_4584_;
}
else
{
lean_object* v_reuseFailAlloc_4586_; 
v_reuseFailAlloc_4586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4586_, 0, v_a_4579_);
lean_ctor_set(v_reuseFailAlloc_4586_, 1, v_a_4580_);
v___x_4585_ = v_reuseFailAlloc_4586_;
goto v_reusejp_4584_;
}
v_reusejp_4584_:
{
return v___x_4585_;
}
}
}
}
else
{
lean_object* v_lhs_4588_; lean_object* v_rhs_4589_; lean_object* v___x_4590_; 
v_lhs_4588_ = lean_ctor_get(v_binders_4500_, 0);
lean_inc(v_lhs_4588_);
v_rhs_4589_ = lean_ctor_get(v_binders_4500_, 1);
lean_inc(v_rhs_4589_);
lean_dec_ref_known(v_binders_4500_, 2);
v___x_4590_ = l_Lean_Fmt_fmtWithBinderPred(v_lhs_4588_, v_rhs_4589_, v_a_4497_, v_a_4509_);
if (lean_ptr_tag(v___x_4590_) == 0)
{
lean_object* v_a_4591_; lean_object* v_a_4592_; lean_object* v___x_4593_; lean_object* v___x_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; lean_object* v___x_4597_; 
v_a_4591_ = lean_ctor_get(v___x_4590_, 0);
lean_inc(v_a_4591_);
v_a_4592_ = lean_ctor_get(v___x_4590_, 1);
lean_inc(v_a_4592_);
lean_dec_ref_known(v___x_4590_, 2);
v___x_4593_ = lean_unsigned_to_nat(1u);
v___x_4594_ = lean_mk_empty_array_with_capacity(v___x_4593_);
lean_inc_ref_n(v___x_4594_, 2);
v___x_4595_ = lean_array_push(v___x_4594_, v_a_4591_);
v___x_4596_ = lean_array_push(v___x_4594_, v___x_4595_);
v___x_4597_ = lean_array_push(v___x_4594_, v___x_4596_);
v_binderGroups_4558_ = v___x_4597_;
v___y_4559_ = v_a_4497_;
v___y_4560_ = v_a_4592_;
goto v___jp_4557_;
}
else
{
lean_object* v_a_4598_; lean_object* v_a_4599_; lean_object* v___x_4601_; uint8_t v_isShared_4602_; uint8_t v_isSharedCheck_4606_; 
lean_dec(v_a_4508_);
lean_del_object(v___x_4505_);
lean_dec(v_commaTk_4503_);
lean_dec(v_type_x3f_4502_);
lean_dec(v_typeAscriptionTk_x3f_4501_);
v_a_4598_ = lean_ctor_get(v___x_4590_, 0);
v_a_4599_ = lean_ctor_get(v___x_4590_, 1);
v_isSharedCheck_4606_ = !lean_is_exclusive(v___x_4590_);
if (v_isSharedCheck_4606_ == 0)
{
v___x_4601_ = v___x_4590_;
v_isShared_4602_ = v_isSharedCheck_4606_;
goto v_resetjp_4600_;
}
else
{
lean_inc(v_a_4599_);
lean_inc(v_a_4598_);
lean_dec(v___x_4590_);
v___x_4601_ = lean_box(0);
v_isShared_4602_ = v_isSharedCheck_4606_;
goto v_resetjp_4600_;
}
v_resetjp_4600_:
{
lean_object* v___x_4604_; 
if (v_isShared_4602_ == 0)
{
v___x_4604_ = v___x_4601_;
goto v_reusejp_4603_;
}
else
{
lean_object* v_reuseFailAlloc_4605_; 
v_reuseFailAlloc_4605_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4605_, 0, v_a_4598_);
lean_ctor_set(v_reuseFailAlloc_4605_, 1, v_a_4599_);
v___x_4604_ = v_reuseFailAlloc_4605_;
goto v_reusejp_4603_;
}
v_reusejp_4603_:
{
return v___x_4604_;
}
}
}
}
v___jp_4510_:
{
lean_object* v___x_4516_; 
v___x_4516_ = l_Lean_Fmt_fmt(v_commaTk_4503_, v___y_4511_, v___y_4514_);
if (lean_ptr_tag(v___x_4516_) == 0)
{
lean_object* v_a_4517_; lean_object* v_a_4518_; lean_object* v___x_4520_; uint8_t v_isShared_4521_; uint8_t v_isSharedCheck_4528_; 
v_a_4517_ = lean_ctor_get(v___x_4516_, 0);
v_a_4518_ = lean_ctor_get(v___x_4516_, 1);
v_isSharedCheck_4528_ = !lean_is_exclusive(v___x_4516_);
if (v_isSharedCheck_4528_ == 0)
{
v___x_4520_ = v___x_4516_;
v_isShared_4521_ = v_isSharedCheck_4528_;
goto v_resetjp_4519_;
}
else
{
lean_inc(v_a_4518_);
lean_inc(v_a_4517_);
lean_dec(v___x_4516_);
v___x_4520_ = lean_box(0);
v_isShared_4521_ = v_isSharedCheck_4528_;
goto v_resetjp_4519_;
}
v_resetjp_4519_:
{
lean_object* v___x_4523_; 
if (v_isShared_4506_ == 0)
{
lean_ctor_set(v___x_4505_, 4, v_a_4517_);
lean_ctor_set(v___x_4505_, 3, v___y_4515_);
lean_ctor_set(v___x_4505_, 2, v___y_4513_);
lean_ctor_set(v___x_4505_, 1, v___y_4512_);
lean_ctor_set(v___x_4505_, 0, v_a_4508_);
v___x_4523_ = v___x_4505_;
goto v_reusejp_4522_;
}
else
{
lean_object* v_reuseFailAlloc_4527_; 
v_reuseFailAlloc_4527_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4527_, 0, v_a_4508_);
lean_ctor_set(v_reuseFailAlloc_4527_, 1, v___y_4512_);
lean_ctor_set(v_reuseFailAlloc_4527_, 2, v___y_4513_);
lean_ctor_set(v_reuseFailAlloc_4527_, 3, v___y_4515_);
lean_ctor_set(v_reuseFailAlloc_4527_, 4, v_a_4517_);
v___x_4523_ = v_reuseFailAlloc_4527_;
goto v_reusejp_4522_;
}
v_reusejp_4522_:
{
lean_object* v___x_4525_; 
if (v_isShared_4521_ == 0)
{
lean_ctor_set(v___x_4520_, 0, v___x_4523_);
v___x_4525_ = v___x_4520_;
goto v_reusejp_4524_;
}
else
{
lean_object* v_reuseFailAlloc_4526_; 
v_reuseFailAlloc_4526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4526_, 0, v___x_4523_);
lean_ctor_set(v_reuseFailAlloc_4526_, 1, v_a_4518_);
v___x_4525_ = v_reuseFailAlloc_4526_;
goto v_reusejp_4524_;
}
v_reusejp_4524_:
{
return v___x_4525_;
}
}
}
}
else
{
lean_object* v_a_4529_; lean_object* v_a_4530_; lean_object* v___x_4532_; uint8_t v_isShared_4533_; uint8_t v_isSharedCheck_4537_; 
lean_dec_ref(v___y_4515_);
lean_dec_ref(v___y_4513_);
lean_dec_ref(v___y_4512_);
lean_dec(v_a_4508_);
lean_del_object(v___x_4505_);
v_a_4529_ = lean_ctor_get(v___x_4516_, 0);
v_a_4530_ = lean_ctor_get(v___x_4516_, 1);
v_isSharedCheck_4537_ = !lean_is_exclusive(v___x_4516_);
if (v_isSharedCheck_4537_ == 0)
{
v___x_4532_ = v___x_4516_;
v_isShared_4533_ = v_isSharedCheck_4537_;
goto v_resetjp_4531_;
}
else
{
lean_inc(v_a_4530_);
lean_inc(v_a_4529_);
lean_dec(v___x_4516_);
v___x_4532_ = lean_box(0);
v_isShared_4533_ = v_isSharedCheck_4537_;
goto v_resetjp_4531_;
}
v_resetjp_4531_:
{
lean_object* v___x_4535_; 
if (v_isShared_4533_ == 0)
{
v___x_4535_ = v___x_4532_;
goto v_reusejp_4534_;
}
else
{
lean_object* v_reuseFailAlloc_4536_; 
v_reuseFailAlloc_4536_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4536_, 0, v_a_4529_);
lean_ctor_set(v_reuseFailAlloc_4536_, 1, v_a_4530_);
v___x_4535_ = v_reuseFailAlloc_4536_;
goto v_reusejp_4534_;
}
v_reusejp_4534_:
{
return v___x_4535_;
}
}
}
}
v___jp_4538_:
{
if (!lean_is_scalar(v_type_x3f_4502_))
{
lean_object* v_val_4544_; lean_object* v___x_4545_; 
v_val_4544_ = lean_ctor_get(v_type_x3f_4502_, 0);
lean_inc(v_val_4544_);
lean_dec_ref_known(v_type_x3f_4502_, 1);
v___x_4545_ = l_Lean_Fmt_fmt(v_val_4544_, v___y_4540_, v___y_4539_);
if (lean_ptr_tag(v___x_4545_) == 0)
{
lean_object* v_a_4546_; lean_object* v_a_4547_; 
v_a_4546_ = lean_ctor_get(v___x_4545_, 0);
lean_inc(v_a_4546_);
v_a_4547_ = lean_ctor_get(v___x_4545_, 1);
lean_inc(v_a_4547_);
lean_dec_ref_known(v___x_4545_, 2);
v___y_4511_ = v___y_4540_;
v___y_4512_ = v___y_4541_;
v___y_4513_ = v___y_4542_;
v___y_4514_ = v_a_4547_;
v___y_4515_ = v_a_4546_;
goto v___jp_4510_;
}
else
{
lean_object* v_a_4548_; lean_object* v_a_4549_; lean_object* v___x_4551_; uint8_t v_isShared_4552_; uint8_t v_isSharedCheck_4556_; 
lean_dec_ref(v___y_4542_);
lean_dec_ref(v___y_4541_);
lean_dec(v_a_4508_);
lean_del_object(v___x_4505_);
lean_dec(v_commaTk_4503_);
v_a_4548_ = lean_ctor_get(v___x_4545_, 0);
v_a_4549_ = lean_ctor_get(v___x_4545_, 1);
v_isSharedCheck_4556_ = !lean_is_exclusive(v___x_4545_);
if (v_isSharedCheck_4556_ == 0)
{
v___x_4551_ = v___x_4545_;
v_isShared_4552_ = v_isSharedCheck_4556_;
goto v_resetjp_4550_;
}
else
{
lean_inc(v_a_4549_);
lean_inc(v_a_4548_);
lean_dec(v___x_4545_);
v___x_4551_ = lean_box(0);
v_isShared_4552_ = v_isSharedCheck_4556_;
goto v_resetjp_4550_;
}
v_resetjp_4550_:
{
lean_object* v___x_4554_; 
if (v_isShared_4552_ == 0)
{
v___x_4554_ = v___x_4551_;
goto v_reusejp_4553_;
}
else
{
lean_object* v_reuseFailAlloc_4555_; 
v_reuseFailAlloc_4555_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4555_, 0, v_a_4548_);
lean_ctor_set(v_reuseFailAlloc_4555_, 1, v_a_4549_);
v___x_4554_ = v_reuseFailAlloc_4555_;
goto v_reusejp_4553_;
}
v_reusejp_4553_:
{
return v___x_4554_;
}
}
}
}
else
{
lean_object* v___x_4543_; 
v___x_4543_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4511_ = v___y_4540_;
v___y_4512_ = v___y_4541_;
v___y_4513_ = v___y_4542_;
v___y_4514_ = v___y_4539_;
v___y_4515_ = v___x_4543_;
goto v___jp_4510_;
}
}
v___jp_4557_:
{
if (!lean_is_scalar(v_typeAscriptionTk_x3f_4501_))
{
lean_object* v_val_4562_; lean_object* v___x_4563_; 
v_val_4562_ = lean_ctor_get(v_typeAscriptionTk_x3f_4501_, 0);
lean_inc(v_val_4562_);
lean_dec_ref_known(v_typeAscriptionTk_x3f_4501_, 1);
v___x_4563_ = l_Lean_Fmt_fmt(v_val_4562_, v___y_4559_, v___y_4560_);
if (lean_ptr_tag(v___x_4563_) == 0)
{
lean_object* v_a_4564_; lean_object* v_a_4565_; 
v_a_4564_ = lean_ctor_get(v___x_4563_, 0);
lean_inc(v_a_4564_);
v_a_4565_ = lean_ctor_get(v___x_4563_, 1);
lean_inc(v_a_4565_);
lean_dec_ref_known(v___x_4563_, 2);
v___y_4539_ = v_a_4565_;
v___y_4540_ = v___y_4559_;
v___y_4541_ = v_binderGroups_4558_;
v___y_4542_ = v_a_4564_;
goto v___jp_4538_;
}
else
{
lean_object* v_a_4566_; lean_object* v_a_4567_; lean_object* v___x_4569_; uint8_t v_isShared_4570_; uint8_t v_isSharedCheck_4574_; 
lean_dec_ref(v_binderGroups_4558_);
lean_dec(v_a_4508_);
lean_del_object(v___x_4505_);
lean_dec(v_commaTk_4503_);
lean_dec(v_type_x3f_4502_);
v_a_4566_ = lean_ctor_get(v___x_4563_, 0);
v_a_4567_ = lean_ctor_get(v___x_4563_, 1);
v_isSharedCheck_4574_ = !lean_is_exclusive(v___x_4563_);
if (v_isSharedCheck_4574_ == 0)
{
v___x_4569_ = v___x_4563_;
v_isShared_4570_ = v_isSharedCheck_4574_;
goto v_resetjp_4568_;
}
else
{
lean_inc(v_a_4567_);
lean_inc(v_a_4566_);
lean_dec(v___x_4563_);
v___x_4569_ = lean_box(0);
v_isShared_4570_ = v_isSharedCheck_4574_;
goto v_resetjp_4568_;
}
v_resetjp_4568_:
{
lean_object* v___x_4572_; 
if (v_isShared_4570_ == 0)
{
v___x_4572_ = v___x_4569_;
goto v_reusejp_4571_;
}
else
{
lean_object* v_reuseFailAlloc_4573_; 
v_reuseFailAlloc_4573_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4573_, 0, v_a_4566_);
lean_ctor_set(v_reuseFailAlloc_4573_, 1, v_a_4567_);
v___x_4572_ = v_reuseFailAlloc_4573_;
goto v_reusejp_4571_;
}
v_reusejp_4571_:
{
return v___x_4572_;
}
}
}
}
else
{
lean_object* v___x_4561_; 
v___x_4561_ = l_Lean_Fmt_TaggedDoc_empty;
v___y_4539_ = v___y_4560_;
v___y_4540_ = v___y_4559_;
v___y_4541_ = v_binderGroups_4558_;
v___y_4542_ = v___x_4561_;
goto v___jp_4538_;
}
}
}
else
{
lean_object* v_a_4607_; lean_object* v_a_4608_; lean_object* v___x_4610_; uint8_t v_isShared_4611_; uint8_t v_isSharedCheck_4615_; 
lean_del_object(v___x_4505_);
lean_dec(v_commaTk_4503_);
lean_dec(v_type_x3f_4502_);
lean_dec(v_typeAscriptionTk_x3f_4501_);
lean_dec_ref(v_binders_4500_);
v_a_4607_ = lean_ctor_get(v___x_4507_, 0);
v_a_4608_ = lean_ctor_get(v___x_4507_, 1);
v_isSharedCheck_4615_ = !lean_is_exclusive(v___x_4507_);
if (v_isSharedCheck_4615_ == 0)
{
v___x_4610_ = v___x_4507_;
v_isShared_4611_ = v_isSharedCheck_4615_;
goto v_resetjp_4609_;
}
else
{
lean_inc(v_a_4608_);
lean_inc(v_a_4607_);
lean_dec(v___x_4507_);
v___x_4610_ = lean_box(0);
v_isShared_4611_ = v_isSharedCheck_4615_;
goto v_resetjp_4609_;
}
v_resetjp_4609_:
{
lean_object* v___x_4613_; 
if (v_isShared_4611_ == 0)
{
v___x_4613_ = v___x_4610_;
goto v_reusejp_4612_;
}
else
{
lean_object* v_reuseFailAlloc_4614_; 
v_reuseFailAlloc_4614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4614_, 0, v_a_4607_);
lean_ctor_set(v_reuseFailAlloc_4614_, 1, v_a_4608_);
v___x_4613_ = v_reuseFailAlloc_4614_;
goto v_reusejp_4612_;
}
v_reusejp_4612_:
{
return v___x_4613_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifierHead___boxed(lean_object* v_head_4617_, lean_object* v_a_4618_, lean_object* v_a_4619_){
_start:
{
lean_object* v_res_4620_; 
v_res_4620_ = l_Lean_Fmt_fmtQuantifierHead(v_head_4617_, v_a_4618_, v_a_4619_);
lean_dec_ref(v_a_4618_);
return v_res_4620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(size_t v_sz_4621_, size_t v_i_4622_, lean_object* v_bs_4623_, lean_object* v___y_4624_, lean_object* v___y_4625_){
_start:
{
uint8_t v___x_4626_; 
v___x_4626_ = lean_usize_dec_lt(v_i_4622_, v_sz_4621_);
if (v___x_4626_ == 0)
{
lean_object* v___x_4627_; 
v___x_4627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4627_, 0, v_bs_4623_);
lean_ctor_set(v___x_4627_, 1, v___y_4625_);
return v___x_4627_;
}
else
{
lean_object* v_v_4628_; lean_object* v___x_4629_; 
v_v_4628_ = lean_array_uget_borrowed(v_bs_4623_, v_i_4622_);
lean_inc(v_v_4628_);
v___x_4629_ = l_Lean_Fmt_fmtQuantifierHead(v_v_4628_, v___y_4624_, v___y_4625_);
if (lean_ptr_tag(v___x_4629_) == 0)
{
lean_object* v_a_4630_; lean_object* v_a_4631_; lean_object* v___x_4632_; lean_object* v_bs_x27_4633_; size_t v___x_4634_; size_t v___x_4635_; lean_object* v___x_4636_; 
v_a_4630_ = lean_ctor_get(v___x_4629_, 0);
lean_inc(v_a_4630_);
v_a_4631_ = lean_ctor_get(v___x_4629_, 1);
lean_inc(v_a_4631_);
lean_dec_ref_known(v___x_4629_, 2);
v___x_4632_ = lean_unsigned_to_nat(0u);
v_bs_x27_4633_ = lean_array_uset(v_bs_4623_, v_i_4622_, v___x_4632_);
v___x_4634_ = ((size_t)1ULL);
v___x_4635_ = lean_usize_add(v_i_4622_, v___x_4634_);
v___x_4636_ = lean_array_uset(v_bs_x27_4633_, v_i_4622_, v_a_4630_);
v_i_4622_ = v___x_4635_;
v_bs_4623_ = v___x_4636_;
v___y_4625_ = v_a_4631_;
goto _start;
}
else
{
lean_object* v_a_4638_; lean_object* v_a_4639_; lean_object* v___x_4641_; uint8_t v_isShared_4642_; uint8_t v_isSharedCheck_4646_; 
lean_dec_ref(v_bs_4623_);
v_a_4638_ = lean_ctor_get(v___x_4629_, 0);
v_a_4639_ = lean_ctor_get(v___x_4629_, 1);
v_isSharedCheck_4646_ = !lean_is_exclusive(v___x_4629_);
if (v_isSharedCheck_4646_ == 0)
{
v___x_4641_ = v___x_4629_;
v_isShared_4642_ = v_isSharedCheck_4646_;
goto v_resetjp_4640_;
}
else
{
lean_inc(v_a_4639_);
lean_inc(v_a_4638_);
lean_dec(v___x_4629_);
v___x_4641_ = lean_box(0);
v_isShared_4642_ = v_isSharedCheck_4646_;
goto v_resetjp_4640_;
}
v_resetjp_4640_:
{
lean_object* v___x_4644_; 
if (v_isShared_4642_ == 0)
{
v___x_4644_ = v___x_4641_;
goto v_reusejp_4643_;
}
else
{
lean_object* v_reuseFailAlloc_4645_; 
v_reuseFailAlloc_4645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4645_, 0, v_a_4638_);
lean_ctor_set(v_reuseFailAlloc_4645_, 1, v_a_4639_);
v___x_4644_ = v_reuseFailAlloc_4645_;
goto v_reusejp_4643_;
}
v_reusejp_4643_:
{
return v___x_4644_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0___boxed(lean_object* v_sz_4647_, lean_object* v_i_4648_, lean_object* v_bs_4649_, lean_object* v___y_4650_, lean_object* v___y_4651_){
_start:
{
size_t v_sz_boxed_4652_; size_t v_i_boxed_4653_; lean_object* v_res_4654_; 
v_sz_boxed_4652_ = lean_unbox_usize(v_sz_4647_);
lean_dec(v_sz_4647_);
v_i_boxed_4653_ = lean_unbox_usize(v_i_4648_);
lean_dec(v_i_4648_);
v_res_4654_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(v_sz_boxed_4652_, v_i_boxed_4653_, v_bs_4649_, v___y_4650_, v___y_4651_);
lean_dec_ref(v___y_4650_);
return v_res_4654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifier(lean_object* v_deconstructQuantifier_x3f_4655_, lean_object* v_stx_4656_, lean_object* v_a_4657_, lean_object* v_a_4658_){
_start:
{
lean_object* v_env_4659_; lean_object* v___x_4660_; lean_object* v_quantifiers_4661_; lean_object* v_body_4662_; lean_object* v___x_4664_; uint8_t v_isShared_4665_; uint8_t v_isSharedCheck_4698_; 
v_env_4659_ = lean_ctor_get(v_a_4657_, 0);
v___x_4660_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_quantifierChain(v_env_4659_, v_deconstructQuantifier_x3f_4655_, v_stx_4656_);
v_quantifiers_4661_ = lean_ctor_get(v___x_4660_, 0);
v_body_4662_ = lean_ctor_get(v___x_4660_, 1);
v_isSharedCheck_4698_ = !lean_is_exclusive(v___x_4660_);
if (v_isSharedCheck_4698_ == 0)
{
v___x_4664_ = v___x_4660_;
v_isShared_4665_ = v_isSharedCheck_4698_;
goto v_resetjp_4663_;
}
else
{
lean_inc(v_body_4662_);
lean_inc(v_quantifiers_4661_);
lean_dec(v___x_4660_);
v___x_4664_ = lean_box(0);
v_isShared_4665_ = v_isSharedCheck_4698_;
goto v_resetjp_4663_;
}
v_resetjp_4663_:
{
lean_object* v___x_4666_; lean_object* v___x_4667_; uint8_t v___x_4668_; 
v___x_4666_ = lean_array_get_size(v_quantifiers_4661_);
v___x_4667_ = lean_unsigned_to_nat(0u);
v___x_4668_ = lean_nat_dec_eq(v___x_4666_, v___x_4667_);
if (v___x_4668_ == 0)
{
size_t v_sz_4669_; size_t v___x_4670_; lean_object* v___x_4671_; 
lean_del_object(v___x_4664_);
v_sz_4669_ = lean_array_size(v_quantifiers_4661_);
v___x_4670_ = ((size_t)0ULL);
v___x_4671_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtQuantifier_spec__0(v_sz_4669_, v___x_4670_, v_quantifiers_4661_, v_a_4657_, v_a_4658_);
if (lean_ptr_tag(v___x_4671_) == 0)
{
lean_object* v_a_4672_; lean_object* v_a_4673_; lean_object* v___x_4674_; 
v_a_4672_ = lean_ctor_get(v___x_4671_, 0);
lean_inc(v_a_4672_);
v_a_4673_ = lean_ctor_get(v___x_4671_, 1);
lean_inc(v_a_4673_);
lean_dec_ref_known(v___x_4671_, 2);
v___x_4674_ = l_Lean_Fmt_fmt(v_body_4662_, v_a_4657_, v_a_4673_);
if (lean_ptr_tag(v___x_4674_) == 0)
{
lean_object* v_a_4675_; lean_object* v_a_4676_; lean_object* v___x_4678_; uint8_t v_isShared_4679_; uint8_t v_isSharedCheck_4684_; 
v_a_4675_ = lean_ctor_get(v___x_4674_, 0);
v_a_4676_ = lean_ctor_get(v___x_4674_, 1);
v_isSharedCheck_4684_ = !lean_is_exclusive(v___x_4674_);
if (v_isSharedCheck_4684_ == 0)
{
v___x_4678_ = v___x_4674_;
v_isShared_4679_ = v_isSharedCheck_4684_;
goto v_resetjp_4677_;
}
else
{
lean_inc(v_a_4676_);
lean_inc(v_a_4675_);
lean_dec(v___x_4674_);
v___x_4678_ = lean_box(0);
v_isShared_4679_ = v_isSharedCheck_4684_;
goto v_resetjp_4677_;
}
v_resetjp_4677_:
{
lean_object* v___x_4680_; lean_object* v___x_4682_; 
v___x_4680_ = l_Lean_Fmt_Layouts_quantified(v_a_4672_, v_a_4675_);
if (v_isShared_4679_ == 0)
{
lean_ctor_set(v___x_4678_, 0, v___x_4680_);
v___x_4682_ = v___x_4678_;
goto v_reusejp_4681_;
}
else
{
lean_object* v_reuseFailAlloc_4683_; 
v_reuseFailAlloc_4683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4683_, 0, v___x_4680_);
lean_ctor_set(v_reuseFailAlloc_4683_, 1, v_a_4676_);
v___x_4682_ = v_reuseFailAlloc_4683_;
goto v_reusejp_4681_;
}
v_reusejp_4681_:
{
return v___x_4682_;
}
}
}
else
{
lean_dec(v_a_4672_);
return v___x_4674_;
}
}
else
{
lean_object* v_a_4685_; lean_object* v_a_4686_; lean_object* v___x_4688_; uint8_t v_isShared_4689_; uint8_t v_isSharedCheck_4693_; 
lean_dec(v_body_4662_);
v_a_4685_ = lean_ctor_get(v___x_4671_, 0);
v_a_4686_ = lean_ctor_get(v___x_4671_, 1);
v_isSharedCheck_4693_ = !lean_is_exclusive(v___x_4671_);
if (v_isSharedCheck_4693_ == 0)
{
v___x_4688_ = v___x_4671_;
v_isShared_4689_ = v_isSharedCheck_4693_;
goto v_resetjp_4687_;
}
else
{
lean_inc(v_a_4686_);
lean_inc(v_a_4685_);
lean_dec(v___x_4671_);
v___x_4688_ = lean_box(0);
v_isShared_4689_ = v_isSharedCheck_4693_;
goto v_resetjp_4687_;
}
v_resetjp_4687_:
{
lean_object* v___x_4691_; 
if (v_isShared_4689_ == 0)
{
v___x_4691_ = v___x_4688_;
goto v_reusejp_4690_;
}
else
{
lean_object* v_reuseFailAlloc_4692_; 
v_reuseFailAlloc_4692_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4692_, 0, v_a_4685_);
lean_ctor_set(v_reuseFailAlloc_4692_, 1, v_a_4686_);
v___x_4691_ = v_reuseFailAlloc_4692_;
goto v_reusejp_4690_;
}
v_reusejp_4690_:
{
return v___x_4691_;
}
}
}
}
else
{
lean_object* v___x_4694_; lean_object* v___x_4696_; 
lean_dec(v_body_4662_);
lean_dec_ref(v_quantifiers_4661_);
v___x_4694_ = l_Lean_Fmt_Error_partialFormatter;
if (v_isShared_4665_ == 0)
{
lean_ctor_set_tag(v___x_4664_, 1);
lean_ctor_set(v___x_4664_, 1, v_a_4658_);
lean_ctor_set(v___x_4664_, 0, v___x_4694_);
v___x_4696_ = v___x_4664_;
goto v_reusejp_4695_;
}
else
{
lean_object* v_reuseFailAlloc_4697_; 
v_reuseFailAlloc_4697_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4697_, 0, v___x_4694_);
lean_ctor_set(v_reuseFailAlloc_4697_, 1, v_a_4658_);
v___x_4696_ = v_reuseFailAlloc_4697_;
goto v_reusejp_4695_;
}
v_reusejp_4695_:
{
return v___x_4696_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtQuantifier___boxed(lean_object* v_deconstructQuantifier_x3f_4699_, lean_object* v_stx_4700_, lean_object* v_a_4701_, lean_object* v_a_4702_){
_start:
{
lean_object* v_res_4703_; 
v_res_4703_ = l_Lean_Fmt_fmtQuantifier(v_deconstructQuantifier_x3f_4699_, v_stx_4700_, v_a_4701_, v_a_4702_);
lean_dec_ref(v_a_4701_);
return v_res_4703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAtomic(lean_object* v_a_4704_, lean_object* v_a_4705_, lean_object* v_a_4706_){
_start:
{
uint8_t v___x_4707_; lean_object* v___x_4708_; 
v___x_4707_ = 0;
v___x_4708_ = l_Lean_Fmt_fmtRaw(v___x_4707_, v_a_4704_, v_a_4705_, v_a_4706_);
return v___x_4708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtAtomic___boxed(lean_object* v_a_4709_, lean_object* v_a_4710_, lean_object* v_a_4711_){
_start:
{
lean_object* v_res_4712_; 
v_res_4712_ = l_Lean_Fmt_fmtAtomic(v_a_4709_, v_a_4710_, v_a_4711_);
lean_dec_ref(v_a_4710_);
return v_res_4712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(lean_object* v_ctx_4713_, lean_object* v_choiceStx_4714_){
_start:
{
uint8_t v___x_4715_; lean_object* v___x_4716_; 
v___x_4715_ = 0;
v___x_4716_ = l_Lean_Syntax_getRange_x3f(v_choiceStx_4714_, v___x_4715_);
if (!lean_is_scalar(v___x_4716_))
{
lean_object* v_val_4718_; lean_object* v_resolveChoiceNode_4719_; lean_object* v___x_4720_; 
v_val_4718_ = lean_ctor_get(v___x_4716_, 0);
lean_inc(v_val_4718_);
lean_dec_ref_known(v___x_4716_, 1);
v_resolveChoiceNode_4719_ = lean_ctor_get(v_ctx_4713_, 2);
lean_inc_ref(v_resolveChoiceNode_4719_);
lean_dec_ref(v_ctx_4713_);
v___x_4720_ = lean_apply_1(v_resolveChoiceNode_4719_, v_val_4718_);
if (!lean_is_scalar(v___x_4720_))
{
lean_object* v_val_4722_; lean_object* v___x_4724_; uint8_t v_isShared_4725_; uint8_t v_isSharedCheck_4740_; 
v_val_4722_ = lean_ctor_get(v___x_4720_, 0);
v_isSharedCheck_4740_ = !lean_is_exclusive(v___x_4720_);
if (v_isSharedCheck_4740_ == 0)
{
v___x_4724_ = v___x_4720_;
v_isShared_4725_ = v_isSharedCheck_4740_;
goto v_resetjp_4723_;
}
else
{
lean_inc(v_val_4722_);
lean_dec(v___x_4720_);
v___x_4724_ = lean_box(0);
v_isShared_4725_ = v_isSharedCheck_4740_;
goto v_resetjp_4723_;
}
v_resetjp_4723_:
{
lean_object* v_stx_4726_; lean_object* v_chosenAltIdx_4727_; lean_object* v___x_4728_; lean_object* v___x_4729_; uint8_t v___x_4730_; 
v_stx_4726_ = lean_ctor_get(v_val_4722_, 0);
lean_inc(v_stx_4726_);
v_chosenAltIdx_4727_ = lean_ctor_get(v_val_4722_, 1);
lean_inc(v_chosenAltIdx_4727_);
lean_dec(v_val_4722_);
v___x_4728_ = l_Lean_Syntax_getNumArgs(v_stx_4726_);
lean_dec(v_stx_4726_);
v___x_4729_ = l_Lean_Syntax_getNumArgs(v_choiceStx_4714_);
v___x_4730_ = lean_nat_dec_eq(v___x_4728_, v___x_4729_);
lean_dec(v___x_4729_);
lean_dec(v___x_4728_);
if (v___x_4730_ == 0)
{
lean_object* v___x_4731_; 
lean_dec(v_chosenAltIdx_4727_);
lean_del_object(v___x_4724_);
v___x_4731_ = lean_box(0);
return v___x_4731_;
}
else
{
lean_object* v___x_4732_; lean_object* v___x_4733_; uint8_t v___x_4734_; 
v___x_4732_ = l_Lean_Syntax_getArgs(v_choiceStx_4714_);
v___x_4733_ = lean_array_get_size(v___x_4732_);
v___x_4734_ = lean_nat_dec_lt(v_chosenAltIdx_4727_, v___x_4733_);
if (v___x_4734_ == 0)
{
lean_object* v___x_4735_; 
lean_dec_ref(v___x_4732_);
lean_dec(v_chosenAltIdx_4727_);
lean_del_object(v___x_4724_);
v___x_4735_ = lean_box(0);
return v___x_4735_;
}
else
{
lean_object* v___x_4736_; lean_object* v___x_4738_; 
v___x_4736_ = lean_array_fget(v___x_4732_, v_chosenAltIdx_4727_);
lean_dec(v_chosenAltIdx_4727_);
lean_dec_ref(v___x_4732_);
if (v_isShared_4725_ == 0)
{
lean_ctor_set(v___x_4724_, 0, v___x_4736_);
v___x_4738_ = v___x_4724_;
goto v_reusejp_4737_;
}
else
{
lean_object* v_reuseFailAlloc_4739_; 
v_reuseFailAlloc_4739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4739_, 0, v___x_4736_);
v___x_4738_ = v_reuseFailAlloc_4739_;
goto v_reusejp_4737_;
}
v_reusejp_4737_:
{
return v___x_4738_;
}
}
}
}
}
else
{
lean_object* v___x_4721_; 
v___x_4721_ = lean_box(0);
return v___x_4721_;
}
}
else
{
lean_object* v___x_4717_; 
lean_dec_ref(v_ctx_4713_);
v___x_4717_ = lean_box(0);
return v___x_4717_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f___boxed(lean_object* v_ctx_4741_, lean_object* v_choiceStx_4742_){
_start:
{
lean_object* v_res_4743_; 
v_res_4743_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(v_ctx_4741_, v_choiceStx_4742_);
lean_dec(v_choiceStx_4742_);
return v_res_4743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_resolveChoiceNodes(lean_object* v_ctx_4744_, lean_object* v_x_4745_){
_start:
{
if (lean_obj_tag(v_x_4745_) == 1)
{
lean_object* v_info_4746_; lean_object* v_kind_4747_; lean_object* v_args_4748_; lean_object* v___x_4749_; uint8_t v___x_4750_; 
v_info_4746_ = lean_ctor_get(v_x_4745_, 0);
lean_inc(v_info_4746_);
v_kind_4747_ = lean_ctor_get(v_x_4745_, 1);
lean_inc(v_kind_4747_);
v_args_4748_ = lean_ctor_get(v_x_4745_, 2);
lean_inc_ref(v_args_4748_);
v___x_4749_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_4750_ = lean_name_eq(v_kind_4747_, v___x_4749_);
if (v___x_4750_ == 0)
{
lean_object* v___x_4752_; uint8_t v_isShared_4753_; uint8_t v_isSharedCheck_4760_; 
v_isSharedCheck_4760_ = !lean_is_exclusive(v_x_4745_);
if (v_isSharedCheck_4760_ == 0)
{
lean_object* v_unused_4761_; lean_object* v_unused_4762_; lean_object* v_unused_4763_; 
v_unused_4761_ = lean_ctor_get(v_x_4745_, 2);
lean_dec(v_unused_4761_);
v_unused_4762_ = lean_ctor_get(v_x_4745_, 1);
lean_dec(v_unused_4762_);
v_unused_4763_ = lean_ctor_get(v_x_4745_, 0);
lean_dec(v_unused_4763_);
v___x_4752_ = v_x_4745_;
v_isShared_4753_ = v_isSharedCheck_4760_;
goto v_resetjp_4751_;
}
else
{
lean_dec(v_x_4745_);
v___x_4752_ = lean_box(0);
v_isShared_4753_ = v_isSharedCheck_4760_;
goto v_resetjp_4751_;
}
v_resetjp_4751_:
{
size_t v_sz_4754_; size_t v___x_4755_; lean_object* v___x_4756_; lean_object* v___x_4758_; 
v_sz_4754_ = lean_array_size(v_args_4748_);
v___x_4755_ = ((size_t)0ULL);
v___x_4756_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4744_, v_sz_4754_, v___x_4755_, v_args_4748_);
if (v_isShared_4753_ == 0)
{
lean_ctor_set(v___x_4752_, 2, v___x_4756_);
v___x_4758_ = v___x_4752_;
goto v_reusejp_4757_;
}
else
{
lean_object* v_reuseFailAlloc_4759_; 
v_reuseFailAlloc_4759_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4759_, 0, v_info_4746_);
lean_ctor_set(v_reuseFailAlloc_4759_, 1, v_kind_4747_);
lean_ctor_set(v_reuseFailAlloc_4759_, 2, v___x_4756_);
v___x_4758_ = v_reuseFailAlloc_4759_;
goto v_reusejp_4757_;
}
v_reusejp_4757_:
{
return v___x_4758_;
}
}
}
else
{
lean_object* v___x_4764_; lean_object* v___x_4766_; uint8_t v_isShared_4767_; uint8_t v_isSharedCheck_4776_; 
lean_inc_ref(v_ctx_4744_);
v___x_4764_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_resolveChoiceNodes_pickedAlternative_x3f(v_ctx_4744_, v_x_4745_);
v_isSharedCheck_4776_ = !lean_is_exclusive(v_x_4745_);
if (v_isSharedCheck_4776_ == 0)
{
lean_object* v_unused_4777_; lean_object* v_unused_4778_; lean_object* v_unused_4779_; 
v_unused_4777_ = lean_ctor_get(v_x_4745_, 2);
lean_dec(v_unused_4777_);
v_unused_4778_ = lean_ctor_get(v_x_4745_, 1);
lean_dec(v_unused_4778_);
v_unused_4779_ = lean_ctor_get(v_x_4745_, 0);
lean_dec(v_unused_4779_);
v___x_4766_ = v_x_4745_;
v_isShared_4767_ = v_isSharedCheck_4776_;
goto v_resetjp_4765_;
}
else
{
lean_dec(v_x_4745_);
v___x_4766_ = lean_box(0);
v_isShared_4767_ = v_isSharedCheck_4776_;
goto v_resetjp_4765_;
}
v_resetjp_4765_:
{
if (!lean_is_scalar(v___x_4764_))
{
lean_object* v_val_4774_; 
lean_del_object(v___x_4766_);
lean_dec_ref(v_args_4748_);
lean_dec(v_kind_4747_);
lean_dec(v_info_4746_);
v_val_4774_ = lean_ctor_get(v___x_4764_, 0);
lean_inc(v_val_4774_);
lean_dec_ref_known(v___x_4764_, 1);
v_x_4745_ = v_val_4774_;
goto _start;
}
else
{
size_t v_sz_4768_; size_t v___x_4769_; lean_object* v___x_4770_; lean_object* v___x_4772_; 
v_sz_4768_ = lean_array_size(v_args_4748_);
v___x_4769_ = ((size_t)0ULL);
v___x_4770_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4744_, v_sz_4768_, v___x_4769_, v_args_4748_);
if (v_isShared_4767_ == 0)
{
lean_ctor_set(v___x_4766_, 2, v___x_4770_);
v___x_4772_ = v___x_4766_;
goto v_reusejp_4771_;
}
else
{
lean_object* v_reuseFailAlloc_4773_; 
v_reuseFailAlloc_4773_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4773_, 0, v_info_4746_);
lean_ctor_set(v_reuseFailAlloc_4773_, 1, v_kind_4747_);
lean_ctor_set(v_reuseFailAlloc_4773_, 2, v___x_4770_);
v___x_4772_ = v_reuseFailAlloc_4773_;
goto v_reusejp_4771_;
}
v_reusejp_4771_:
{
return v___x_4772_;
}
}
}
}
}
else
{
lean_dec_ref(v_ctx_4744_);
return v_x_4745_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(lean_object* v_ctx_4780_, size_t v_sz_4781_, size_t v_i_4782_, lean_object* v_bs_4783_){
_start:
{
uint8_t v___x_4784_; 
v___x_4784_ = lean_usize_dec_lt(v_i_4782_, v_sz_4781_);
if (v___x_4784_ == 0)
{
lean_dec_ref(v_ctx_4780_);
return v_bs_4783_;
}
else
{
lean_object* v_v_4785_; lean_object* v___x_4786_; lean_object* v_bs_x27_4787_; lean_object* v___x_4788_; size_t v___x_4789_; size_t v___x_4790_; lean_object* v___x_4791_; 
v_v_4785_ = lean_array_uget(v_bs_4783_, v_i_4782_);
v___x_4786_ = lean_unsigned_to_nat(0u);
v_bs_x27_4787_ = lean_array_uset(v_bs_4783_, v_i_4782_, v___x_4786_);
lean_inc_ref(v_ctx_4780_);
v___x_4788_ = l_Lean_Fmt_resolveChoiceNodes(v_ctx_4780_, v_v_4785_);
v___x_4789_ = ((size_t)1ULL);
v___x_4790_ = lean_usize_add(v_i_4782_, v___x_4789_);
v___x_4791_ = lean_array_uset(v_bs_x27_4787_, v_i_4782_, v___x_4788_);
v_i_4782_ = v___x_4790_;
v_bs_4783_ = v___x_4791_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0___boxed(lean_object* v_ctx_4793_, lean_object* v_sz_4794_, lean_object* v_i_4795_, lean_object* v_bs_4796_){
_start:
{
size_t v_sz_boxed_4797_; size_t v_i_boxed_4798_; lean_object* v_res_4799_; 
v_sz_boxed_4797_ = lean_unbox_usize(v_sz_4794_);
lean_dec(v_sz_4794_);
v_i_boxed_4798_ = lean_unbox_usize(v_i_4795_);
lean_dec(v_i_4795_);
v_res_4799_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_resolveChoiceNodes_spec__0(v_ctx_4793_, v_sz_boxed_4797_, v_i_boxed_4798_, v_bs_4796_);
return v_res_4799_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3(void){
_start:
{
lean_object* v___x_4806_; lean_object* v___x_4807_; lean_object* v___x_4808_; 
v___x_4806_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtChoiceNode___boxed), 3, 0);
v___x_4807_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__2));
v___x_4808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4808_, 0, v___x_4807_);
lean_ctor_set(v___x_4808_, 1, v___x_4806_);
return v___x_4808_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4(void){
_start:
{
lean_object* v___x_4809_; lean_object* v___x_4810_; 
v___x_4809_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__3);
v___x_4810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4810_, 0, v___x_4809_);
return v___x_4810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(lean_object* v_kind_4811_){
_start:
{
lean_object* v___x_4812_; uint8_t v___x_4813_; 
v___x_4812_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtRaw_go___closed__1));
v___x_4813_ = lean_name_eq(v_kind_4811_, v___x_4812_);
if (v___x_4813_ == 0)
{
lean_object* v___x_4814_; 
v___x_4814_ = lean_box(0);
return v___x_4814_;
}
else
{
lean_object* v___x_4815_; 
v___x_4815_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___closed__4);
return v___x_4815_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg___boxed(lean_object* v_kind_4816_){
_start:
{
lean_object* v_res_4817_; 
v_res_4817_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(v_kind_4816_);
lean_dec(v_kind_4816_);
return v_res_4817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider(lean_object* v_x_4818_, lean_object* v_x_4819_, lean_object* v_kind_4820_){
_start:
{
lean_object* v___x_4821_; 
v___x_4821_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___redArg(v_kind_4820_);
return v___x_4821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___boxed(lean_object* v_x_4822_, lean_object* v_x_4823_, lean_object* v_kind_4824_){
_start:
{
lean_object* v_res_4825_; 
v_res_4825_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider(v_x_4822_, v_x_4823_, v_kind_4824_);
lean_dec(v_kind_4824_);
lean_dec_ref(v_x_4823_);
lean_dec_ref(v_x_4822_);
return v_res_4825_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(lean_object* v_x_4831_){
_start:
{
if (lean_obj_tag(v_x_4831_) == 1)
{
lean_object* v_pre_4832_; lean_object* v_str_4833_; lean_object* v___x_4834_; uint8_t v___x_4835_; 
v_pre_4832_ = lean_ctor_get(v_x_4831_, 0);
v_str_4833_ = lean_ctor_get(v_x_4831_, 1);
v___x_4834_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__0));
v___x_4835_ = lean_string_dec_eq(v_str_4833_, v___x_4834_);
if (v___x_4835_ == 0)
{
lean_object* v___x_4836_; uint8_t v___x_4837_; 
v___x_4836_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__1));
v___x_4837_ = lean_string_dec_eq(v_str_4833_, v___x_4836_);
if (v___x_4837_ == 0)
{
lean_object* v___x_4838_; uint8_t v___x_4839_; 
v___x_4838_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__2));
v___x_4839_ = lean_string_dec_eq(v_str_4833_, v___x_4838_);
if (v___x_4839_ == 0)
{
lean_object* v___x_4840_; uint8_t v___x_4841_; 
v___x_4840_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__3));
v___x_4841_ = lean_string_dec_eq(v_str_4833_, v___x_4840_);
if (v___x_4841_ == 0)
{
lean_object* v___x_4842_; uint8_t v___x_4843_; 
v___x_4842_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___closed__4));
v___x_4843_ = lean_string_dec_eq(v_str_4833_, v___x_4842_);
if (v___x_4843_ == 0)
{
return v___x_4843_;
}
else
{
if (lean_obj_tag(v_pre_4832_) == 0)
{
return v___x_4843_;
}
else
{
return v___x_4841_;
}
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
return v___x_4837_;
}
}
else
{
return v___x_4835_;
}
}
else
{
uint8_t v___x_4844_; 
v___x_4844_ = 0;
return v___x_4844_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind___boxed(lean_object* v_x_4845_){
_start:
{
uint8_t v_res_4846_; lean_object* v_r_4847_; 
v_res_4846_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(v_x_4845_);
lean_dec(v_x_4845_);
v_r_4847_ = lean_box(v_res_4846_);
return v_r_4847_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2(void){
_start:
{
lean_object* v___x_4853_; lean_object* v___x_4854_; lean_object* v___x_4855_; 
v___x_4853_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtAtomic___boxed), 3, 0);
v___x_4854_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__1));
v___x_4855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4855_, 0, v___x_4854_);
lean_ctor_set(v___x_4855_, 1, v___x_4853_);
return v___x_4855_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3(void){
_start:
{
lean_object* v___x_4856_; lean_object* v___x_4857_; 
v___x_4856_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__2);
v___x_4857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4857_, 0, v___x_4856_);
return v___x_4857_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(lean_object* v_kind_4858_){
_start:
{
uint8_t v___x_4859_; 
v___x_4859_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_isAntiquotKind(v_kind_4858_);
if (v___x_4859_ == 0)
{
lean_object* v___x_4860_; 
v___x_4860_ = lean_box(0);
return v___x_4860_;
}
else
{
lean_object* v___x_4861_; 
v___x_4861_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3);
return v___x_4861_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___boxed(lean_object* v_kind_4862_){
_start:
{
lean_object* v_res_4863_; 
v_res_4863_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(v_kind_4862_);
lean_dec(v_kind_4862_);
return v_res_4863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider(lean_object* v_x_4864_, lean_object* v_x_4865_, lean_object* v_kind_4866_){
_start:
{
lean_object* v___x_4867_; 
v___x_4867_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg(v_kind_4866_);
return v___x_4867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___boxed(lean_object* v_x_4868_, lean_object* v_x_4869_, lean_object* v_kind_4870_){
_start:
{
lean_object* v_res_4871_; 
v_res_4871_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider(v_x_4868_, v_x_4869_, v_kind_4870_);
lean_dec(v_kind_4870_);
lean_dec_ref(v_x_4869_);
lean_dec_ref(v_x_4868_);
return v_res_4871_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4(void){
_start:
{
lean_object* v___x_4882_; lean_object* v___x_4883_; lean_object* v___x_4884_; 
v___x_4882_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPostfixOperator___boxed), 3, 0);
v___x_4883_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__3));
v___x_4884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4884_, 0, v___x_4883_);
lean_ctor_set(v___x_4884_, 1, v___x_4882_);
return v___x_4884_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5(void){
_start:
{
lean_object* v___x_4885_; lean_object* v___x_4886_; 
v___x_4885_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__4);
v___x_4886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4886_, 0, v___x_4885_);
return v___x_4886_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8(void){
_start:
{
lean_object* v___x_4892_; lean_object* v___x_4893_; lean_object* v___x_4894_; 
v___x_4892_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtPrefixOperator___boxed), 3, 0);
v___x_4893_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__7));
v___x_4894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4894_, 0, v___x_4893_);
lean_ctor_set(v___x_4894_, 1, v___x_4892_);
return v___x_4894_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9(void){
_start:
{
lean_object* v___x_4895_; lean_object* v___x_4896_; 
v___x_4895_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__8);
v___x_4896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4896_, 0, v___x_4895_);
return v___x_4896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider(lean_object* v_env_4897_, lean_object* v_opts_4898_, lean_object* v_kind_4899_){
_start:
{
lean_object* v___x_4900_; 
v___x_4900_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperationOfParserDescr_x3f(v_env_4897_, v_opts_4898_, v_kind_4899_);
if (lean_obj_tag(v___x_4900_) == 1)
{
lean_object* v_val_4901_; lean_object* v___x_4903_; uint8_t v_isShared_4904_; uint8_t v_isSharedCheck_4911_; 
v_val_4901_ = lean_ctor_get(v___x_4900_, 0);
v_isSharedCheck_4911_ = !lean_is_exclusive(v___x_4900_);
if (v_isSharedCheck_4911_ == 0)
{
v___x_4903_ = v___x_4900_;
v_isShared_4904_ = v_isSharedCheck_4911_;
goto v_resetjp_4902_;
}
else
{
lean_inc(v_val_4901_);
lean_dec(v___x_4900_);
v___x_4903_ = lean_box(0);
v_isShared_4904_ = v_isSharedCheck_4911_;
goto v_resetjp_4902_;
}
v_resetjp_4902_:
{
lean_object* v___x_4905_; lean_object* v___x_4906_; lean_object* v___x_4907_; lean_object* v___x_4909_; 
v___x_4905_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__1));
v___x_4906_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtInfixOperator___boxed), 4, 1);
lean_closure_set(v___x_4906_, 0, v_val_4901_);
v___x_4907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4907_, 0, v___x_4905_);
lean_ctor_set(v___x_4907_, 1, v___x_4906_);
if (v_isShared_4904_ == 0)
{
lean_ctor_set(v___x_4903_, 0, v___x_4907_);
v___x_4909_ = v___x_4903_;
goto v_reusejp_4908_;
}
else
{
lean_object* v_reuseFailAlloc_4910_; 
v_reuseFailAlloc_4910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4910_, 0, v___x_4907_);
v___x_4909_ = v_reuseFailAlloc_4910_;
goto v_reusejp_4908_;
}
v_reusejp_4908_:
{
return v___x_4909_;
}
}
}
else
{
uint8_t v___x_4912_; 
lean_dec(v___x_4900_);
v___x_4912_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPrefixFormatter(v_env_4897_, v_opts_4898_, v_kind_4899_);
if (v___x_4912_ == 0)
{
uint8_t v___x_4913_; 
v___x_4913_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasPostfixFormatter(v_env_4897_, v_opts_4898_, v_kind_4899_);
if (v___x_4913_ == 0)
{
lean_object* v___x_4914_; 
v___x_4914_ = lean_box(0);
return v___x_4914_;
}
else
{
lean_object* v___x_4915_; 
v___x_4915_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__5);
return v___x_4915_;
}
}
else
{
lean_object* v___x_4916_; 
v___x_4916_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___closed__9);
return v___x_4916_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___boxed(lean_object* v_env_4917_, lean_object* v_opts_4918_, lean_object* v_kind_4919_){
_start:
{
lean_object* v_res_4920_; 
v_res_4920_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider(v_env_4917_, v_opts_4918_, v_kind_4919_);
lean_dec(v_kind_4919_);
lean_dec_ref(v_opts_4918_);
lean_dec_ref(v_env_4917_);
return v_res_4920_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider(lean_object* v_env_4921_, lean_object* v_opts_4922_, lean_object* v_kind_4923_){
_start:
{
uint8_t v___x_4924_; 
v___x_4924_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_hasAtomicFormatter(v_env_4921_, v_opts_4922_, v_kind_4923_);
if (v___x_4924_ == 0)
{
lean_object* v___x_4925_; 
v___x_4925_ = lean_box(0);
return v___x_4925_;
}
else
{
lean_object* v___x_4926_; 
v___x_4926_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___redArg___closed__3);
return v___x_4926_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider___boxed(lean_object* v_env_4927_, lean_object* v_opts_4928_, lean_object* v_kind_4929_){
_start:
{
lean_object* v_res_4930_; 
v_res_4930_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider(v_env_4927_, v_opts_4928_, v_kind_4929_);
lean_dec(v_kind_4929_);
lean_dec_ref(v_opts_4928_);
lean_dec_ref(v_env_4927_);
return v_res_4930_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(lean_object* v_x_4931_, lean_object* v_x_4932_){
_start:
{
if (!lean_is_scalar(v_x_4931_))
{
if (!lean_is_scalar(v_x_4932_))
{
lean_object* v_val_4936_; lean_object* v_val_4937_; uint8_t v___x_4938_; 
v_val_4936_ = lean_ctor_get(v_x_4931_, 0);
v_val_4937_ = lean_ctor_get(v_x_4932_, 0);
v___x_4938_ = lean_nat_dec_eq(v_val_4936_, v_val_4937_);
return v___x_4938_;
}
else
{
uint8_t v___x_4935_; 
v___x_4935_ = 0;
return v___x_4935_;
}
}
else
{
if (!lean_is_scalar(v_x_4932_))
{
uint8_t v___x_4934_; 
v___x_4934_ = 0;
return v___x_4934_;
}
else
{
uint8_t v___x_4933_; 
v___x_4933_ = 1;
return v___x_4933_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0___boxed(lean_object* v_x_4939_, lean_object* v_x_4940_){
_start:
{
uint8_t v_res_4941_; lean_object* v_r_4942_; 
v_res_4941_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(v_x_4939_, v_x_4940_);
lean_dec(v_x_4940_);
lean_dec(v_x_4939_);
v_r_4942_ = lean_box(v_res_4941_);
return v_r_4942_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1(lean_object* v_lineInfos_4943_, lean_object* v___f_4944_, lean_object* v___f_4945_, lean_object* v_pos_4946_){
_start:
{
lean_object* v___x_4947_; 
v___x_4947_ = l_Lean_Fmt_binSearchRightmost___redArg(v_lineInfos_4943_, v_pos_4946_, v___f_4944_, v___f_4945_);
if (!lean_is_scalar(v___x_4947_))
{
lean_object* v_val_4949_; lean_object* v___x_4951_; uint8_t v_isShared_4952_; uint8_t v_isSharedCheck_4957_; 
v_val_4949_ = lean_ctor_get(v___x_4947_, 0);
v_isSharedCheck_4957_ = !lean_is_exclusive(v___x_4947_);
if (v_isSharedCheck_4957_ == 0)
{
v___x_4951_ = v___x_4947_;
v_isShared_4952_ = v_isSharedCheck_4957_;
goto v_resetjp_4950_;
}
else
{
lean_inc(v_val_4949_);
lean_dec(v___x_4947_);
v___x_4951_ = lean_box(0);
v_isShared_4952_ = v_isSharedCheck_4957_;
goto v_resetjp_4950_;
}
v_resetjp_4950_:
{
lean_object* v_fst_4953_; lean_object* v___x_4955_; 
v_fst_4953_ = lean_ctor_get(v_val_4949_, 0);
lean_inc(v_fst_4953_);
lean_dec(v_val_4949_);
if (v_isShared_4952_ == 0)
{
lean_ctor_set(v___x_4951_, 0, v_fst_4953_);
v___x_4955_ = v___x_4951_;
goto v_reusejp_4954_;
}
else
{
lean_object* v_reuseFailAlloc_4956_; 
v_reuseFailAlloc_4956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4956_, 0, v_fst_4953_);
v___x_4955_ = v_reuseFailAlloc_4956_;
goto v_reusejp_4954_;
}
v_reusejp_4954_:
{
return v___x_4955_;
}
}
}
else
{
lean_object* v___x_4948_; 
v___x_4948_ = lean_box(0);
return v___x_4948_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1___boxed(lean_object* v_lineInfos_4958_, lean_object* v___f_4959_, lean_object* v___f_4960_, lean_object* v_pos_4961_){
_start:
{
lean_object* v_res_4962_; 
v_res_4962_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1(v_lineInfos_4958_, v___f_4959_, v___f_4960_, v_pos_4961_);
lean_dec_ref(v_lineInfos_4958_);
return v_res_4962_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(lean_object* v_lineInfos_4963_, lean_object* v_a_4964_, lean_object* v_b_4965_){
_start:
{
lean_object* v___f_4966_; lean_object* v___f_4967_; lean_object* v___x_4968_; lean_object* v___x_4969_; uint8_t v___x_4970_; 
v___f_4966_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__4));
v___f_4967_ = ((lean_object*)(l_Lean_Fmt_getLineInfo_x21___closed__5));
v___x_4968_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1(v_lineInfos_4963_, v___f_4966_, v___f_4967_, v_a_4964_);
v___x_4969_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___lam__1(v_lineInfos_4963_, v___f_4966_, v___f_4967_, v_b_4965_);
v___x_4970_ = l_instBEqOption_beq___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine_spec__0(v___x_4968_, v___x_4969_);
lean_dec(v___x_4969_);
lean_dec(v___x_4968_);
return v___x_4970_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine___boxed(lean_object* v_lineInfos_4971_, lean_object* v_a_4972_, lean_object* v_b_4973_){
_start:
{
uint8_t v_res_4974_; lean_object* v_r_4975_; 
v_res_4974_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_4971_, v_a_4972_, v_b_4973_);
lean_dec_ref(v_lineInfos_4971_);
v_r_4975_ = lean_box(v_res_4974_);
return v_r_4975_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(lean_object* v_val_4976_, uint8_t v_opOnLhsLine_4977_, lean_object* v_val_4978_, uint8_t v_opOnRhsLine_4979_, lean_object* v___x_4980_, lean_object* v___x_4981_, lean_object* v_as_4982_, size_t v_sz_4983_, size_t v_i_4984_, lean_object* v_b_4985_){
_start:
{
lean_object* v_a_4987_; uint8_t v___x_4991_; 
v___x_4991_ = lean_usize_dec_lt(v_i_4984_, v_sz_4983_);
if (v___x_4991_ == 0)
{
lean_dec_ref(v_val_4978_);
lean_dec_ref(v_val_4976_);
return v_b_4985_;
}
else
{
lean_object* v_a_4992_; uint8_t v_kind_4993_; uint8_t v_placement_4994_; lean_object* v_originalTokenRange_4995_; lean_object* v_originalWhitespaceRange_4996_; uint8_t v_originalWhitespaceKind_4997_; lean_object* v_content_4998_; uint8_t v_emptyLineBefore_4999_; uint8_t v___y_5006_; 
v_a_4992_ = lean_array_uget_borrowed(v_as_4982_, v_i_4984_);
v_kind_4993_ = lean_ctor_get_uint8(v_a_4992_, sizeof(void*)*3);
v_placement_4994_ = lean_ctor_get_uint8(v_a_4992_, sizeof(void*)*3 + 1);
v_originalTokenRange_4995_ = lean_ctor_get(v_a_4992_, 0);
v_originalWhitespaceRange_4996_ = lean_ctor_get(v_a_4992_, 1);
v_originalWhitespaceKind_4997_ = lean_ctor_get_uint8(v_a_4992_, sizeof(void*)*3 + 2);
v_content_4998_ = lean_ctor_get(v_a_4992_, 2);
v_emptyLineBefore_4999_ = lean_ctor_get_uint8(v_a_4992_, sizeof(void*)*3 + 3);
if (v_placement_4994_ == 0)
{
lean_object* v___x_5009_; uint8_t v___x_5010_; 
v___x_5009_ = lean_unsigned_to_nat(3u);
v___x_5010_ = lean_nat_dec_eq(v___x_4980_, v___x_5009_);
v___y_5006_ = v___x_5010_;
goto v___jp_5005_;
}
else
{
lean_object* v___x_5011_; uint8_t v___x_5012_; 
v___x_5011_ = lean_unsigned_to_nat(0u);
v___x_5012_ = lean_nat_dec_eq(v___x_4981_, v___x_5011_);
v___y_5006_ = v___x_5012_;
goto v___jp_5005_;
}
v___jp_5000_:
{
uint8_t v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; lean_object* v___x_5004_; 
v___x_5001_ = 1;
lean_inc_ref(v_content_4998_);
lean_inc_ref(v_originalWhitespaceRange_4996_);
lean_inc_ref(v_originalTokenRange_4995_);
v___x_5002_ = lean_alloc_ctor(0, 3, 4);
lean_ctor_set(v___x_5002_, 0, v_originalTokenRange_4995_);
lean_ctor_set(v___x_5002_, 1, v_originalWhitespaceRange_4996_);
lean_ctor_set(v___x_5002_, 2, v_content_4998_);
lean_ctor_set_uint8(v___x_5002_, sizeof(void*)*3, v_kind_4993_);
lean_ctor_set_uint8(v___x_5002_, sizeof(void*)*3 + 1, v___x_5001_);
lean_ctor_set_uint8(v___x_5002_, sizeof(void*)*3 + 2, v_originalWhitespaceKind_4997_);
lean_ctor_set_uint8(v___x_5002_, sizeof(void*)*3 + 3, v_emptyLineBefore_4999_);
lean_inc_ref(v_val_4976_);
v___x_5003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5003_, 0, v___x_5002_);
lean_ctor_set(v___x_5003_, 1, v_val_4976_);
v___x_5004_ = lean_array_push(v_b_4985_, v___x_5003_);
v_a_4987_ = v___x_5004_;
goto v___jp_4986_;
}
v___jp_5005_:
{
if (v___y_5006_ == 0)
{
goto v___jp_5000_;
}
else
{
if (v_opOnRhsLine_4979_ == 0)
{
if (v_opOnLhsLine_4977_ == 0)
{
goto v___jp_5000_;
}
else
{
lean_object* v___x_5007_; lean_object* v___x_5008_; 
lean_inc_ref(v_val_4978_);
lean_inc(v_a_4992_);
v___x_5007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5007_, 0, v_a_4992_);
lean_ctor_set(v___x_5007_, 1, v_val_4978_);
v___x_5008_ = lean_array_push(v_b_4985_, v___x_5007_);
v_a_4987_ = v___x_5008_;
goto v___jp_4986_;
}
}
else
{
v_a_4987_ = v_b_4985_;
goto v___jp_4986_;
}
}
}
}
v___jp_4986_:
{
size_t v___x_4988_; size_t v___x_4989_; 
v___x_4988_ = ((size_t)1ULL);
v___x_4989_ = lean_usize_add(v_i_4984_, v___x_4988_);
v_i_4984_ = v___x_4989_;
v_b_4985_ = v_a_4987_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0___boxed(lean_object* v_val_5013_, lean_object* v_opOnLhsLine_5014_, lean_object* v_val_5015_, lean_object* v_opOnRhsLine_5016_, lean_object* v___x_5017_, lean_object* v___x_5018_, lean_object* v_as_5019_, lean_object* v_sz_5020_, lean_object* v_i_5021_, lean_object* v_b_5022_){
_start:
{
uint8_t v_opOnLhsLine_boxed_5023_; uint8_t v_opOnRhsLine_boxed_5024_; size_t v_sz_boxed_5025_; size_t v_i_boxed_5026_; lean_object* v_res_5027_; 
v_opOnLhsLine_boxed_5023_ = lean_unbox(v_opOnLhsLine_5014_);
v_opOnRhsLine_boxed_5024_ = lean_unbox(v_opOnRhsLine_5016_);
v_sz_boxed_5025_ = lean_unbox_usize(v_sz_5020_);
lean_dec(v_sz_5020_);
v_i_boxed_5026_ = lean_unbox_usize(v_i_5021_);
lean_dec(v_i_5021_);
v_res_5027_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(v_val_5013_, v_opOnLhsLine_boxed_5023_, v_val_5015_, v_opOnRhsLine_boxed_5024_, v___x_5017_, v___x_5018_, v_as_5019_, v_sz_boxed_5025_, v_i_boxed_5026_, v_b_5022_);
lean_dec_ref(v_as_5019_);
lean_dec(v___x_5018_);
lean_dec(v___x_5017_);
return v_res_5027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector(lean_object* v_ctx_5030_, lean_object* v_stx_5031_){
_start:
{
lean_object* v___x_5034_; lean_object* v___x_5035_; uint8_t v___x_5036_; 
v___x_5034_ = l_Lean_Syntax_getNumArgs(v_stx_5031_);
v___x_5035_ = lean_unsigned_to_nat(3u);
v___x_5036_ = lean_nat_dec_eq(v___x_5034_, v___x_5035_);
if (v___x_5036_ == 0)
{
lean_object* v___x_5037_; 
lean_dec(v___x_5034_);
lean_dec(v_stx_5031_);
v___x_5037_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5037_;
}
else
{
lean_object* v___x_5038_; lean_object* v___x_5039_; uint8_t v___x_5040_; 
v___x_5038_ = lean_unsigned_to_nat(1u);
v___x_5039_ = l_Lean_Syntax_getArg(v_stx_5031_, v___x_5038_);
v___x_5040_ = l_Lean_Syntax_isAtom(v___x_5039_);
if (v___x_5040_ == 0)
{
lean_object* v___x_5041_; 
lean_dec(v___x_5039_);
lean_dec(v___x_5034_);
lean_dec(v_stx_5031_);
v___x_5041_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5041_;
}
else
{
lean_object* v_env_5042_; lean_object* v_opts_5043_; lean_object* v_lineInfos_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; 
v_env_5042_ = lean_ctor_get(v_ctx_5030_, 0);
v_opts_5043_ = lean_ctor_get(v_ctx_5030_, 1);
v_lineInfos_5044_ = lean_ctor_get(v_ctx_5030_, 2);
v___x_5045_ = lean_unsigned_to_nat(0u);
v___x_5046_ = l_Lean_Syntax_getArg(v_stx_5031_, v___x_5045_);
v___x_5047_ = lean_unsigned_to_nat(2u);
v___x_5048_ = l_Lean_Syntax_getArg(v_stx_5031_, v___x_5047_);
v___x_5049_ = l_Lean_Syntax_getKind(v_stx_5031_);
v___x_5050_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_getInfixOperation_x3f(v_env_5042_, v_opts_5043_, v___x_5049_);
lean_dec(v___x_5049_);
if (!lean_is_scalar(v___x_5050_))
{
lean_object* v_comments_5052_; lean_object* v___x_5053_; uint8_t v___x_5054_; 
lean_dec_ref_known(v___x_5050_, 1);
v_comments_5052_ = l_Lean_Fmt_CommentCollector_Context_trailingComments(v_ctx_5030_, v___x_5039_);
v___x_5053_ = lean_array_get_size(v_comments_5052_);
v___x_5054_ = lean_nat_dec_eq(v___x_5053_, v___x_5045_);
if (v___x_5054_ == 0)
{
lean_object* v___x_5055_; lean_object* v___x_5056_; 
v___x_5055_ = l_Lean_Syntax_getTailInfo(v___x_5046_);
lean_dec(v___x_5046_);
v___x_5056_ = l_Lean_SourceInfo_getRange_x3f(v___x_5054_, v___x_5055_);
lean_dec(v___x_5055_);
if (lean_obj_tag(v___x_5056_) == 1)
{
lean_object* v_val_5057_; lean_object* v___x_5058_; 
v_val_5057_ = lean_ctor_get(v___x_5056_, 0);
lean_inc(v_val_5057_);
lean_dec_ref_known(v___x_5056_, 1);
v___x_5058_ = l_Lean_Syntax_getRange_x3f(v___x_5039_, v___x_5054_);
lean_dec(v___x_5039_);
if (lean_obj_tag(v___x_5058_) == 1)
{
lean_object* v_val_5059_; lean_object* v___x_5060_; 
v_val_5059_ = lean_ctor_get(v___x_5058_, 0);
lean_inc(v_val_5059_);
lean_dec_ref_known(v___x_5058_, 1);
v___x_5060_ = l_Lean_Syntax_getPos_x3f(v___x_5048_, v___x_5054_);
lean_dec(v___x_5048_);
if (lean_obj_tag(v___x_5060_) == 1)
{
lean_object* v_val_5061_; lean_object* v_stop_5062_; lean_object* v_start_5063_; lean_object* v_stop_5064_; uint8_t v_opOnLhsLine_5065_; uint8_t v_opOnRhsLine_5066_; lean_object* v_r_5067_; size_t v_sz_5068_; size_t v___x_5069_; lean_object* v___x_5070_; 
v_val_5061_ = lean_ctor_get(v___x_5060_, 0);
lean_inc(v_val_5061_);
lean_dec_ref_known(v___x_5060_, 1);
v_stop_5062_ = lean_ctor_get(v_val_5057_, 1);
v_start_5063_ = lean_ctor_get(v_val_5059_, 0);
v_stop_5064_ = lean_ctor_get(v_val_5059_, 1);
lean_inc(v_start_5063_);
lean_inc(v_stop_5062_);
v_opOnLhsLine_5065_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_5044_, v_stop_5062_, v_start_5063_);
lean_inc(v_stop_5064_);
v_opOnRhsLine_5066_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_sameLine(v_lineInfos_5044_, v_stop_5064_, v_val_5061_);
v_r_5067_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
v_sz_5068_ = lean_array_size(v_comments_5052_);
v___x_5069_ = ((size_t)0ULL);
v___x_5070_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector_spec__0(v_val_5059_, v_opOnLhsLine_5065_, v_val_5057_, v_opOnRhsLine_5066_, v___x_5034_, v___x_5053_, v_comments_5052_, v_sz_5068_, v___x_5069_, v_r_5067_);
lean_dec_ref(v_comments_5052_);
lean_dec(v___x_5034_);
return v___x_5070_;
}
else
{
lean_dec(v___x_5060_);
lean_dec(v_val_5059_);
lean_dec(v_val_5057_);
lean_dec_ref(v_comments_5052_);
lean_dec(v___x_5034_);
goto v___jp_5032_;
}
}
else
{
lean_dec(v___x_5058_);
lean_dec(v_val_5057_);
lean_dec_ref(v_comments_5052_);
lean_dec(v___x_5048_);
lean_dec(v___x_5034_);
goto v___jp_5032_;
}
}
else
{
lean_dec(v___x_5056_);
lean_dec_ref(v_comments_5052_);
lean_dec(v___x_5048_);
lean_dec(v___x_5039_);
lean_dec(v___x_5034_);
goto v___jp_5032_;
}
}
else
{
lean_object* v___x_5071_; 
lean_dec_ref(v_comments_5052_);
lean_dec(v___x_5048_);
lean_dec(v___x_5046_);
lean_dec(v___x_5039_);
lean_dec(v___x_5034_);
v___x_5071_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5071_;
}
}
else
{
lean_object* v___x_5051_; 
lean_dec(v___x_5048_);
lean_dec(v___x_5046_);
lean_dec(v___x_5039_);
lean_dec(v___x_5034_);
v___x_5051_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5051_;
}
}
}
v___jp_5032_:
{
lean_object* v___x_5033_; 
v___x_5033_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___closed__0));
return v___x_5033_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___boxed(lean_object* v_ctx_5072_, lean_object* v_stx_5073_){
_start:
{
lean_object* v_res_5074_; 
v_res_5074_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector(v_ctx_5072_, v_stx_5073_);
lean_dec_ref(v_ctx_5072_);
return v_res_5074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(lean_object* v___y_5075_, lean_object* v___y_5076_, lean_object* v___y_5077_, lean_object* v___y_5078_){
_start:
{
lean_object* v___x_5079_; 
lean_inc_ref(v___y_5077_);
v___x_5079_ = lean_apply_3(v___y_5075_, v___y_5076_, v___y_5077_, v___y_5078_);
return v___x_5079_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object* v___y_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_){
_start:
{
lean_object* v_res_5084_; 
v_res_5084_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___lam__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(v___y_5080_, v___y_5081_, v___y_5082_, v___y_5083_);
lean_dec_ref(v___y_5082_);
return v_res_5084_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_5087_; lean_object* v___x_5088_; lean_object* v___x_5089_; 
v___f_5087_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__1_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5088_ = l_Lean_Fmt_fmtAttribute;
v___x_5089_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5089_, 0, lean_box(0));
lean_closure_set(v___x_5089_, 1, v___x_5088_);
lean_closure_set(v___x_5089_, 2, v___f_5087_);
return v___x_5089_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_5090_; lean_object* v___x_5091_; lean_object* v___x_5092_; 
v___f_5090_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__0_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5091_ = l_Lean_Fmt_infixFmtAttribute;
v___x_5092_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5092_, 0, lean_box(0));
lean_closure_set(v___x_5092_, 1, v___x_5091_);
lean_closure_set(v___x_5092_, 2, v___f_5090_);
return v___x_5092_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5094_; lean_object* v___x_5095_; lean_object* v___x_5096_; 
v___x_5094_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__4_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5095_ = l_Lean_Fmt_conditionalFmtAttribute;
v___x_5096_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5096_, 0, lean_box(0));
lean_closure_set(v___x_5096_, 1, v___x_5095_);
lean_closure_set(v___x_5096_, 2, v___x_5094_);
return v___x_5096_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5098_; lean_object* v___x_5099_; lean_object* v___x_5100_; 
v___x_5098_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__6_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_));
v___x_5099_ = l_Lean_Fmt_quantifierFmtAttribute;
v___x_5100_ = lean_alloc_closure((void*)(l_Lean_Fmt_keyedFmtProvider___boxed), 6, 3);
lean_closure_set(v___x_5100_, 0, lean_box(0));
lean_closure_set(v___x_5100_, 1, v___x_5099_);
lean_closure_set(v___x_5100_, 2, v___x_5098_);
return v___x_5100_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5102_; lean_object* v___x_5103_; lean_object* v___x_5104_; 
v___x_5102_ = lean_unsigned_to_nat(1100u);
v___x_5103_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_choiceNodeFmtProvider___boxed), 3, 0);
v___x_5104_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5102_, v___x_5103_);
if (lean_ptr_tag(v___x_5104_) == 0)
{
lean_object* v___x_5105_; lean_object* v___x_5106_; lean_object* v___x_5107_; 
lean_dec_ref_known(v___x_5104_, 1);
v___x_5105_ = lean_unsigned_to_nat(1000u);
v___x_5106_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__2_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5107_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5105_, v___x_5106_);
if (lean_ptr_tag(v___x_5107_) == 0)
{
lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___x_5110_; 
lean_dec_ref_known(v___x_5107_, 1);
v___x_5108_ = lean_unsigned_to_nat(900u);
v___x_5109_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_antiquotFmtProvider___boxed), 3, 0);
v___x_5110_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5108_, v___x_5109_);
if (lean_ptr_tag(v___x_5110_) == 0)
{
lean_object* v___x_5111_; lean_object* v___x_5112_; lean_object* v___x_5113_; 
lean_dec_ref_known(v___x_5110_, 1);
v___x_5111_ = lean_unsigned_to_nat(800u);
v___x_5112_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__3_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5113_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5111_, v___x_5112_);
if (lean_ptr_tag(v___x_5113_) == 0)
{
lean_object* v___x_5114_; lean_object* v___x_5115_; 
lean_dec_ref_known(v___x_5113_, 1);
v___x_5114_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__5_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5115_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5111_, v___x_5114_);
if (lean_ptr_tag(v___x_5115_) == 0)
{
lean_object* v___x_5116_; lean_object* v___x_5117_; 
lean_dec_ref_known(v___x_5115_, 1);
v___x_5116_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2__once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn___closed__7_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_);
v___x_5117_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5111_, v___x_5116_);
if (lean_ptr_tag(v___x_5117_) == 0)
{
lean_object* v___x_5118_; lean_object* v___x_5119_; lean_object* v___x_5120_; 
lean_dec_ref_known(v___x_5117_, 1);
v___x_5118_ = lean_unsigned_to_nat(600u);
v___x_5119_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedOperatorFmtProvider___boxed), 3, 0);
v___x_5120_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5118_, v___x_5119_);
if (lean_ptr_tag(v___x_5120_) == 0)
{
lean_object* v___x_5121_; lean_object* v___x_5122_; lean_object* v___x_5123_; 
lean_dec_ref_known(v___x_5120_, 1);
v___x_5121_ = lean_unsigned_to_nat(400u);
v___x_5122_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_derivedAtomicFmtProvider___boxed), 3, 0);
v___x_5123_ = l_Lean_Fmt_addBuiltinFmtProvider(v___x_5121_, v___x_5122_);
return v___x_5123_;
}
else
{
return v___x_5120_;
}
}
else
{
return v___x_5117_;
}
}
else
{
return v___x_5115_;
}
}
else
{
return v___x_5113_;
}
}
else
{
return v___x_5110_;
}
}
else
{
return v___x_5107_;
}
}
else
{
return v___x_5104_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2____boxed(lean_object* v_a_5124_){
_start:
{
lean_object* v_res_5125_; 
v_res_5125_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_3446410055____hygCtx___hyg_2_();
return v_res_5125_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5127_; lean_object* v___x_5128_; lean_object* v___x_5129_; 
v___x_5127_ = lean_unsigned_to_nat(500u);
v___x_5128_ = lean_alloc_closure((void*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_infixOperatorCommentCollector___boxed), 2, 0);
v___x_5129_ = l_Lean_Fmt_addBuiltinCommentCollector(v___x_5127_, v___x_5128_);
return v___x_5129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2____boxed(lean_object* v_a_5130_){
_start:
{
lean_object* v_res_5131_; 
v_res_5131_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_initFn_00___x40_Lean_Fmt_FmtM_Basic_1359926795____hygCtx___hyg_2_();
return v_res_5131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt_x3f(lean_object* v_stx_x3f_5132_, lean_object* v_a_5133_, lean_object* v_a_5134_){
_start:
{
if (lean_obj_tag(v_stx_x3f_5132_) == 1)
{
lean_object* v_val_5135_; lean_object* v___x_5136_; 
v_val_5135_ = lean_ctor_get(v_stx_x3f_5132_, 0);
lean_inc(v_val_5135_);
lean_dec_ref_known(v_stx_x3f_5132_, 1);
v___x_5136_ = l_Lean_Fmt_fmt(v_val_5135_, v_a_5133_, v_a_5134_);
return v___x_5136_;
}
else
{
lean_object* v___x_5137_; lean_object* v___x_5138_; 
lean_dec(v_stx_x3f_5132_);
v___x_5137_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5138_, 0, v___x_5137_);
lean_ctor_set(v___x_5138_, 1, v_a_5134_);
return v___x_5138_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmt_x3f___boxed(lean_object* v_stx_x3f_5139_, lean_object* v_a_5140_, lean_object* v_a_5141_){
_start:
{
lean_object* v_res_5142_; 
v_res_5142_ = l_Lean_Fmt_fmt_x3f(v_stx_x3f_5139_, v_a_5140_, v_a_5141_);
lean_dec_ref(v_a_5140_);
return v_res_5142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith_x3f(lean_object* v_f_5143_, lean_object* v_formatterName_5144_, lean_object* v_stx_x3f_5145_, lean_object* v_a_5146_, lean_object* v_a_5147_){
_start:
{
if (lean_obj_tag(v_stx_x3f_5145_) == 1)
{
lean_object* v_val_5148_; lean_object* v___x_5149_; 
v_val_5148_ = lean_ctor_get(v_stx_x3f_5145_, 0);
lean_inc(v_val_5148_);
lean_dec_ref_known(v_stx_x3f_5145_, 1);
v___x_5149_ = l_Lean_Fmt_fmtWith(v_f_5143_, v_formatterName_5144_, v_val_5148_, v_a_5146_, v_a_5147_);
return v___x_5149_;
}
else
{
lean_object* v___x_5150_; lean_object* v___x_5151_; 
lean_dec(v_stx_x3f_5145_);
lean_dec(v_formatterName_5144_);
lean_dec_ref(v_f_5143_);
v___x_5150_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5151_, 0, v___x_5150_);
lean_ctor_set(v___x_5151_, 1, v_a_5147_);
return v___x_5151_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtWith_x3f___boxed(lean_object* v_f_5152_, lean_object* v_formatterName_5153_, lean_object* v_stx_x3f_5154_, lean_object* v_a_5155_, lean_object* v_a_5156_){
_start:
{
lean_object* v_res_5157_; 
v_res_5157_ = l_Lean_Fmt_fmtWith_x3f(v_f_5152_, v_formatterName_5153_, v_stx_x3f_5154_, v_a_5155_, v_a_5156_);
lean_dec_ref(v_a_5155_);
return v_res_5157_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___redArg(lean_object* v_array_5158_, lean_object* v_a_5159_, lean_object* v_a_5160_){
_start:
{
size_t v_sz_5161_; size_t v___x_5162_; lean_object* v___x_5163_; 
v_sz_5161_ = lean_array_size(v_array_5158_);
v___x_5162_ = ((size_t)0ULL);
v___x_5163_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5161_, v___x_5162_, v_array_5158_, v_a_5159_, v_a_5160_);
return v___x_5163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___redArg___boxed(lean_object* v_array_5164_, lean_object* v_a_5165_, lean_object* v_a_5166_){
_start:
{
lean_object* v_res_5167_; 
v_res_5167_ = l_Lean_Fmt_fmtArray___redArg(v_array_5164_, v_a_5165_, v_a_5166_);
lean_dec_ref(v_a_5165_);
return v_res_5167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray(lean_object* v_ks_5168_, lean_object* v_array_5169_, lean_object* v_a_5170_, lean_object* v_a_5171_){
_start:
{
lean_object* v___x_5172_; 
v___x_5172_ = l_Lean_Fmt_fmtArray___redArg(v_array_5169_, v_a_5170_, v_a_5171_);
return v___x_5172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArray___boxed(lean_object* v_ks_5173_, lean_object* v_array_5174_, lean_object* v_a_5175_, lean_object* v_a_5176_){
_start:
{
lean_object* v_res_5177_; 
v_res_5177_ = l_Lean_Fmt_fmtArray(v_ks_5173_, v_array_5174_, v_a_5175_, v_a_5176_);
lean_dec_ref(v_a_5175_);
lean_dec(v_ks_5173_);
return v_res_5177_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(lean_object* v_f_5178_, lean_object* v_formatterName_5179_, size_t v_sz_5180_, size_t v_i_5181_, lean_object* v_bs_5182_, lean_object* v___y_5183_, lean_object* v___y_5184_){
_start:
{
uint8_t v___x_5185_; 
v___x_5185_ = lean_usize_dec_lt(v_i_5181_, v_sz_5180_);
if (v___x_5185_ == 0)
{
lean_object* v___x_5186_; 
lean_dec(v_formatterName_5179_);
lean_dec_ref(v_f_5178_);
v___x_5186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5186_, 0, v_bs_5182_);
lean_ctor_set(v___x_5186_, 1, v___y_5184_);
return v___x_5186_;
}
else
{
lean_object* v_v_5187_; lean_object* v___x_5188_; 
v_v_5187_ = lean_array_uget_borrowed(v_bs_5182_, v_i_5181_);
lean_inc(v_v_5187_);
lean_inc(v_formatterName_5179_);
lean_inc_ref(v_f_5178_);
v___x_5188_ = l_Lean_Fmt_fmtWith(v_f_5178_, v_formatterName_5179_, v_v_5187_, v___y_5183_, v___y_5184_);
if (lean_ptr_tag(v___x_5188_) == 0)
{
lean_object* v_a_5189_; lean_object* v_a_5190_; lean_object* v___x_5191_; lean_object* v_bs_x27_5192_; size_t v___x_5193_; size_t v___x_5194_; lean_object* v___x_5195_; 
v_a_5189_ = lean_ctor_get(v___x_5188_, 0);
lean_inc(v_a_5189_);
v_a_5190_ = lean_ctor_get(v___x_5188_, 1);
lean_inc(v_a_5190_);
lean_dec_ref_known(v___x_5188_, 2);
v___x_5191_ = lean_unsigned_to_nat(0u);
v_bs_x27_5192_ = lean_array_uset(v_bs_5182_, v_i_5181_, v___x_5191_);
v___x_5193_ = ((size_t)1ULL);
v___x_5194_ = lean_usize_add(v_i_5181_, v___x_5193_);
v___x_5195_ = lean_array_uset(v_bs_x27_5192_, v_i_5181_, v_a_5189_);
v_i_5181_ = v___x_5194_;
v_bs_5182_ = v___x_5195_;
v___y_5184_ = v_a_5190_;
goto _start;
}
else
{
lean_object* v_a_5197_; lean_object* v_a_5198_; lean_object* v___x_5200_; uint8_t v_isShared_5201_; uint8_t v_isSharedCheck_5205_; 
lean_dec_ref(v_bs_5182_);
lean_dec(v_formatterName_5179_);
lean_dec_ref(v_f_5178_);
v_a_5197_ = lean_ctor_get(v___x_5188_, 0);
v_a_5198_ = lean_ctor_get(v___x_5188_, 1);
v_isSharedCheck_5205_ = !lean_is_exclusive(v___x_5188_);
if (v_isSharedCheck_5205_ == 0)
{
v___x_5200_ = v___x_5188_;
v_isShared_5201_ = v_isSharedCheck_5205_;
goto v_resetjp_5199_;
}
else
{
lean_inc(v_a_5198_);
lean_inc(v_a_5197_);
lean_dec(v___x_5188_);
v___x_5200_ = lean_box(0);
v_isShared_5201_ = v_isSharedCheck_5205_;
goto v_resetjp_5199_;
}
v_resetjp_5199_:
{
lean_object* v___x_5203_; 
if (v_isShared_5201_ == 0)
{
v___x_5203_ = v___x_5200_;
goto v_reusejp_5202_;
}
else
{
lean_object* v_reuseFailAlloc_5204_; 
v_reuseFailAlloc_5204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5204_, 0, v_a_5197_);
lean_ctor_set(v_reuseFailAlloc_5204_, 1, v_a_5198_);
v___x_5203_ = v_reuseFailAlloc_5204_;
goto v_reusejp_5202_;
}
v_reusejp_5202_:
{
return v___x_5203_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0___boxed(lean_object* v_f_5206_, lean_object* v_formatterName_5207_, lean_object* v_sz_5208_, lean_object* v_i_5209_, lean_object* v_bs_5210_, lean_object* v___y_5211_, lean_object* v___y_5212_){
_start:
{
size_t v_sz_boxed_5213_; size_t v_i_boxed_5214_; lean_object* v_res_5215_; 
v_sz_boxed_5213_ = lean_unbox_usize(v_sz_5208_);
lean_dec(v_sz_5208_);
v_i_boxed_5214_ = lean_unbox_usize(v_i_5209_);
lean_dec(v_i_5209_);
v_res_5215_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(v_f_5206_, v_formatterName_5207_, v_sz_boxed_5213_, v_i_boxed_5214_, v_bs_5210_, v___y_5211_, v___y_5212_);
lean_dec_ref(v___y_5211_);
return v_res_5215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___redArg(lean_object* v_f_5216_, lean_object* v_formatterName_5217_, lean_object* v_array_5218_, lean_object* v_a_5219_, lean_object* v_a_5220_){
_start:
{
size_t v_sz_5221_; size_t v___x_5222_; lean_object* v___x_5223_; 
v_sz_5221_ = lean_array_size(v_array_5218_);
v___x_5222_ = ((size_t)0ULL);
v___x_5223_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtArrayWith_spec__0(v_f_5216_, v_formatterName_5217_, v_sz_5221_, v___x_5222_, v_array_5218_, v_a_5219_, v_a_5220_);
return v___x_5223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___redArg___boxed(lean_object* v_f_5224_, lean_object* v_formatterName_5225_, lean_object* v_array_5226_, lean_object* v_a_5227_, lean_object* v_a_5228_){
_start:
{
lean_object* v_res_5229_; 
v_res_5229_ = l_Lean_Fmt_fmtArrayWith___redArg(v_f_5224_, v_formatterName_5225_, v_array_5226_, v_a_5227_, v_a_5228_);
lean_dec_ref(v_a_5227_);
return v_res_5229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith(lean_object* v_ks_5230_, lean_object* v_f_5231_, lean_object* v_formatterName_5232_, lean_object* v_array_5233_, lean_object* v_a_5234_, lean_object* v_a_5235_){
_start:
{
lean_object* v___x_5236_; 
v___x_5236_ = l_Lean_Fmt_fmtArrayWith___redArg(v_f_5231_, v_formatterName_5232_, v_array_5233_, v_a_5234_, v_a_5235_);
return v___x_5236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWith___boxed(lean_object* v_ks_5237_, lean_object* v_f_5238_, lean_object* v_formatterName_5239_, lean_object* v_array_5240_, lean_object* v_a_5241_, lean_object* v_a_5242_){
_start:
{
lean_object* v_res_5243_; 
v_res_5243_ = l_Lean_Fmt_fmtArrayWith(v_ks_5237_, v_f_5238_, v_formatterName_5239_, v_array_5240_, v_a_5241_, v_a_5242_);
lean_dec_ref(v_a_5241_);
lean_dec(v_ks_5237_);
return v_res_5243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___redArg(lean_object* v_sepArray_5244_, lean_object* v_a_5245_, lean_object* v_a_5246_){
_start:
{
size_t v_sz_5247_; size_t v___x_5248_; lean_object* v___x_5249_; 
v_sz_5247_ = lean_array_size(v_sepArray_5244_);
v___x_5248_ = ((size_t)0ULL);
v___x_5249_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5247_, v___x_5248_, v_sepArray_5244_, v_a_5245_, v_a_5246_);
if (lean_ptr_tag(v___x_5249_) == 0)
{
lean_object* v_a_5250_; lean_object* v_a_5251_; lean_object* v___x_5253_; uint8_t v_isShared_5254_; uint8_t v_isSharedCheck_5258_; 
v_a_5250_ = lean_ctor_get(v___x_5249_, 0);
v_a_5251_ = lean_ctor_get(v___x_5249_, 1);
v_isSharedCheck_5258_ = !lean_is_exclusive(v___x_5249_);
if (v_isSharedCheck_5258_ == 0)
{
v___x_5253_ = v___x_5249_;
v_isShared_5254_ = v_isSharedCheck_5258_;
goto v_resetjp_5252_;
}
else
{
lean_inc(v_a_5251_);
lean_inc(v_a_5250_);
lean_dec(v___x_5249_);
v___x_5253_ = lean_box(0);
v_isShared_5254_ = v_isSharedCheck_5258_;
goto v_resetjp_5252_;
}
v_resetjp_5252_:
{
lean_object* v___x_5256_; 
if (v_isShared_5254_ == 0)
{
v___x_5256_ = v___x_5253_;
goto v_reusejp_5255_;
}
else
{
lean_object* v_reuseFailAlloc_5257_; 
v_reuseFailAlloc_5257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5257_, 0, v_a_5250_);
lean_ctor_set(v_reuseFailAlloc_5257_, 1, v_a_5251_);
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
lean_object* v_a_5259_; lean_object* v_a_5260_; lean_object* v___x_5262_; uint8_t v_isShared_5263_; uint8_t v_isSharedCheck_5267_; 
v_a_5259_ = lean_ctor_get(v___x_5249_, 0);
v_a_5260_ = lean_ctor_get(v___x_5249_, 1);
v_isSharedCheck_5267_ = !lean_is_exclusive(v___x_5249_);
if (v_isSharedCheck_5267_ == 0)
{
v___x_5262_ = v___x_5249_;
v_isShared_5263_ = v_isSharedCheck_5267_;
goto v_resetjp_5261_;
}
else
{
lean_inc(v_a_5260_);
lean_inc(v_a_5259_);
lean_dec(v___x_5249_);
v___x_5262_ = lean_box(0);
v_isShared_5263_ = v_isSharedCheck_5267_;
goto v_resetjp_5261_;
}
v_resetjp_5261_:
{
lean_object* v___x_5265_; 
if (v_isShared_5263_ == 0)
{
v___x_5265_ = v___x_5262_;
goto v_reusejp_5264_;
}
else
{
lean_object* v_reuseFailAlloc_5266_; 
v_reuseFailAlloc_5266_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5266_, 0, v_a_5259_);
lean_ctor_set(v_reuseFailAlloc_5266_, 1, v_a_5260_);
v___x_5265_ = v_reuseFailAlloc_5266_;
goto v_reusejp_5264_;
}
v_reusejp_5264_:
{
return v___x_5265_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___redArg___boxed(lean_object* v_sepArray_5268_, lean_object* v_a_5269_, lean_object* v_a_5270_){
_start:
{
lean_object* v_res_5271_; 
v_res_5271_ = l_Lean_Fmt_fmtSepArray___redArg(v_sepArray_5268_, v_a_5269_, v_a_5270_);
lean_dec_ref(v_a_5269_);
return v_res_5271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray(lean_object* v_sep_5272_, lean_object* v_sepArray_5273_, lean_object* v_a_5274_, lean_object* v_a_5275_){
_start:
{
lean_object* v___x_5276_; 
v___x_5276_ = l_Lean_Fmt_fmtSepArray___redArg(v_sepArray_5273_, v_a_5274_, v_a_5275_);
return v___x_5276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArray___boxed(lean_object* v_sep_5277_, lean_object* v_sepArray_5278_, lean_object* v_a_5279_, lean_object* v_a_5280_){
_start:
{
lean_object* v_res_5281_; 
v_res_5281_ = l_Lean_Fmt_fmtSepArray(v_sep_5277_, v_sepArray_5278_, v_a_5279_, v_a_5280_);
lean_dec_ref(v_a_5279_);
lean_dec_ref(v_sep_5277_);
return v_res_5281_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(lean_object* v_f_5282_, lean_object* v_formatterName_5283_, size_t v_sz_5284_, size_t v_i_5285_, lean_object* v_bs_5286_, lean_object* v___y_5287_, lean_object* v___y_5288_){
_start:
{
uint8_t v___x_5289_; 
v___x_5289_ = lean_usize_dec_lt(v_i_5285_, v_sz_5284_);
if (v___x_5289_ == 0)
{
lean_object* v___x_5290_; 
lean_dec(v_formatterName_5283_);
lean_dec_ref(v_f_5282_);
v___x_5290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5290_, 0, v_bs_5286_);
lean_ctor_set(v___x_5290_, 1, v___y_5288_);
return v___x_5290_;
}
else
{
lean_object* v_v_5291_; lean_object* v___x_5292_; lean_object* v_bs_x27_5293_; lean_object* v___y_5295_; lean_object* v___x_5311_; lean_object* v___x_5312_; lean_object* v___x_5313_; uint8_t v___x_5314_; 
v_v_5291_ = lean_array_uget(v_bs_5286_, v_i_5285_);
v___x_5292_ = lean_unsigned_to_nat(0u);
v_bs_x27_5293_ = lean_array_uset(v_bs_5286_, v_i_5285_, v___x_5292_);
v___x_5311_ = lean_usize_to_nat(v_i_5285_);
v___x_5312_ = lean_unsigned_to_nat(2u);
v___x_5313_ = lean_nat_mod(v___x_5311_, v___x_5312_);
lean_dec(v___x_5311_);
v___x_5314_ = lean_nat_dec_eq(v___x_5313_, v___x_5292_);
lean_dec(v___x_5313_);
if (v___x_5314_ == 0)
{
lean_object* v___x_5315_; 
v___x_5315_ = l_Lean_Fmt_fmt(v_v_5291_, v___y_5287_, v___y_5288_);
v___y_5295_ = v___x_5315_;
goto v___jp_5294_;
}
else
{
lean_object* v___x_5316_; 
lean_inc(v_formatterName_5283_);
lean_inc_ref(v_f_5282_);
v___x_5316_ = l_Lean_Fmt_fmtWith(v_f_5282_, v_formatterName_5283_, v_v_5291_, v___y_5287_, v___y_5288_);
v___y_5295_ = v___x_5316_;
goto v___jp_5294_;
}
v___jp_5294_:
{
if (lean_ptr_tag(v___y_5295_) == 0)
{
lean_object* v_a_5296_; lean_object* v_a_5297_; size_t v___x_5298_; size_t v___x_5299_; lean_object* v___x_5300_; 
v_a_5296_ = lean_ctor_get(v___y_5295_, 0);
lean_inc(v_a_5296_);
v_a_5297_ = lean_ctor_get(v___y_5295_, 1);
lean_inc(v_a_5297_);
lean_dec_ref_known(v___y_5295_, 2);
v___x_5298_ = ((size_t)1ULL);
v___x_5299_ = lean_usize_add(v_i_5285_, v___x_5298_);
v___x_5300_ = lean_array_uset(v_bs_x27_5293_, v_i_5285_, v_a_5296_);
v_i_5285_ = v___x_5299_;
v_bs_5286_ = v___x_5300_;
v___y_5288_ = v_a_5297_;
goto _start;
}
else
{
lean_object* v_a_5302_; lean_object* v_a_5303_; lean_object* v___x_5305_; uint8_t v_isShared_5306_; uint8_t v_isSharedCheck_5310_; 
lean_dec_ref(v_bs_x27_5293_);
lean_dec(v_formatterName_5283_);
lean_dec_ref(v_f_5282_);
v_a_5302_ = lean_ctor_get(v___y_5295_, 0);
v_a_5303_ = lean_ctor_get(v___y_5295_, 1);
v_isSharedCheck_5310_ = !lean_is_exclusive(v___y_5295_);
if (v_isSharedCheck_5310_ == 0)
{
v___x_5305_ = v___y_5295_;
v_isShared_5306_ = v_isSharedCheck_5310_;
goto v_resetjp_5304_;
}
else
{
lean_inc(v_a_5303_);
lean_inc(v_a_5302_);
lean_dec(v___y_5295_);
v___x_5305_ = lean_box(0);
v_isShared_5306_ = v_isSharedCheck_5310_;
goto v_resetjp_5304_;
}
v_resetjp_5304_:
{
lean_object* v___x_5308_; 
if (v_isShared_5306_ == 0)
{
v___x_5308_ = v___x_5305_;
goto v_reusejp_5307_;
}
else
{
lean_object* v_reuseFailAlloc_5309_; 
v_reuseFailAlloc_5309_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5309_, 0, v_a_5302_);
lean_ctor_set(v_reuseFailAlloc_5309_, 1, v_a_5303_);
v___x_5308_ = v_reuseFailAlloc_5309_;
goto v_reusejp_5307_;
}
v_reusejp_5307_:
{
return v___x_5308_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg___boxed(lean_object* v_f_5317_, lean_object* v_formatterName_5318_, lean_object* v_sz_5319_, lean_object* v_i_5320_, lean_object* v_bs_5321_, lean_object* v___y_5322_, lean_object* v___y_5323_){
_start:
{
size_t v_sz_boxed_5324_; size_t v_i_boxed_5325_; lean_object* v_res_5326_; 
v_sz_boxed_5324_ = lean_unbox_usize(v_sz_5319_);
lean_dec(v_sz_5319_);
v_i_boxed_5325_ = lean_unbox_usize(v_i_5320_);
lean_dec(v_i_5320_);
v_res_5326_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5317_, v_formatterName_5318_, v_sz_boxed_5324_, v_i_boxed_5325_, v_bs_5321_, v___y_5322_, v___y_5323_);
lean_dec_ref(v___y_5322_);
return v_res_5326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___redArg(lean_object* v_f_5327_, lean_object* v_formatterName_5328_, lean_object* v_sepArray_5329_, lean_object* v_a_5330_, lean_object* v_a_5331_){
_start:
{
size_t v_sz_5332_; size_t v___x_5333_; lean_object* v___x_5334_; 
v_sz_5332_ = lean_array_size(v_sepArray_5329_);
v___x_5333_ = ((size_t)0ULL);
v___x_5334_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5327_, v_formatterName_5328_, v_sz_5332_, v___x_5333_, v_sepArray_5329_, v_a_5330_, v_a_5331_);
if (lean_ptr_tag(v___x_5334_) == 0)
{
lean_object* v_a_5335_; lean_object* v_a_5336_; lean_object* v___x_5338_; uint8_t v_isShared_5339_; uint8_t v_isSharedCheck_5343_; 
v_a_5335_ = lean_ctor_get(v___x_5334_, 0);
v_a_5336_ = lean_ctor_get(v___x_5334_, 1);
v_isSharedCheck_5343_ = !lean_is_exclusive(v___x_5334_);
if (v_isSharedCheck_5343_ == 0)
{
v___x_5338_ = v___x_5334_;
v_isShared_5339_ = v_isSharedCheck_5343_;
goto v_resetjp_5337_;
}
else
{
lean_inc(v_a_5336_);
lean_inc(v_a_5335_);
lean_dec(v___x_5334_);
v___x_5338_ = lean_box(0);
v_isShared_5339_ = v_isSharedCheck_5343_;
goto v_resetjp_5337_;
}
v_resetjp_5337_:
{
lean_object* v___x_5341_; 
if (v_isShared_5339_ == 0)
{
v___x_5341_ = v___x_5338_;
goto v_reusejp_5340_;
}
else
{
lean_object* v_reuseFailAlloc_5342_; 
v_reuseFailAlloc_5342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5342_, 0, v_a_5335_);
lean_ctor_set(v_reuseFailAlloc_5342_, 1, v_a_5336_);
v___x_5341_ = v_reuseFailAlloc_5342_;
goto v_reusejp_5340_;
}
v_reusejp_5340_:
{
return v___x_5341_;
}
}
}
else
{
lean_object* v_a_5344_; lean_object* v_a_5345_; lean_object* v___x_5347_; uint8_t v_isShared_5348_; uint8_t v_isSharedCheck_5352_; 
v_a_5344_ = lean_ctor_get(v___x_5334_, 0);
v_a_5345_ = lean_ctor_get(v___x_5334_, 1);
v_isSharedCheck_5352_ = !lean_is_exclusive(v___x_5334_);
if (v_isSharedCheck_5352_ == 0)
{
v___x_5347_ = v___x_5334_;
v_isShared_5348_ = v_isSharedCheck_5352_;
goto v_resetjp_5346_;
}
else
{
lean_inc(v_a_5345_);
lean_inc(v_a_5344_);
lean_dec(v___x_5334_);
v___x_5347_ = lean_box(0);
v_isShared_5348_ = v_isSharedCheck_5352_;
goto v_resetjp_5346_;
}
v_resetjp_5346_:
{
lean_object* v___x_5350_; 
if (v_isShared_5348_ == 0)
{
v___x_5350_ = v___x_5347_;
goto v_reusejp_5349_;
}
else
{
lean_object* v_reuseFailAlloc_5351_; 
v_reuseFailAlloc_5351_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5351_, 0, v_a_5344_);
lean_ctor_set(v_reuseFailAlloc_5351_, 1, v_a_5345_);
v___x_5350_ = v_reuseFailAlloc_5351_;
goto v_reusejp_5349_;
}
v_reusejp_5349_:
{
return v___x_5350_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___redArg___boxed(lean_object* v_f_5353_, lean_object* v_formatterName_5354_, lean_object* v_sepArray_5355_, lean_object* v_a_5356_, lean_object* v_a_5357_){
_start:
{
lean_object* v_res_5358_; 
v_res_5358_ = l_Lean_Fmt_fmtSepArrayWith___redArg(v_f_5353_, v_formatterName_5354_, v_sepArray_5355_, v_a_5356_, v_a_5357_);
lean_dec_ref(v_a_5356_);
return v_res_5358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith(lean_object* v_sep_5359_, lean_object* v_f_5360_, lean_object* v_formatterName_5361_, lean_object* v_sepArray_5362_, lean_object* v_a_5363_, lean_object* v_a_5364_){
_start:
{
lean_object* v___x_5365_; 
v___x_5365_ = l_Lean_Fmt_fmtSepArrayWith___redArg(v_f_5360_, v_formatterName_5361_, v_sepArray_5362_, v_a_5363_, v_a_5364_);
return v___x_5365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtSepArrayWith___boxed(lean_object* v_sep_5366_, lean_object* v_f_5367_, lean_object* v_formatterName_5368_, lean_object* v_sepArray_5369_, lean_object* v_a_5370_, lean_object* v_a_5371_){
_start:
{
lean_object* v_res_5372_; 
v_res_5372_ = l_Lean_Fmt_fmtSepArrayWith(v_sep_5366_, v_f_5367_, v_formatterName_5368_, v_sepArray_5369_, v_a_5370_, v_a_5371_);
lean_dec_ref(v_a_5370_);
lean_dec_ref(v_sep_5366_);
return v_res_5372_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0(lean_object* v_f_5373_, lean_object* v_formatterName_5374_, lean_object* v_as_5375_, size_t v_sz_5376_, size_t v_i_5377_, lean_object* v_bs_5378_, lean_object* v___y_5379_, lean_object* v___y_5380_){
_start:
{
lean_object* v___x_5381_; 
v___x_5381_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5373_, v_formatterName_5374_, v_sz_5376_, v_i_5377_, v_bs_5378_, v___y_5379_, v___y_5380_);
return v___x_5381_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___boxed(lean_object* v_f_5382_, lean_object* v_formatterName_5383_, lean_object* v_as_5384_, lean_object* v_sz_5385_, lean_object* v_i_5386_, lean_object* v_bs_5387_, lean_object* v___y_5388_, lean_object* v___y_5389_){
_start:
{
size_t v_sz_boxed_5390_; size_t v_i_boxed_5391_; lean_object* v_res_5392_; 
v_sz_boxed_5390_ = lean_unbox_usize(v_sz_5385_);
lean_dec(v_sz_5385_);
v_i_boxed_5391_ = lean_unbox_usize(v_i_5386_);
lean_dec(v_i_5386_);
v_res_5392_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0(v_f_5382_, v_formatterName_5383_, v_as_5384_, v_sz_boxed_5390_, v_i_boxed_5391_, v_bs_5387_, v___y_5388_, v___y_5389_);
lean_dec_ref(v___y_5388_);
lean_dec_ref(v_as_5384_);
return v_res_5392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___redArg(lean_object* v_sepArray_5393_, lean_object* v_a_5394_, lean_object* v_a_5395_){
_start:
{
size_t v_sz_5396_; size_t v___x_5397_; lean_object* v___x_5398_; 
v_sz_5396_ = lean_array_size(v_sepArray_5393_);
v___x_5397_ = ((size_t)0ULL);
v___x_5398_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtInfixOperator_spec__1(v_sz_5396_, v___x_5397_, v_sepArray_5393_, v_a_5394_, v_a_5395_);
if (lean_ptr_tag(v___x_5398_) == 0)
{
lean_object* v_a_5399_; lean_object* v_a_5400_; lean_object* v___x_5402_; uint8_t v_isShared_5403_; uint8_t v_isSharedCheck_5407_; 
v_a_5399_ = lean_ctor_get(v___x_5398_, 0);
v_a_5400_ = lean_ctor_get(v___x_5398_, 1);
v_isSharedCheck_5407_ = !lean_is_exclusive(v___x_5398_);
if (v_isSharedCheck_5407_ == 0)
{
v___x_5402_ = v___x_5398_;
v_isShared_5403_ = v_isSharedCheck_5407_;
goto v_resetjp_5401_;
}
else
{
lean_inc(v_a_5400_);
lean_inc(v_a_5399_);
lean_dec(v___x_5398_);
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
v_reuseFailAlloc_5406_ = lean_alloc_ctor(0, 2, 0);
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
else
{
lean_object* v_a_5408_; lean_object* v_a_5409_; lean_object* v___x_5411_; uint8_t v_isShared_5412_; uint8_t v_isSharedCheck_5416_; 
v_a_5408_ = lean_ctor_get(v___x_5398_, 0);
v_a_5409_ = lean_ctor_get(v___x_5398_, 1);
v_isSharedCheck_5416_ = !lean_is_exclusive(v___x_5398_);
if (v_isSharedCheck_5416_ == 0)
{
v___x_5411_ = v___x_5398_;
v_isShared_5412_ = v_isSharedCheck_5416_;
goto v_resetjp_5410_;
}
else
{
lean_inc(v_a_5409_);
lean_inc(v_a_5408_);
lean_dec(v___x_5398_);
v___x_5411_ = lean_box(0);
v_isShared_5412_ = v_isSharedCheck_5416_;
goto v_resetjp_5410_;
}
v_resetjp_5410_:
{
lean_object* v___x_5414_; 
if (v_isShared_5412_ == 0)
{
v___x_5414_ = v___x_5411_;
goto v_reusejp_5413_;
}
else
{
lean_object* v_reuseFailAlloc_5415_; 
v_reuseFailAlloc_5415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5415_, 0, v_a_5408_);
lean_ctor_set(v_reuseFailAlloc_5415_, 1, v_a_5409_);
v___x_5414_ = v_reuseFailAlloc_5415_;
goto v_reusejp_5413_;
}
v_reusejp_5413_:
{
return v___x_5414_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___redArg___boxed(lean_object* v_sepArray_5417_, lean_object* v_a_5418_, lean_object* v_a_5419_){
_start:
{
lean_object* v_res_5420_; 
v_res_5420_ = l_Lean_Fmt_fmtTSepArray___redArg(v_sepArray_5417_, v_a_5418_, v_a_5419_);
lean_dec_ref(v_a_5418_);
return v_res_5420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray(lean_object* v_ks_5421_, lean_object* v_sep_5422_, lean_object* v_sepArray_5423_, lean_object* v_a_5424_, lean_object* v_a_5425_){
_start:
{
lean_object* v___x_5426_; 
v___x_5426_ = l_Lean_Fmt_fmtTSepArray___redArg(v_sepArray_5423_, v_a_5424_, v_a_5425_);
return v___x_5426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArray___boxed(lean_object* v_ks_5427_, lean_object* v_sep_5428_, lean_object* v_sepArray_5429_, lean_object* v_a_5430_, lean_object* v_a_5431_){
_start:
{
lean_object* v_res_5432_; 
v_res_5432_ = l_Lean_Fmt_fmtTSepArray(v_ks_5427_, v_sep_5428_, v_sepArray_5429_, v_a_5430_, v_a_5431_);
lean_dec_ref(v_a_5430_);
lean_dec_ref(v_sep_5428_);
lean_dec(v_ks_5427_);
return v_res_5432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg(lean_object* v_f_5433_, lean_object* v_formatterName_5434_, lean_object* v_sepArray_5435_, lean_object* v_a_5436_, lean_object* v_a_5437_){
_start:
{
size_t v_sz_5438_; size_t v___x_5439_; lean_object* v___x_5440_; 
v_sz_5438_ = lean_array_size(v_sepArray_5435_);
v___x_5439_ = ((size_t)0ULL);
v___x_5440_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Fmt_fmtSepArrayWith_spec__0___redArg(v_f_5433_, v_formatterName_5434_, v_sz_5438_, v___x_5439_, v_sepArray_5435_, v_a_5436_, v_a_5437_);
if (lean_ptr_tag(v___x_5440_) == 0)
{
lean_object* v_a_5441_; lean_object* v_a_5442_; lean_object* v___x_5444_; uint8_t v_isShared_5445_; uint8_t v_isSharedCheck_5449_; 
v_a_5441_ = lean_ctor_get(v___x_5440_, 0);
v_a_5442_ = lean_ctor_get(v___x_5440_, 1);
v_isSharedCheck_5449_ = !lean_is_exclusive(v___x_5440_);
if (v_isSharedCheck_5449_ == 0)
{
v___x_5444_ = v___x_5440_;
v_isShared_5445_ = v_isSharedCheck_5449_;
goto v_resetjp_5443_;
}
else
{
lean_inc(v_a_5442_);
lean_inc(v_a_5441_);
lean_dec(v___x_5440_);
v___x_5444_ = lean_box(0);
v_isShared_5445_ = v_isSharedCheck_5449_;
goto v_resetjp_5443_;
}
v_resetjp_5443_:
{
lean_object* v___x_5447_; 
if (v_isShared_5445_ == 0)
{
v___x_5447_ = v___x_5444_;
goto v_reusejp_5446_;
}
else
{
lean_object* v_reuseFailAlloc_5448_; 
v_reuseFailAlloc_5448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5448_, 0, v_a_5441_);
lean_ctor_set(v_reuseFailAlloc_5448_, 1, v_a_5442_);
v___x_5447_ = v_reuseFailAlloc_5448_;
goto v_reusejp_5446_;
}
v_reusejp_5446_:
{
return v___x_5447_;
}
}
}
else
{
lean_object* v_a_5450_; lean_object* v_a_5451_; lean_object* v___x_5453_; uint8_t v_isShared_5454_; uint8_t v_isSharedCheck_5458_; 
v_a_5450_ = lean_ctor_get(v___x_5440_, 0);
v_a_5451_ = lean_ctor_get(v___x_5440_, 1);
v_isSharedCheck_5458_ = !lean_is_exclusive(v___x_5440_);
if (v_isSharedCheck_5458_ == 0)
{
v___x_5453_ = v___x_5440_;
v_isShared_5454_ = v_isSharedCheck_5458_;
goto v_resetjp_5452_;
}
else
{
lean_inc(v_a_5451_);
lean_inc(v_a_5450_);
lean_dec(v___x_5440_);
v___x_5453_ = lean_box(0);
v_isShared_5454_ = v_isSharedCheck_5458_;
goto v_resetjp_5452_;
}
v_resetjp_5452_:
{
lean_object* v___x_5456_; 
if (v_isShared_5454_ == 0)
{
v___x_5456_ = v___x_5453_;
goto v_reusejp_5455_;
}
else
{
lean_object* v_reuseFailAlloc_5457_; 
v_reuseFailAlloc_5457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5457_, 0, v_a_5450_);
lean_ctor_set(v_reuseFailAlloc_5457_, 1, v_a_5451_);
v___x_5456_ = v_reuseFailAlloc_5457_;
goto v_reusejp_5455_;
}
v_reusejp_5455_:
{
return v___x_5456_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___redArg___boxed(lean_object* v_f_5459_, lean_object* v_formatterName_5460_, lean_object* v_sepArray_5461_, lean_object* v_a_5462_, lean_object* v_a_5463_){
_start:
{
lean_object* v_res_5464_; 
v_res_5464_ = l_Lean_Fmt_fmtTSepArrayWith___redArg(v_f_5459_, v_formatterName_5460_, v_sepArray_5461_, v_a_5462_, v_a_5463_);
lean_dec_ref(v_a_5462_);
return v_res_5464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith(lean_object* v_ks_5465_, lean_object* v_sep_5466_, lean_object* v_f_5467_, lean_object* v_formatterName_5468_, lean_object* v_sepArray_5469_, lean_object* v_a_5470_, lean_object* v_a_5471_){
_start:
{
lean_object* v___x_5472_; 
v___x_5472_ = l_Lean_Fmt_fmtTSepArrayWith___redArg(v_f_5467_, v_formatterName_5468_, v_sepArray_5469_, v_a_5470_, v_a_5471_);
return v___x_5472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWith___boxed(lean_object* v_ks_5473_, lean_object* v_sep_5474_, lean_object* v_f_5475_, lean_object* v_formatterName_5476_, lean_object* v_sepArray_5477_, lean_object* v_a_5478_, lean_object* v_a_5479_){
_start:
{
lean_object* v_res_5480_; 
v_res_5480_ = l_Lean_Fmt_fmtTSepArrayWith(v_ks_5473_, v_sep_5474_, v_f_5475_, v_formatterName_5476_, v_sepArray_5477_, v_a_5478_, v_a_5479_);
lean_dec_ref(v_a_5478_);
lean_dec_ref(v_sep_5474_);
lean_dec(v_ks_5473_);
return v_res_5480_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(uint8_t v___x_5481_, lean_object* v___x_5482_, lean_object* v___x_5483_, lean_object* v___x_5484_, lean_object* v_a_5485_, lean_object* v_b_5486_){
_start:
{
lean_object* v___x_5487_; uint8_t v_decide_5488_; 
v___x_5487_ = lean_nat_sub(v___x_5482_, v___x_5483_);
v_decide_5488_ = lean_nat_dec_eq(v_a_5485_, v___x_5487_);
lean_dec(v___x_5487_);
if (v_decide_5488_ == 0)
{
uint32_t v___x_5489_; lean_object* v___x_5490_; uint32_t v___x_5491_; uint8_t v___x_5492_; 
v___x_5489_ = 10;
v___x_5490_ = lean_nat_add(v___x_5483_, v_a_5485_);
v___x_5491_ = lean_string_utf8_get_fast(v___x_5484_, v___x_5490_);
v___x_5492_ = lean_uint32_dec_eq(v___x_5491_, v___x_5489_);
if (v___x_5492_ == 0)
{
lean_object* v___x_5493_; lean_object* v___x_5494_; 
lean_dec(v_a_5485_);
v___x_5493_ = lean_string_utf8_next_fast(v___x_5484_, v___x_5490_);
lean_dec(v___x_5490_);
v___x_5494_ = lean_nat_sub(v___x_5493_, v___x_5483_);
v_a_5485_ = v___x_5494_;
goto _start;
}
else
{
lean_object* v___x_5496_; lean_object* v___x_5497_; lean_object* v___x_5498_; 
v___x_5496_ = lean_string_utf8_next_fast(v___x_5484_, v___x_5490_);
v___x_5497_ = lean_nat_sub(v___x_5496_, v___x_5490_);
lean_dec(v___x_5490_);
v___x_5498_ = lean_nat_add(v_a_5485_, v___x_5497_);
lean_dec(v___x_5497_);
lean_dec(v_a_5485_);
if (v___x_5481_ == 0)
{
v_a_5485_ = v___x_5498_;
goto _start;
}
else
{
lean_object* v___x_5500_; lean_object* v___x_5501_; 
v___x_5500_ = lean_unsigned_to_nat(1u);
v___x_5501_ = lean_nat_add(v_b_5486_, v___x_5500_);
lean_dec(v_b_5486_);
v_a_5485_ = v___x_5498_;
v_b_5486_ = v___x_5501_;
goto _start;
}
}
}
else
{
lean_dec(v_a_5485_);
return v_b_5486_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg___boxed(lean_object* v___x_5503_, lean_object* v___x_5504_, lean_object* v___x_5505_, lean_object* v___x_5506_, lean_object* v_a_5507_, lean_object* v_b_5508_){
_start:
{
uint8_t v___x_1498__boxed_5509_; lean_object* v_res_5510_; 
v___x_1498__boxed_5509_ = lean_unbox(v___x_5503_);
v_res_5510_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_1498__boxed_5509_, v___x_5504_, v___x_5505_, v___x_5506_, v_a_5507_, v_b_5508_);
lean_dec_ref(v___x_5506_);
lean_dec(v___x_5505_);
lean_dec(v___x_5504_);
return v_res_5510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0(lean_object* v_maxNewlines_5513_, lean_object* v_minNewlines_5514_, lean_object* v_leadingTk_5515_, lean_object* v_leading_5516_, lean_object* v___y_5517_, lean_object* v___y_5518_){
_start:
{
lean_object* v___y_5526_; lean_object* v___y_5537_; lean_object* v_str_5539_; lean_object* v_startPos_5540_; lean_object* v_stopPos_5541_; uint8_t v___x_5542_; 
v_str_5539_ = lean_ctor_get(v_leading_5516_, 0);
v_startPos_5540_ = lean_ctor_get(v_leading_5516_, 1);
v_stopPos_5541_ = lean_ctor_get(v_leading_5516_, 2);
v___x_5542_ = lean_string_is_valid_pos(v_str_5539_, v_startPos_5540_);
if (v___x_5542_ == 0)
{
lean_dec(v_minNewlines_5514_);
lean_dec(v_maxNewlines_5513_);
goto v___jp_5519_;
}
else
{
uint8_t v___x_5543_; 
v___x_5543_ = lean_string_is_valid_pos(v_str_5539_, v_stopPos_5541_);
if (v___x_5543_ == 0)
{
lean_dec(v_minNewlines_5514_);
lean_dec(v_maxNewlines_5513_);
goto v___jp_5519_;
}
else
{
uint8_t v___x_5544_; 
v___x_5544_ = lean_nat_dec_le(v_startPos_5540_, v_stopPos_5541_);
if (v___x_5544_ == 0)
{
lean_dec(v_minNewlines_5514_);
lean_dec(v_maxNewlines_5513_);
goto v___jp_5519_;
}
else
{
lean_object* v_searcher_5545_; lean_object* v_numNewlines_5546_; uint8_t v___x_5547_; 
lean_dec(v_leadingTk_5515_);
v_searcher_5545_ = lean_unsigned_to_nat(0u);
v_numNewlines_5546_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5544_, v_stopPos_5541_, v_startPos_5540_, v_str_5539_, v_searcher_5545_, v_searcher_5545_);
v___x_5547_ = lean_nat_dec_le(v_numNewlines_5546_, v_minNewlines_5514_);
if (v___x_5547_ == 0)
{
lean_dec(v_minNewlines_5514_);
v___y_5537_ = v_numNewlines_5546_;
goto v___jp_5536_;
}
else
{
lean_dec(v_numNewlines_5546_);
v___y_5537_ = v_minNewlines_5514_;
goto v___jp_5536_;
}
}
}
}
v___jp_5519_:
{
lean_object* v___x_5520_; lean_object* v___x_5521_; lean_object* v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5524_; 
v___x_5520_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_5521_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_5522_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5522_, 0, v_leadingTk_5515_);
lean_ctor_set(v___x_5522_, 1, v___x_5520_);
lean_ctor_set(v___x_5522_, 2, v___x_5521_);
v___x_5523_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5523_, 0, v___x_5522_);
v___x_5524_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5524_, 0, v___x_5523_);
lean_ctor_set(v___x_5524_, 1, v___y_5518_);
return v___x_5524_;
}
v___jp_5525_:
{
lean_object* v___x_5527_; lean_object* v_nls_5528_; lean_object* v___x_5529_; lean_object* v___x_5530_; lean_object* v___x_5531_; lean_object* v___x_5532_; lean_object* v___x_5533_; lean_object* v___x_5534_; lean_object* v___x_5535_; 
v___x_5527_ = l_Lean_Fmt_TaggedDoc_hardNl;
v_nls_5528_ = lean_mk_array(v___y_5526_, v___x_5527_);
v___x_5529_ = l_Lean_Fmt_TaggedDoc_join(v_nls_5528_);
v___x_5530_ = lean_box(0);
v___x_5531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5531_, 0, v___x_5529_);
lean_ctor_set(v___x_5531_, 1, v___x_5530_);
v___x_5532_ = lean_unsigned_to_nat(1u);
v___x_5533_ = lean_mk_empty_array_with_capacity(v___x_5532_);
v___x_5534_ = lean_array_push(v___x_5533_, v___x_5531_);
v___x_5535_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5535_, 0, v___x_5534_);
lean_ctor_set(v___x_5535_, 1, v___y_5518_);
return v___x_5535_;
}
v___jp_5536_:
{
uint8_t v___x_5538_; 
v___x_5538_ = lean_nat_dec_le(v___y_5537_, v_maxNewlines_5513_);
if (v___x_5538_ == 0)
{
lean_dec(v___y_5537_);
v___y_5526_ = v_maxNewlines_5513_;
goto v___jp_5525_;
}
else
{
lean_dec(v_maxNewlines_5513_);
v___y_5526_ = v___y_5537_;
goto v___jp_5525_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___boxed(lean_object* v_maxNewlines_5548_, lean_object* v_minNewlines_5549_, lean_object* v_leadingTk_5550_, lean_object* v_leading_5551_, lean_object* v___y_5552_, lean_object* v___y_5553_){
_start:
{
lean_object* v_res_5554_; 
v_res_5554_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0(v_maxNewlines_5548_, v_minNewlines_5549_, v_leadingTk_5550_, v_leading_5551_, v___y_5552_, v___y_5553_);
lean_dec_ref(v___y_5552_);
lean_dec_ref(v_leading_5551_);
return v_res_5554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines(lean_object* v_stx_5555_, lean_object* v_minNewlines_5556_, lean_object* v_maxNewlines_5557_, lean_object* v_a_5558_, lean_object* v_a_5559_){
_start:
{
lean_object* v___f_5560_; lean_object* v___x_5561_; 
v___f_5560_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___boxed), 6, 2);
lean_closure_set(v___f_5560_, 0, v_maxNewlines_5557_);
lean_closure_set(v___f_5560_, 1, v_minNewlines_5556_);
v___x_5561_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_5555_, v___f_5560_, v_a_5558_, v_a_5559_);
return v___x_5561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlines___boxed(lean_object* v_stx_5562_, lean_object* v_minNewlines_5563_, lean_object* v_maxNewlines_5564_, lean_object* v_a_5565_, lean_object* v_a_5566_){
_start:
{
lean_object* v_res_5567_; 
v_res_5567_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlines(v_stx_5562_, v_minNewlines_5563_, v_maxNewlines_5564_, v_a_5565_, v_a_5566_);
lean_dec_ref(v_a_5565_);
return v_res_5567_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0(uint8_t v___x_5568_, lean_object* v___x_5569_, lean_object* v___x_5570_, lean_object* v___x_5571_, lean_object* v___x_5572_, lean_object* v_inst_5573_, lean_object* v_R_5574_, lean_object* v_a_5575_, lean_object* v_b_5576_, lean_object* v_c_5577_){
_start:
{
lean_object* v___x_5578_; 
v___x_5578_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5568_, v___x_5569_, v___x_5570_, v___x_5572_, v_a_5575_, v_b_5576_);
return v___x_5578_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___boxed(lean_object* v___x_5579_, lean_object* v___x_5580_, lean_object* v___x_5581_, lean_object* v___x_5582_, lean_object* v___x_5583_, lean_object* v_inst_5584_, lean_object* v_R_5585_, lean_object* v_a_5586_, lean_object* v_b_5587_, lean_object* v_c_5588_){
_start:
{
uint8_t v___x_1607__boxed_5589_; lean_object* v_res_5590_; 
v___x_1607__boxed_5589_ = lean_unbox(v___x_5579_);
v_res_5590_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0(v___x_1607__boxed_5589_, v___x_5580_, v___x_5581_, v___x_5582_, v___x_5583_, v_inst_5584_, v_R_5585_, v_a_5586_, v_b_5587_, v_c_5588_);
lean_dec_ref(v___x_5583_);
lean_dec_ref(v___x_5582_);
lean_dec(v___x_5581_);
lean_dec(v___x_5580_);
return v_res_5590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0(lean_object* v_maxNewlines_5591_, lean_object* v_minNewlines_5592_, lean_object* v_trailingTk_5593_, lean_object* v_trailing_5594_, lean_object* v___y_5595_, lean_object* v___y_5596_){
_start:
{
lean_object* v___y_5604_; lean_object* v___y_5615_; lean_object* v_str_5617_; lean_object* v_startPos_5618_; lean_object* v_stopPos_5619_; uint8_t v___x_5620_; 
v_str_5617_ = lean_ctor_get(v_trailing_5594_, 0);
v_startPos_5618_ = lean_ctor_get(v_trailing_5594_, 1);
v_stopPos_5619_ = lean_ctor_get(v_trailing_5594_, 2);
v___x_5620_ = lean_string_is_valid_pos(v_str_5617_, v_startPos_5618_);
if (v___x_5620_ == 0)
{
lean_dec(v_minNewlines_5592_);
lean_dec(v_maxNewlines_5591_);
goto v___jp_5597_;
}
else
{
uint8_t v___x_5621_; 
v___x_5621_ = lean_string_is_valid_pos(v_str_5617_, v_stopPos_5619_);
if (v___x_5621_ == 0)
{
lean_dec(v_minNewlines_5592_);
lean_dec(v_maxNewlines_5591_);
goto v___jp_5597_;
}
else
{
uint8_t v___x_5622_; 
v___x_5622_ = lean_nat_dec_le(v_startPos_5618_, v_stopPos_5619_);
if (v___x_5622_ == 0)
{
lean_dec(v_minNewlines_5592_);
lean_dec(v_maxNewlines_5591_);
goto v___jp_5597_;
}
else
{
lean_object* v_searcher_5623_; lean_object* v_numNewlines_5624_; uint8_t v___x_5625_; 
lean_dec(v_trailingTk_5593_);
v_searcher_5623_ = lean_unsigned_to_nat(0u);
v_numNewlines_5624_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtLeadingWithRetainedNewlines_spec__0___redArg(v___x_5622_, v_stopPos_5619_, v_startPos_5618_, v_str_5617_, v_searcher_5623_, v_searcher_5623_);
v___x_5625_ = lean_nat_dec_le(v_numNewlines_5624_, v_minNewlines_5592_);
if (v___x_5625_ == 0)
{
lean_dec(v_minNewlines_5592_);
v___y_5615_ = v_numNewlines_5624_;
goto v___jp_5614_;
}
else
{
lean_dec(v_numNewlines_5624_);
v___y_5615_ = v_minNewlines_5592_;
goto v___jp_5614_;
}
}
}
}
v___jp_5597_:
{
lean_object* v___x_5598_; lean_object* v___x_5599_; lean_object* v___x_5600_; lean_object* v___x_5601_; lean_object* v___x_5602_; 
v___x_5598_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_5599_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_5600_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5600_, 0, v_trailingTk_5593_);
lean_ctor_set(v___x_5600_, 1, v___x_5598_);
lean_ctor_set(v___x_5600_, 2, v___x_5599_);
v___x_5601_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_5601_, 0, v___x_5600_);
v___x_5602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_5602_, 0, v___x_5601_);
lean_ctor_set(v___x_5602_, 1, v___y_5596_);
return v___x_5602_;
}
v___jp_5603_:
{
lean_object* v___x_5605_; lean_object* v_nls_5606_; lean_object* v___x_5607_; lean_object* v___x_5608_; lean_object* v___x_5609_; lean_object* v___x_5610_; lean_object* v___x_5611_; lean_object* v___x_5612_; lean_object* v___x_5613_; 
v___x_5605_ = l_Lean_Fmt_TaggedDoc_hardNl;
v_nls_5606_ = lean_mk_array(v___y_5604_, v___x_5605_);
v___x_5607_ = l_Lean_Fmt_TaggedDoc_join(v_nls_5606_);
v___x_5608_ = lean_box(0);
v___x_5609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5609_, 0, v___x_5607_);
lean_ctor_set(v___x_5609_, 1, v___x_5608_);
v___x_5610_ = lean_unsigned_to_nat(1u);
v___x_5611_ = lean_mk_empty_array_with_capacity(v___x_5610_);
v___x_5612_ = lean_array_push(v___x_5611_, v___x_5609_);
v___x_5613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5613_, 0, v___x_5612_);
lean_ctor_set(v___x_5613_, 1, v___y_5596_);
return v___x_5613_;
}
v___jp_5614_:
{
uint8_t v___x_5616_; 
v___x_5616_ = lean_nat_dec_le(v___y_5615_, v_maxNewlines_5591_);
if (v___x_5616_ == 0)
{
lean_dec(v___y_5615_);
v___y_5604_ = v_maxNewlines_5591_;
goto v___jp_5603_;
}
else
{
lean_dec(v_maxNewlines_5591_);
v___y_5604_ = v___y_5615_;
goto v___jp_5603_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0___boxed(lean_object* v_maxNewlines_5626_, lean_object* v_minNewlines_5627_, lean_object* v_trailingTk_5628_, lean_object* v_trailing_5629_, lean_object* v___y_5630_, lean_object* v___y_5631_){
_start:
{
lean_object* v_res_5632_; 
v_res_5632_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0(v_maxNewlines_5626_, v_minNewlines_5627_, v_trailingTk_5628_, v_trailing_5629_, v___y_5630_, v___y_5631_);
lean_dec_ref(v___y_5630_);
lean_dec_ref(v_trailing_5629_);
return v_res_5632_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines(lean_object* v_stx_5633_, lean_object* v_minNewlines_5634_, lean_object* v_maxNewlines_5635_, lean_object* v_a_5636_, lean_object* v_a_5637_){
_start:
{
lean_object* v___f_5638_; lean_object* v___x_5639_; 
v___f_5638_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTrailingWithRetainedNewlines___lam__0___boxed), 6, 2);
lean_closure_set(v___f_5638_, 0, v_maxNewlines_5635_);
lean_closure_set(v___f_5638_, 1, v_minNewlines_5634_);
v___x_5639_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_5633_, v___f_5638_, v_a_5636_, v_a_5637_);
return v___x_5639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlines___boxed(lean_object* v_stx_5640_, lean_object* v_minNewlines_5641_, lean_object* v_maxNewlines_5642_, lean_object* v_a_5643_, lean_object* v_a_5644_){
_start:
{
lean_object* v_res_5645_; 
v_res_5645_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines(v_stx_5640_, v_minNewlines_5641_, v_maxNewlines_5642_, v_a_5643_, v_a_5644_);
lean_dec_ref(v_a_5643_);
return v_res_5645_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(lean_object* v_b_5646_, lean_object* v_a_5647_, lean_object* v_trailingDoc_5648_, lean_object* v___y_5649_, lean_object* v___y_5650_){
_start:
{
lean_object* v___y_5652_; uint8_t v___x_5656_; 
v___x_5656_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_5647_);
if (v___x_5656_ == 0)
{
uint8_t v___x_5657_; 
v___x_5657_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_trailingDoc_5648_);
if (v___x_5657_ == 0)
{
lean_object* v_doc_5658_; lean_object* v_doc_5659_; uint8_t v___x_5660_; 
v_doc_5658_ = lean_ctor_get(v_a_5647_, 0);
lean_inc(v_doc_5658_);
lean_dec_ref(v_a_5647_);
v_doc_5659_ = lean_ctor_get(v_trailingDoc_5648_, 0);
lean_inc(v_doc_5659_);
lean_dec_ref(v_trailingDoc_5648_);
v___x_5660_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_5658_);
if (v___x_5660_ == 0)
{
uint8_t v___x_5661_; 
v___x_5661_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_5659_);
if (v___x_5661_ == 0)
{
lean_object* v___x_5662_; lean_object* v___x_5663_; 
v___x_5662_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_5658_, v_doc_5659_);
v___x_5663_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_5662_);
v___y_5652_ = v___x_5663_;
goto v___jp_5651_;
}
else
{
lean_object* v___x_5664_; 
lean_dec(v_doc_5659_);
v___x_5664_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_5658_);
v___y_5652_ = v___x_5664_;
goto v___jp_5651_;
}
}
else
{
lean_object* v___x_5665_; 
lean_dec(v_doc_5658_);
v___x_5665_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_5659_);
v___y_5652_ = v___x_5665_;
goto v___jp_5651_;
}
}
else
{
lean_dec_ref(v_trailingDoc_5648_);
v___y_5652_ = v_a_5647_;
goto v___jp_5651_;
}
}
else
{
lean_dec_ref(v_a_5647_);
v___y_5652_ = v_trailingDoc_5648_;
goto v___jp_5651_;
}
v___jp_5651_:
{
lean_object* v___x_5653_; lean_object* v___x_5654_; lean_object* v___x_5655_; 
v___x_5653_ = lean_array_push(v_b_5646_, v___y_5652_);
v___x_5654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5654_, 0, v___x_5653_);
v___x_5655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5655_, 0, v___x_5654_);
lean_ctor_set(v___x_5655_, 1, v___y_5650_);
return v___x_5655_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0___boxed(lean_object* v_b_5666_, lean_object* v_a_5667_, lean_object* v_trailingDoc_5668_, lean_object* v___y_5669_, lean_object* v___y_5670_){
_start:
{
lean_object* v_res_5671_; 
v_res_5671_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5666_, v_a_5667_, v_trailingDoc_5668_, v___y_5669_, v___y_5670_);
lean_dec_ref(v___y_5669_);
return v_res_5671_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(lean_object* v_upperBound_5672_, lean_object* v_stxs_5673_, lean_object* v___x_5674_, lean_object* v_a_5675_, lean_object* v_b_5676_, lean_object* v___y_5677_, lean_object* v___y_5678_){
_start:
{
uint8_t v___x_5679_; 
v___x_5679_ = lean_nat_dec_lt(v_a_5675_, v_upperBound_5672_);
if (v___x_5679_ == 0)
{
lean_object* v___x_5680_; 
lean_dec(v_a_5675_);
v___x_5680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5680_, 0, v_b_5676_);
lean_ctor_set(v___x_5680_, 1, v___y_5678_);
return v___x_5680_;
}
else
{
lean_object* v___x_5681_; lean_object* v___x_5682_; 
v___x_5681_ = lean_array_fget_borrowed(v_stxs_5673_, v_a_5675_);
lean_inc(v___x_5681_);
v___x_5682_ = l_Lean_Fmt_fmt(v___x_5681_, v___y_5677_, v___y_5678_);
if (lean_ptr_tag(v___x_5682_) == 0)
{
lean_object* v_a_5683_; lean_object* v_a_5684_; lean_object* v___x_5685_; lean_object* v___y_5687_; lean_object* v___x_5712_; uint8_t v___x_5713_; 
v_a_5683_ = lean_ctor_get(v___x_5682_, 0);
lean_inc(v_a_5683_);
v_a_5684_ = lean_ctor_get(v___x_5682_, 1);
lean_inc(v_a_5684_);
lean_dec_ref_known(v___x_5682_, 2);
v___x_5685_ = lean_unsigned_to_nat(1u);
v___x_5712_ = lean_nat_sub(v___x_5674_, v___x_5685_);
v___x_5713_ = lean_nat_dec_lt(v_a_5675_, v___x_5712_);
lean_dec(v___x_5712_);
if (v___x_5713_ == 0)
{
lean_object* v___x_5714_; lean_object* v___x_5715_; 
v___x_5714_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_5715_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5676_, v_a_5683_, v___x_5714_, v___y_5677_, v_a_5684_);
v___y_5687_ = v___x_5715_;
goto v___jp_5686_;
}
else
{
lean_object* v___x_5716_; lean_object* v___x_5717_; 
v___x_5716_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_5681_);
v___x_5717_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlines(v___x_5681_, v___x_5685_, v___x_5716_, v___y_5677_, v_a_5684_);
if (lean_ptr_tag(v___x_5717_) == 0)
{
lean_object* v_a_5718_; lean_object* v_a_5719_; lean_object* v___x_5720_; 
v_a_5718_ = lean_ctor_get(v___x_5717_, 0);
lean_inc(v_a_5718_);
v_a_5719_ = lean_ctor_get(v___x_5717_, 1);
lean_inc(v_a_5719_);
lean_dec_ref_known(v___x_5717_, 2);
v___x_5720_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_5676_, v_a_5683_, v_a_5718_, v___y_5677_, v_a_5719_);
v___y_5687_ = v___x_5720_;
goto v___jp_5686_;
}
else
{
lean_object* v_a_5721_; lean_object* v_a_5722_; lean_object* v___x_5724_; uint8_t v_isShared_5725_; uint8_t v_isSharedCheck_5729_; 
lean_dec(v_a_5683_);
lean_dec_ref(v_b_5676_);
lean_dec(v_a_5675_);
v_a_5721_ = lean_ctor_get(v___x_5717_, 0);
v_a_5722_ = lean_ctor_get(v___x_5717_, 1);
v_isSharedCheck_5729_ = !lean_is_exclusive(v___x_5717_);
if (v_isSharedCheck_5729_ == 0)
{
v___x_5724_ = v___x_5717_;
v_isShared_5725_ = v_isSharedCheck_5729_;
goto v_resetjp_5723_;
}
else
{
lean_inc(v_a_5722_);
lean_inc(v_a_5721_);
lean_dec(v___x_5717_);
v___x_5724_ = lean_box(0);
v_isShared_5725_ = v_isSharedCheck_5729_;
goto v_resetjp_5723_;
}
v_resetjp_5723_:
{
lean_object* v___x_5727_; 
if (v_isShared_5725_ == 0)
{
v___x_5727_ = v___x_5724_;
goto v_reusejp_5726_;
}
else
{
lean_object* v_reuseFailAlloc_5728_; 
v_reuseFailAlloc_5728_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5728_, 0, v_a_5721_);
lean_ctor_set(v_reuseFailAlloc_5728_, 1, v_a_5722_);
v___x_5727_ = v_reuseFailAlloc_5728_;
goto v_reusejp_5726_;
}
v_reusejp_5726_:
{
return v___x_5727_;
}
}
}
}
v___jp_5686_:
{
if (lean_ptr_tag(v___y_5687_) == 0)
{
lean_object* v_a_5688_; 
v_a_5688_ = lean_ctor_get(v___y_5687_, 0);
lean_inc(v_a_5688_);
if (lean_obj_tag(v_a_5688_) == 0)
{
lean_object* v_a_5689_; lean_object* v___x_5691_; uint8_t v_isShared_5692_; uint8_t v_isSharedCheck_5697_; 
lean_dec(v_a_5675_);
v_a_5689_ = lean_ctor_get(v___y_5687_, 1);
v_isSharedCheck_5697_ = !lean_is_exclusive(v___y_5687_);
if (v_isSharedCheck_5697_ == 0)
{
lean_object* v_unused_5698_; 
v_unused_5698_ = lean_ctor_get(v___y_5687_, 0);
lean_dec(v_unused_5698_);
v___x_5691_ = v___y_5687_;
v_isShared_5692_ = v_isSharedCheck_5697_;
goto v_resetjp_5690_;
}
else
{
lean_inc(v_a_5689_);
lean_dec(v___y_5687_);
v___x_5691_ = lean_box(0);
v_isShared_5692_ = v_isSharedCheck_5697_;
goto v_resetjp_5690_;
}
v_resetjp_5690_:
{
lean_object* v_a_5693_; lean_object* v___x_5695_; 
v_a_5693_ = lean_ctor_get(v_a_5688_, 0);
lean_inc(v_a_5693_);
lean_dec_ref_known(v_a_5688_, 1);
if (v_isShared_5692_ == 0)
{
lean_ctor_set(v___x_5691_, 0, v_a_5693_);
v___x_5695_ = v___x_5691_;
goto v_reusejp_5694_;
}
else
{
lean_object* v_reuseFailAlloc_5696_; 
v_reuseFailAlloc_5696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5696_, 0, v_a_5693_);
lean_ctor_set(v_reuseFailAlloc_5696_, 1, v_a_5689_);
v___x_5695_ = v_reuseFailAlloc_5696_;
goto v_reusejp_5694_;
}
v_reusejp_5694_:
{
return v___x_5695_;
}
}
}
else
{
lean_object* v_a_5699_; lean_object* v_a_5700_; lean_object* v___x_5701_; 
v_a_5699_ = lean_ctor_get(v___y_5687_, 1);
lean_inc(v_a_5699_);
lean_dec_ref_known(v___y_5687_, 2);
v_a_5700_ = lean_ctor_get(v_a_5688_, 0);
lean_inc(v_a_5700_);
lean_dec_ref_known(v_a_5688_, 1);
v___x_5701_ = lean_nat_add(v_a_5675_, v___x_5685_);
lean_dec(v_a_5675_);
v_a_5675_ = v___x_5701_;
v_b_5676_ = v_a_5700_;
v___y_5678_ = v_a_5699_;
goto _start;
}
}
else
{
lean_object* v_a_5703_; lean_object* v_a_5704_; lean_object* v___x_5706_; uint8_t v_isShared_5707_; uint8_t v_isSharedCheck_5711_; 
lean_dec(v_a_5675_);
v_a_5703_ = lean_ctor_get(v___y_5687_, 0);
v_a_5704_ = lean_ctor_get(v___y_5687_, 1);
v_isSharedCheck_5711_ = !lean_is_exclusive(v___y_5687_);
if (v_isSharedCheck_5711_ == 0)
{
v___x_5706_ = v___y_5687_;
v_isShared_5707_ = v_isSharedCheck_5711_;
goto v_resetjp_5705_;
}
else
{
lean_inc(v_a_5704_);
lean_inc(v_a_5703_);
lean_dec(v___y_5687_);
v___x_5706_ = lean_box(0);
v_isShared_5707_ = v_isSharedCheck_5711_;
goto v_resetjp_5705_;
}
v_resetjp_5705_:
{
lean_object* v___x_5709_; 
if (v_isShared_5707_ == 0)
{
v___x_5709_ = v___x_5706_;
goto v_reusejp_5708_;
}
else
{
lean_object* v_reuseFailAlloc_5710_; 
v_reuseFailAlloc_5710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5710_, 0, v_a_5703_);
lean_ctor_set(v_reuseFailAlloc_5710_, 1, v_a_5704_);
v___x_5709_ = v_reuseFailAlloc_5710_;
goto v_reusejp_5708_;
}
v_reusejp_5708_:
{
return v___x_5709_;
}
}
}
}
}
else
{
lean_object* v_a_5730_; lean_object* v_a_5731_; lean_object* v___x_5733_; uint8_t v_isShared_5734_; uint8_t v_isSharedCheck_5738_; 
lean_dec_ref(v_b_5676_);
lean_dec(v_a_5675_);
v_a_5730_ = lean_ctor_get(v___x_5682_, 0);
v_a_5731_ = lean_ctor_get(v___x_5682_, 1);
v_isSharedCheck_5738_ = !lean_is_exclusive(v___x_5682_);
if (v_isSharedCheck_5738_ == 0)
{
v___x_5733_ = v___x_5682_;
v_isShared_5734_ = v_isSharedCheck_5738_;
goto v_resetjp_5732_;
}
else
{
lean_inc(v_a_5731_);
lean_inc(v_a_5730_);
lean_dec(v___x_5682_);
v___x_5733_ = lean_box(0);
v_isShared_5734_ = v_isSharedCheck_5738_;
goto v_resetjp_5732_;
}
v_resetjp_5732_:
{
lean_object* v___x_5736_; 
if (v_isShared_5734_ == 0)
{
v___x_5736_ = v___x_5733_;
goto v_reusejp_5735_;
}
else
{
lean_object* v_reuseFailAlloc_5737_; 
v_reuseFailAlloc_5737_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5737_, 0, v_a_5730_);
lean_ctor_set(v_reuseFailAlloc_5737_, 1, v_a_5731_);
v___x_5736_ = v_reuseFailAlloc_5737_;
goto v_reusejp_5735_;
}
v_reusejp_5735_:
{
return v___x_5736_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___boxed(lean_object* v_upperBound_5739_, lean_object* v_stxs_5740_, lean_object* v___x_5741_, lean_object* v_a_5742_, lean_object* v_b_5743_, lean_object* v___y_5744_, lean_object* v___y_5745_){
_start:
{
lean_object* v_res_5746_; 
v_res_5746_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v_upperBound_5739_, v_stxs_5740_, v___x_5741_, v_a_5742_, v_b_5743_, v___y_5744_, v___y_5745_);
lean_dec_ref(v___y_5744_);
lean_dec(v___x_5741_);
lean_dec_ref(v_stxs_5740_);
lean_dec(v_upperBound_5739_);
return v_res_5746_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines(lean_object* v_stxs_5749_, lean_object* v_a_5750_, lean_object* v_a_5751_){
_start:
{
lean_object* v___x_5752_; lean_object* v___x_5753_; uint8_t v___x_5754_; 
v___x_5752_ = lean_array_get_size(v_stxs_5749_);
v___x_5753_ = lean_unsigned_to_nat(1u);
v___x_5754_ = lean_nat_dec_eq(v___x_5752_, v___x_5753_);
if (v___x_5754_ == 0)
{
lean_object* v___x_5755_; lean_object* v_acc_5756_; lean_object* v___x_5757_; 
v___x_5755_ = lean_unsigned_to_nat(0u);
v_acc_5756_ = ((lean_object*)(l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0));
v___x_5757_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v___x_5752_, v_stxs_5749_, v___x_5752_, v___x_5755_, v_acc_5756_, v_a_5750_, v_a_5751_);
if (lean_ptr_tag(v___x_5757_) == 0)
{
lean_object* v_a_5758_; lean_object* v_a_5759_; lean_object* v___x_5761_; uint8_t v_isShared_5762_; uint8_t v_isSharedCheck_5767_; 
v_a_5758_ = lean_ctor_get(v___x_5757_, 0);
v_a_5759_ = lean_ctor_get(v___x_5757_, 1);
v_isSharedCheck_5767_ = !lean_is_exclusive(v___x_5757_);
if (v_isSharedCheck_5767_ == 0)
{
v___x_5761_ = v___x_5757_;
v_isShared_5762_ = v_isSharedCheck_5767_;
goto v_resetjp_5760_;
}
else
{
lean_inc(v_a_5759_);
lean_inc(v_a_5758_);
lean_dec(v___x_5757_);
v___x_5761_ = lean_box(0);
v_isShared_5762_ = v_isSharedCheck_5767_;
goto v_resetjp_5760_;
}
v_resetjp_5760_:
{
lean_object* v___x_5763_; lean_object* v___x_5765_; 
v___x_5763_ = l_Lean_Fmt_TaggedDoc_join(v_a_5758_);
if (v_isShared_5762_ == 0)
{
lean_ctor_set(v___x_5761_, 0, v___x_5763_);
v___x_5765_ = v___x_5761_;
goto v_reusejp_5764_;
}
else
{
lean_object* v_reuseFailAlloc_5766_; 
v_reuseFailAlloc_5766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5766_, 0, v___x_5763_);
lean_ctor_set(v_reuseFailAlloc_5766_, 1, v_a_5759_);
v___x_5765_ = v_reuseFailAlloc_5766_;
goto v_reusejp_5764_;
}
v_reusejp_5764_:
{
return v___x_5765_;
}
}
}
else
{
lean_object* v_a_5768_; lean_object* v_a_5769_; lean_object* v___x_5771_; uint8_t v_isShared_5772_; uint8_t v_isSharedCheck_5776_; 
v_a_5768_ = lean_ctor_get(v___x_5757_, 0);
v_a_5769_ = lean_ctor_get(v___x_5757_, 1);
v_isSharedCheck_5776_ = !lean_is_exclusive(v___x_5757_);
if (v_isSharedCheck_5776_ == 0)
{
v___x_5771_ = v___x_5757_;
v_isShared_5772_ = v_isSharedCheck_5776_;
goto v_resetjp_5770_;
}
else
{
lean_inc(v_a_5769_);
lean_inc(v_a_5768_);
lean_dec(v___x_5757_);
v___x_5771_ = lean_box(0);
v_isShared_5772_ = v_isSharedCheck_5776_;
goto v_resetjp_5770_;
}
v_resetjp_5770_:
{
lean_object* v___x_5774_; 
if (v_isShared_5772_ == 0)
{
v___x_5774_ = v___x_5771_;
goto v_reusejp_5773_;
}
else
{
lean_object* v_reuseFailAlloc_5775_; 
v_reuseFailAlloc_5775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5775_, 0, v_a_5768_);
lean_ctor_set(v_reuseFailAlloc_5775_, 1, v_a_5769_);
v___x_5774_ = v_reuseFailAlloc_5775_;
goto v_reusejp_5773_;
}
v_reusejp_5773_:
{
return v___x_5774_;
}
}
}
}
else
{
lean_object* v___x_5777_; lean_object* v___x_5778_; lean_object* v___x_5779_; lean_object* v___x_5780_; 
v___x_5777_ = lean_box(0);
v___x_5778_ = lean_unsigned_to_nat(0u);
v___x_5779_ = lean_array_get_borrowed(v___x_5777_, v_stxs_5749_, v___x_5778_);
lean_inc(v___x_5779_);
v___x_5780_ = l_Lean_Fmt_fmt(v___x_5779_, v_a_5750_, v_a_5751_);
return v___x_5780_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___boxed(lean_object* v_stxs_5781_, lean_object* v_a_5782_, lean_object* v_a_5783_){
_start:
{
lean_object* v_res_5784_; 
v_res_5784_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines(v_stxs_5781_, v_a_5782_, v_a_5783_);
lean_dec_ref(v_a_5782_);
lean_dec_ref(v_stxs_5781_);
return v_res_5784_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0(lean_object* v_upperBound_5785_, lean_object* v_stxs_5786_, lean_object* v___x_5787_, lean_object* v_inst_5788_, lean_object* v_R_5789_, lean_object* v_a_5790_, lean_object* v_b_5791_, lean_object* v_c_5792_, lean_object* v___y_5793_, lean_object* v___y_5794_){
_start:
{
lean_object* v___x_5795_; 
v___x_5795_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg(v_upperBound_5785_, v_stxs_5786_, v___x_5787_, v_a_5790_, v_b_5791_, v___y_5793_, v___y_5794_);
return v___x_5795_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___boxed(lean_object* v_upperBound_5796_, lean_object* v_stxs_5797_, lean_object* v___x_5798_, lean_object* v_inst_5799_, lean_object* v_R_5800_, lean_object* v_a_5801_, lean_object* v_b_5802_, lean_object* v_c_5803_, lean_object* v___y_5804_, lean_object* v___y_5805_){
_start:
{
lean_object* v_res_5806_; 
v_res_5806_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0(v_upperBound_5796_, v_stxs_5797_, v___x_5798_, v_inst_5799_, v_R_5800_, v_a_5801_, v_b_5802_, v_c_5803_, v___y_5804_, v___y_5805_);
lean_dec_ref(v___y_5804_);
lean_dec(v___x_5798_);
lean_dec_ref(v_stxs_5797_);
lean_dec(v_upperBound_5796_);
return v_res_5806_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(lean_object* v_comments_5807_, lean_object* v_out_5808_, lean_object* v_a_5809_){
_start:
{
lean_object* v___x_5810_; uint8_t v___x_5811_; 
v___x_5810_ = lean_array_get_size(v_comments_5807_);
v___x_5811_ = lean_nat_dec_lt(v_a_5809_, v___x_5810_);
if (v___x_5811_ == 0)
{
return v_a_5809_;
}
else
{
lean_object* v___x_5812_; lean_object* v_originalWhitespaceRange_5813_; lean_object* v_stop_5814_; uint8_t v___x_5815_; 
v___x_5812_ = lean_array_fget_borrowed(v_comments_5807_, v_a_5809_);
v_originalWhitespaceRange_5813_ = lean_ctor_get(v___x_5812_, 1);
v_stop_5814_ = lean_ctor_get(v_originalWhitespaceRange_5813_, 1);
v___x_5815_ = lean_nat_dec_lt(v_out_5808_, v_stop_5814_);
if (v___x_5815_ == 0)
{
lean_object* v___x_5816_; lean_object* v___x_5817_; 
v___x_5816_ = lean_unsigned_to_nat(1u);
v___x_5817_ = lean_nat_add(v_a_5809_, v___x_5816_);
lean_dec(v_a_5809_);
v_a_5809_ = v___x_5817_;
goto _start;
}
else
{
return v_a_5809_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg___boxed(lean_object* v_comments_5819_, lean_object* v_out_5820_, lean_object* v_a_5821_){
_start:
{
lean_object* v_res_5822_; 
v_res_5822_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_5819_, v_out_5820_, v_a_5821_);
lean_dec(v_out_5820_);
lean_dec_ref(v_comments_5819_);
return v_res_5822_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_5823_, lean_object* v_x_5824_){
_start:
{
if (!lean_is_scalar(v_x_5824_))
{
lean_object* v_key_5825_; lean_object* v_value_5826_; lean_object* v_tail_5827_; lean_object* v___x_5829_; uint8_t v_isShared_5830_; uint8_t v_isSharedCheck_5850_; 
v_key_5825_ = lean_ctor_get(v_x_5824_, 0);
v_value_5826_ = lean_ctor_get(v_x_5824_, 1);
v_tail_5827_ = lean_ctor_get(v_x_5824_, 2);
v_isSharedCheck_5850_ = !lean_is_exclusive(v_x_5824_);
if (v_isSharedCheck_5850_ == 0)
{
v___x_5829_ = v_x_5824_;
v_isShared_5830_ = v_isSharedCheck_5850_;
goto v_resetjp_5828_;
}
else
{
lean_inc(v_tail_5827_);
lean_inc(v_value_5826_);
lean_inc(v_key_5825_);
lean_dec(v_x_5824_);
v___x_5829_ = lean_box(0);
v_isShared_5830_ = v_isSharedCheck_5850_;
goto v_resetjp_5828_;
}
v_resetjp_5828_:
{
lean_object* v___x_5831_; uint64_t v___x_5832_; uint64_t v___x_5833_; uint64_t v___x_5834_; uint64_t v_fold_5835_; uint64_t v___x_5836_; uint64_t v___x_5837_; uint64_t v___x_5838_; size_t v___x_5839_; size_t v___x_5840_; size_t v___x_5841_; size_t v___x_5842_; size_t v___x_5843_; lean_object* v___x_5844_; lean_object* v___x_5846_; 
v___x_5831_ = lean_array_get_size(v_x_5823_);
v___x_5832_ = lean_uint64_of_nat(v_key_5825_);
v___x_5833_ = 32ULL;
v___x_5834_ = lean_uint64_shift_right(v___x_5832_, v___x_5833_);
v_fold_5835_ = lean_uint64_xor(v___x_5832_, v___x_5834_);
v___x_5836_ = 16ULL;
v___x_5837_ = lean_uint64_shift_right(v_fold_5835_, v___x_5836_);
v___x_5838_ = lean_uint64_xor(v_fold_5835_, v___x_5837_);
v___x_5839_ = lean_uint64_to_usize(v___x_5838_);
v___x_5840_ = lean_usize_of_nat(v___x_5831_);
v___x_5841_ = ((size_t)1ULL);
v___x_5842_ = lean_usize_sub(v___x_5840_, v___x_5841_);
v___x_5843_ = lean_usize_land(v___x_5839_, v___x_5842_);
v___x_5844_ = lean_array_uget_borrowed(v_x_5823_, v___x_5843_);
lean_inc(v___x_5844_);
if (v_isShared_5830_ == 0)
{
lean_ctor_set(v___x_5829_, 2, v___x_5844_);
v___x_5846_ = v___x_5829_;
goto v_reusejp_5845_;
}
else
{
lean_object* v_reuseFailAlloc_5849_; 
v_reuseFailAlloc_5849_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5849_, 0, v_key_5825_);
lean_ctor_set(v_reuseFailAlloc_5849_, 1, v_value_5826_);
lean_ctor_set(v_reuseFailAlloc_5849_, 2, v___x_5844_);
v___x_5846_ = v_reuseFailAlloc_5849_;
goto v_reusejp_5845_;
}
v_reusejp_5845_:
{
lean_object* v___x_5847_; 
v___x_5847_ = lean_array_uset(v_x_5823_, v___x_5843_, v___x_5846_);
v_x_5823_ = v___x_5847_;
v_x_5824_ = v_tail_5827_;
goto _start;
}
}
}
else
{
return v_x_5823_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(lean_object* v_i_5851_, lean_object* v_source_5852_, lean_object* v_target_5853_){
_start:
{
lean_object* v___x_5854_; uint8_t v___x_5855_; 
v___x_5854_ = lean_array_get_size(v_source_5852_);
v___x_5855_ = lean_nat_dec_lt(v_i_5851_, v___x_5854_);
if (v___x_5855_ == 0)
{
lean_dec_ref(v_source_5852_);
lean_dec(v_i_5851_);
return v_target_5853_;
}
else
{
lean_object* v_xs_5856_; lean_object* v_es_5857_; lean_object* v___x_5858_; lean_object* v_source_5859_; lean_object* v_target_5860_; lean_object* v___x_5861_; lean_object* v___x_5862_; 
v_xs_5856_ = lean_ensure_exclusive_array(v_source_5852_);
v_es_5857_ = lean_array_fget_borrowed(v_xs_5856_, v_i_5851_);
v___x_5858_ = lean_box(0);
v_source_5859_ = lean_array_fset_exclusive_no_dec(v_xs_5856_, v_i_5851_, v___x_5858_);
v_target_5860_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(v_target_5853_, v_es_5857_);
v___x_5861_ = lean_unsigned_to_nat(1u);
v___x_5862_ = lean_nat_add(v_i_5851_, v___x_5861_);
lean_dec(v_i_5851_);
v_i_5851_ = v___x_5862_;
v_source_5852_ = v_source_5859_;
v_target_5853_ = v_target_5860_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(lean_object* v_data_5864_){
_start:
{
lean_object* v___x_5865_; lean_object* v___x_5866_; lean_object* v_nbuckets_5867_; lean_object* v___x_5868_; lean_object* v___x_5869_; lean_object* v___x_5870_; lean_object* v___x_5871_; lean_object* v___x_5872_; 
v___x_5865_ = lean_array_get_size(v_data_5864_);
v___x_5866_ = lean_unsigned_to_nat(2u);
v_nbuckets_5867_ = lean_nat_mul(v___x_5865_, v___x_5866_);
v___x_5868_ = lean_unsigned_to_nat(0u);
v___x_5869_ = lean_box(0);
v___x_5870_ = lean_mk_array(v_nbuckets_5867_, v___x_5869_);
v___x_5871_ = lean_array_propagate_mark(v_data_5864_, v___x_5870_);
v___x_5872_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(v___x_5868_, v_data_5864_, v___x_5871_);
return v___x_5872_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(lean_object* v_a_5873_, lean_object* v_x_5874_){
_start:
{
if (!lean_is_scalar(v_x_5874_))
{
lean_object* v_key_5876_; lean_object* v_tail_5877_; uint8_t v___x_5878_; 
v_key_5876_ = lean_ctor_get(v_x_5874_, 0);
v_tail_5877_ = lean_ctor_get(v_x_5874_, 2);
v___x_5878_ = lean_nat_dec_eq(v_key_5876_, v_a_5873_);
if (v___x_5878_ == 0)
{
v_x_5874_ = v_tail_5877_;
goto _start;
}
else
{
return v___x_5878_;
}
}
else
{
uint8_t v___x_5875_; 
v___x_5875_ = 0;
return v___x_5875_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg___boxed(lean_object* v_a_5880_, lean_object* v_x_5881_){
_start:
{
uint8_t v_res_5882_; lean_object* v_r_5883_; 
v_res_5882_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5880_, v_x_5881_);
lean_dec(v_x_5881_);
lean_dec(v_a_5880_);
v_r_5883_ = lean_box(v_res_5882_);
return v_r_5883_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(lean_object* v_x_5886_){
_start:
{
if (!lean_is_scalar(v_x_5886_))
{
lean_object* v_val_5888_; lean_object* v___x_5890_; uint8_t v_isShared_5891_; uint8_t v_isSharedCheck_5897_; 
v_val_5888_ = lean_ctor_get(v_x_5886_, 0);
v_isSharedCheck_5897_ = !lean_is_exclusive(v_x_5886_);
if (v_isSharedCheck_5897_ == 0)
{
v___x_5890_ = v_x_5886_;
v_isShared_5891_ = v_isSharedCheck_5897_;
goto v_resetjp_5889_;
}
else
{
lean_inc(v_val_5888_);
lean_dec(v_x_5886_);
v___x_5890_ = lean_box(0);
v_isShared_5891_ = v_isSharedCheck_5897_;
goto v_resetjp_5889_;
}
v_resetjp_5889_:
{
lean_object* v___x_5892_; lean_object* v___x_5893_; lean_object* v___x_5895_; 
v___x_5892_ = lean_unsigned_to_nat(1u);
v___x_5893_ = lean_nat_add(v_val_5888_, v___x_5892_);
lean_dec(v_val_5888_);
if (v_isShared_5891_ == 0)
{
lean_ctor_set(v___x_5890_, 0, v___x_5893_);
v___x_5895_ = v___x_5890_;
goto v_reusejp_5894_;
}
else
{
lean_object* v_reuseFailAlloc_5896_; 
v_reuseFailAlloc_5896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5896_, 0, v___x_5893_);
v___x_5895_ = v_reuseFailAlloc_5896_;
goto v_reusejp_5894_;
}
v_reusejp_5894_:
{
return v___x_5895_;
}
}
}
else
{
lean_object* v___x_5887_; 
v___x_5887_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0___closed__0));
return v___x_5887_;
}
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0(void){
_start:
{
lean_object* v___x_5898_; lean_object* v___x_5899_; 
v___x_5898_ = lean_box(0);
v___x_5899_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(v___x_5898_);
return v___x_5899_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(lean_object* v_a_5900_, lean_object* v_x_5901_){
_start:
{
if (!lean_is_scalar(v_x_5901_))
{
lean_object* v_key_5905_; lean_object* v_value_5906_; lean_object* v_tail_5907_; lean_object* v___x_5909_; uint8_t v_isShared_5910_; uint8_t v_isSharedCheck_5922_; 
v_key_5905_ = lean_ctor_get(v_x_5901_, 0);
v_value_5906_ = lean_ctor_get(v_x_5901_, 1);
v_tail_5907_ = lean_ctor_get(v_x_5901_, 2);
v_isSharedCheck_5922_ = !lean_is_exclusive(v_x_5901_);
if (v_isSharedCheck_5922_ == 0)
{
v___x_5909_ = v_x_5901_;
v_isShared_5910_ = v_isSharedCheck_5922_;
goto v_resetjp_5908_;
}
else
{
lean_inc(v_tail_5907_);
lean_inc(v_value_5906_);
lean_inc(v_key_5905_);
lean_dec(v_x_5901_);
v___x_5909_ = lean_box(0);
v_isShared_5910_ = v_isSharedCheck_5922_;
goto v_resetjp_5908_;
}
v_resetjp_5908_:
{
uint8_t v___x_5911_; 
v___x_5911_ = lean_nat_dec_eq(v_key_5905_, v_a_5900_);
if (v___x_5911_ == 0)
{
lean_object* v_tail_5912_; lean_object* v___x_5914_; 
v_tail_5912_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(v_a_5900_, v_tail_5907_);
if (v_isShared_5910_ == 0)
{
lean_ctor_set(v___x_5909_, 2, v_tail_5912_);
v___x_5914_ = v___x_5909_;
goto v_reusejp_5913_;
}
else
{
lean_object* v_reuseFailAlloc_5915_; 
v_reuseFailAlloc_5915_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5915_, 0, v_key_5905_);
lean_ctor_set(v_reuseFailAlloc_5915_, 1, v_value_5906_);
lean_ctor_set(v_reuseFailAlloc_5915_, 2, v_tail_5912_);
v___x_5914_ = v_reuseFailAlloc_5915_;
goto v_reusejp_5913_;
}
v_reusejp_5913_:
{
return v___x_5914_;
}
}
else
{
lean_object* v___x_5916_; lean_object* v___x_5917_; lean_object* v_val_5918_; lean_object* v___x_5920_; 
lean_dec(v_key_5905_);
v___x_5916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5916_, 0, v_value_5906_);
v___x_5917_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___lam__0(v___x_5916_);
v_val_5918_ = lean_ctor_get(v___x_5917_, 0);
lean_inc(v_val_5918_);
lean_dec(v___x_5917_);
if (v_isShared_5910_ == 0)
{
lean_ctor_set(v___x_5909_, 1, v_val_5918_);
lean_ctor_set(v___x_5909_, 0, v_a_5900_);
v___x_5920_ = v___x_5909_;
goto v_reusejp_5919_;
}
else
{
lean_object* v_reuseFailAlloc_5921_; 
v_reuseFailAlloc_5921_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5921_, 0, v_a_5900_);
lean_ctor_set(v_reuseFailAlloc_5921_, 1, v_val_5918_);
lean_ctor_set(v_reuseFailAlloc_5921_, 2, v_tail_5907_);
v___x_5920_ = v_reuseFailAlloc_5921_;
goto v_reusejp_5919_;
}
v_reusejp_5919_:
{
return v___x_5920_;
}
}
}
}
else
{
lean_object* v___x_5902_; lean_object* v_val_5903_; lean_object* v___x_5904_; 
v___x_5902_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0, &l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0_once, _init_l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3___closed__0);
v_val_5903_ = lean_ctor_get(v___x_5902_, 0);
lean_inc(v_val_5903_);
v___x_5904_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5904_, 0, v_a_5900_);
lean_ctor_set(v___x_5904_, 1, v_val_5903_);
lean_ctor_set(v___x_5904_, 2, v_x_5901_);
return v___x_5904_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1(lean_object* v_m_5923_, lean_object* v_a_5924_){
_start:
{
lean_object* v_size_5925_; lean_object* v_buckets_5926_; lean_object* v___x_5928_; uint8_t v_isShared_5929_; uint8_t v_isSharedCheck_5974_; 
v_size_5925_ = lean_ctor_get(v_m_5923_, 0);
v_buckets_5926_ = lean_ctor_get(v_m_5923_, 1);
v_isSharedCheck_5974_ = !lean_is_exclusive(v_m_5923_);
if (v_isSharedCheck_5974_ == 0)
{
v___x_5928_ = v_m_5923_;
v_isShared_5929_ = v_isSharedCheck_5974_;
goto v_resetjp_5927_;
}
else
{
lean_inc(v_buckets_5926_);
lean_inc(v_size_5925_);
lean_dec(v_m_5923_);
v___x_5928_ = lean_box(0);
v_isShared_5929_ = v_isSharedCheck_5974_;
goto v_resetjp_5927_;
}
v_resetjp_5927_:
{
lean_object* v___x_5930_; uint64_t v___x_5931_; uint64_t v___x_5932_; uint64_t v___x_5933_; uint64_t v_fold_5934_; uint64_t v___x_5935_; uint64_t v___x_5936_; uint64_t v___x_5937_; size_t v___x_5938_; size_t v___x_5939_; size_t v___x_5940_; size_t v___x_5941_; size_t v___x_5942_; lean_object* v_bkt_5943_; uint8_t v___x_5944_; 
v___x_5930_ = lean_array_get_size(v_buckets_5926_);
v___x_5931_ = lean_uint64_of_nat(v_a_5924_);
v___x_5932_ = 32ULL;
v___x_5933_ = lean_uint64_shift_right(v___x_5931_, v___x_5932_);
v_fold_5934_ = lean_uint64_xor(v___x_5931_, v___x_5933_);
v___x_5935_ = 16ULL;
v___x_5936_ = lean_uint64_shift_right(v_fold_5934_, v___x_5935_);
v___x_5937_ = lean_uint64_xor(v_fold_5934_, v___x_5936_);
v___x_5938_ = lean_uint64_to_usize(v___x_5937_);
v___x_5939_ = lean_usize_of_nat(v___x_5930_);
v___x_5940_ = ((size_t)1ULL);
v___x_5941_ = lean_usize_sub(v___x_5939_, v___x_5940_);
v___x_5942_ = lean_usize_land(v___x_5938_, v___x_5941_);
v_bkt_5943_ = lean_array_uget_borrowed(v_buckets_5926_, v___x_5942_);
v___x_5944_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5924_, v_bkt_5943_);
if (v___x_5944_ == 0)
{
lean_object* v___x_5945_; lean_object* v_size_x27_5946_; lean_object* v___x_5947_; lean_object* v_buckets_x27_5948_; lean_object* v___x_5949_; lean_object* v___x_5950_; lean_object* v___x_5951_; lean_object* v___x_5952_; lean_object* v___x_5953_; uint8_t v___x_5954_; 
v___x_5945_ = lean_unsigned_to_nat(1u);
v_size_x27_5946_ = lean_nat_add(v_size_5925_, v___x_5945_);
lean_dec(v_size_5925_);
lean_inc(v_bkt_5943_);
v___x_5947_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5947_, 0, v_a_5924_);
lean_ctor_set(v___x_5947_, 1, v___x_5945_);
lean_ctor_set(v___x_5947_, 2, v_bkt_5943_);
v_buckets_x27_5948_ = lean_array_uset(v_buckets_5926_, v___x_5942_, v___x_5947_);
v___x_5949_ = lean_unsigned_to_nat(4u);
v___x_5950_ = lean_nat_mul(v_size_x27_5946_, v___x_5949_);
v___x_5951_ = lean_unsigned_to_nat(3u);
v___x_5952_ = lean_nat_div(v___x_5950_, v___x_5951_);
lean_dec(v___x_5950_);
v___x_5953_ = lean_array_get_size(v_buckets_x27_5948_);
v___x_5954_ = lean_nat_dec_le(v___x_5952_, v___x_5953_);
lean_dec(v___x_5952_);
if (v___x_5954_ == 0)
{
lean_object* v_val_5955_; lean_object* v___x_5957_; 
v_val_5955_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(v_buckets_x27_5948_);
if (v_isShared_5929_ == 0)
{
lean_ctor_set(v___x_5928_, 1, v_val_5955_);
lean_ctor_set(v___x_5928_, 0, v_size_x27_5946_);
v___x_5957_ = v___x_5928_;
goto v_reusejp_5956_;
}
else
{
lean_object* v_reuseFailAlloc_5958_; 
v_reuseFailAlloc_5958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5958_, 0, v_size_x27_5946_);
lean_ctor_set(v_reuseFailAlloc_5958_, 1, v_val_5955_);
v___x_5957_ = v_reuseFailAlloc_5958_;
goto v_reusejp_5956_;
}
v_reusejp_5956_:
{
return v___x_5957_;
}
}
else
{
lean_object* v___x_5960_; 
if (v_isShared_5929_ == 0)
{
lean_ctor_set(v___x_5928_, 1, v_buckets_x27_5948_);
lean_ctor_set(v___x_5928_, 0, v_size_x27_5946_);
v___x_5960_ = v___x_5928_;
goto v_reusejp_5959_;
}
else
{
lean_object* v_reuseFailAlloc_5961_; 
v_reuseFailAlloc_5961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5961_, 0, v_size_x27_5946_);
lean_ctor_set(v_reuseFailAlloc_5961_, 1, v_buckets_x27_5948_);
v___x_5960_ = v_reuseFailAlloc_5961_;
goto v_reusejp_5959_;
}
v_reusejp_5959_:
{
return v___x_5960_;
}
}
}
else
{
lean_object* v___x_5962_; lean_object* v_buckets_x27_5963_; lean_object* v_bkt_x27_5964_; lean_object* v___y_5966_; uint8_t v___x_5971_; 
lean_inc(v_bkt_5943_);
v___x_5962_ = lean_box(0);
v_buckets_x27_5963_ = lean_array_uset(v_buckets_5926_, v___x_5942_, v___x_5962_);
lean_inc(v_a_5924_);
v_bkt_x27_5964_ = l_Std_DHashMap_Internal_AssocList_Const_alter___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__3(v_a_5924_, v_bkt_5943_);
v___x_5971_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_5924_, v_bkt_x27_5964_);
lean_dec(v_a_5924_);
if (v___x_5971_ == 0)
{
lean_object* v___x_5972_; lean_object* v___x_5973_; 
v___x_5972_ = lean_unsigned_to_nat(1u);
v___x_5973_ = lean_nat_sub(v_size_5925_, v___x_5972_);
lean_dec(v_size_5925_);
v___y_5966_ = v___x_5973_;
goto v___jp_5965_;
}
else
{
v___y_5966_ = v_size_5925_;
goto v___jp_5965_;
}
v___jp_5965_:
{
lean_object* v___x_5967_; lean_object* v___x_5969_; 
v___x_5967_ = lean_array_uset(v_buckets_x27_5963_, v___x_5942_, v_bkt_x27_5964_);
if (v_isShared_5929_ == 0)
{
lean_ctor_set(v___x_5928_, 1, v___x_5967_);
lean_ctor_set(v___x_5928_, 0, v___y_5966_);
v___x_5969_ = v___x_5928_;
goto v_reusejp_5968_;
}
else
{
lean_object* v_reuseFailAlloc_5970_; 
v_reuseFailAlloc_5970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5970_, 0, v___y_5966_);
lean_ctor_set(v_reuseFailAlloc_5970_, 1, v___x_5967_);
v___x_5969_ = v_reuseFailAlloc_5970_;
goto v_reusejp_5968_;
}
v_reusejp_5968_:
{
return v___x_5969_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(lean_object* v_fst_5975_, lean_object* v___x_5976_, lean_object* v_____r_5977_){
_start:
{
lean_object* v___x_5978_; lean_object* v___x_5979_; lean_object* v___x_5980_; 
lean_inc(v___x_5976_);
v___x_5978_ = l_Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1(v_fst_5975_, v___x_5976_);
v___x_5979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5979_, 0, v___x_5978_);
lean_ctor_set(v___x_5979_, 1, v___x_5976_);
v___x_5980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5980_, 0, v___x_5979_);
return v___x_5980_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(lean_object* v_comments_5981_, lean_object* v_whitespace_5982_, lean_object* v_a_5983_, lean_object* v_b_5984_){
_start:
{
lean_object* v_str_5985_; lean_object* v_startInclusive_5986_; lean_object* v_endExclusive_5987_; lean_object* v___x_5988_; uint8_t v_decide_5989_; 
v_str_5985_ = lean_ctor_get(v_whitespace_5982_, 0);
v_startInclusive_5986_ = lean_ctor_get(v_whitespace_5982_, 1);
v_endExclusive_5987_ = lean_ctor_get(v_whitespace_5982_, 2);
v___x_5988_ = lean_nat_sub(v_endExclusive_5987_, v_startInclusive_5986_);
v_decide_5989_ = lean_nat_dec_eq(v_a_5983_, v___x_5988_);
lean_dec(v___x_5988_);
if (v_decide_5989_ == 0)
{
uint32_t v___x_5990_; lean_object* v___x_5991_; uint32_t v___x_5992_; uint8_t v___x_5993_; 
v___x_5990_ = 10;
v___x_5991_ = lean_nat_add(v_startInclusive_5986_, v_a_5983_);
v___x_5992_ = lean_string_utf8_get_fast(v_str_5985_, v___x_5991_);
v___x_5993_ = lean_uint32_dec_eq(v___x_5992_, v___x_5990_);
if (v___x_5993_ == 0)
{
lean_object* v___x_5994_; lean_object* v___x_5995_; 
lean_dec(v_a_5983_);
v___x_5994_ = lean_string_utf8_next_fast(v_str_5985_, v___x_5991_);
lean_dec(v___x_5991_);
v___x_5995_ = lean_nat_sub(v___x_5994_, v_startInclusive_5986_);
v_a_5983_ = v___x_5995_;
goto _start;
}
else
{
lean_object* v_fst_5997_; lean_object* v_snd_5998_; lean_object* v___x_6000_; uint8_t v_isShared_6001_; uint8_t v_isSharedCheck_6024_; 
v_fst_5997_ = lean_ctor_get(v_b_5984_, 0);
v_snd_5998_ = lean_ctor_get(v_b_5984_, 1);
v_isSharedCheck_6024_ = !lean_is_exclusive(v_b_5984_);
if (v_isSharedCheck_6024_ == 0)
{
v___x_6000_ = v_b_5984_;
v_isShared_6001_ = v_isSharedCheck_6024_;
goto v_resetjp_5999_;
}
else
{
lean_inc(v_snd_5998_);
lean_inc(v_fst_5997_);
lean_dec(v_b_5984_);
v___x_6000_ = lean_box(0);
v_isShared_6001_ = v_isSharedCheck_6024_;
goto v_resetjp_5999_;
}
v_resetjp_5999_:
{
lean_object* v___x_6002_; lean_object* v___x_6003_; lean_object* v___x_6004_; lean_object* v_val_6006_; lean_object* v___x_6010_; lean_object* v___x_6011_; uint8_t v___x_6012_; 
v___x_6002_ = lean_string_utf8_next_fast(v_str_5985_, v___x_5991_);
v___x_6003_ = lean_nat_sub(v___x_6002_, v___x_5991_);
v___x_6004_ = lean_nat_add(v_a_5983_, v___x_6003_);
lean_dec(v___x_6003_);
lean_dec(v_a_5983_);
v___x_6010_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_5981_, v___x_5991_, v_snd_5998_);
v___x_6011_ = lean_array_get_size(v_comments_5981_);
v___x_6012_ = lean_nat_dec_lt(v___x_6010_, v___x_6011_);
if (v___x_6012_ == 0)
{
lean_object* v___x_6013_; lean_object* v___x_6014_; 
lean_del_object(v___x_6000_);
lean_dec(v___x_5991_);
v___x_6013_ = lean_box(0);
v___x_6014_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(v_fst_5997_, v___x_6010_, v___x_6013_);
v_val_6006_ = v___x_6014_;
goto v___jp_6005_;
}
else
{
lean_object* v___x_6015_; lean_object* v_originalWhitespaceRange_6016_; uint8_t v___x_6017_; 
v___x_6015_ = lean_array_fget_borrowed(v_comments_5981_, v___x_6010_);
v_originalWhitespaceRange_6016_ = lean_ctor_get(v___x_6015_, 1);
v___x_6017_ = l_Lean_Syntax_Range_contains(v_originalWhitespaceRange_6016_, v___x_5991_, v_decide_5989_);
lean_dec(v___x_5991_);
if (v___x_6017_ == 0)
{
lean_object* v___x_6018_; lean_object* v___x_6019_; 
lean_del_object(v___x_6000_);
v___x_6018_ = lean_box(0);
v___x_6019_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___lam__0(v_fst_5997_, v___x_6010_, v___x_6018_);
v_val_6006_ = v___x_6019_;
goto v___jp_6005_;
}
else
{
lean_object* v___x_6021_; 
if (v_isShared_6001_ == 0)
{
lean_ctor_set(v___x_6000_, 1, v___x_6010_);
v___x_6021_ = v___x_6000_;
goto v_reusejp_6020_;
}
else
{
lean_object* v_reuseFailAlloc_6023_; 
v_reuseFailAlloc_6023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6023_, 0, v_fst_5997_);
lean_ctor_set(v_reuseFailAlloc_6023_, 1, v___x_6010_);
v___x_6021_ = v_reuseFailAlloc_6023_;
goto v_reusejp_6020_;
}
v_reusejp_6020_:
{
v_a_5983_ = v___x_6004_;
v_b_5984_ = v___x_6021_;
goto _start;
}
}
}
v___jp_6005_:
{
if (lean_ptr_tag(v_val_6006_) == 0)
{
lean_object* v_a_6007_; 
lean_dec(v___x_6004_);
v_a_6007_ = lean_ctor_get(v_val_6006_, 0);
lean_inc(v_a_6007_);
lean_dec_ref_known(v_val_6006_, 1);
return v_a_6007_;
}
else
{
lean_object* v_a_6008_; 
v_a_6008_ = lean_ctor_get(v_val_6006_, 0);
lean_inc(v_a_6008_);
lean_dec_ref_known(v_val_6006_, 1);
v_a_5983_ = v___x_6004_;
v_b_5984_ = v_a_6008_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_a_5983_);
return v_b_5984_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg___boxed(lean_object* v_comments_6025_, lean_object* v_whitespace_6026_, lean_object* v_a_6027_, lean_object* v_b_6028_){
_start:
{
lean_object* v_res_6029_; 
v_res_6029_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6025_, v_whitespace_6026_, v_a_6027_, v_b_6028_);
lean_dec_ref(v_whitespace_6026_);
lean_dec_ref(v_comments_6025_);
return v_res_6029_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0(void){
_start:
{
lean_object* v___x_6030_; lean_object* v___x_6031_; lean_object* v___x_6032_; 
v___x_6030_ = lean_box(0);
v___x_6031_ = lean_unsigned_to_nat(16u);
v___x_6032_ = lean_mk_array(v___x_6031_, v___x_6030_);
return v___x_6032_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1(void){
_start:
{
lean_object* v___x_6033_; lean_object* v_newlinePositions_6034_; lean_object* v_newlinesBeforeComment_6035_; 
v___x_6033_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__0);
v_newlinePositions_6034_ = lean_unsigned_to_nat(0u);
v_newlinesBeforeComment_6035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_newlinesBeforeComment_6035_, 0, v_newlinePositions_6034_);
lean_ctor_set(v_newlinesBeforeComment_6035_, 1, v___x_6033_);
return v_newlinesBeforeComment_6035_;
}
}
static lean_object* _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2(void){
_start:
{
lean_object* v_newlinePositions_6036_; lean_object* v_newlinesBeforeComment_6037_; lean_object* v___x_6038_; 
v_newlinePositions_6036_ = lean_unsigned_to_nat(0u);
v_newlinesBeforeComment_6037_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__1);
v___x_6038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6038_, 0, v_newlinesBeforeComment_6037_);
lean_ctor_set(v___x_6038_, 1, v_newlinePositions_6036_);
return v___x_6038_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(lean_object* v_comments_6039_, lean_object* v_whitespace_6040_){
_start:
{
lean_object* v_newlinePositions_6041_; lean_object* v___x_6042_; lean_object* v___x_6043_; lean_object* v_fst_6044_; 
v_newlinePositions_6041_ = lean_unsigned_to_nat(0u);
v___x_6042_ = lean_obj_once(&l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2, &l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2_once, _init_l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___closed__2);
v___x_6043_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6039_, v_whitespace_6040_, v_newlinePositions_6041_, v___x_6042_);
v_fst_6044_ = lean_ctor_get(v___x_6043_, 0);
lean_inc(v_fst_6044_);
lean_dec_ref(v___x_6043_);
return v_fst_6044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments___boxed(lean_object* v_comments_6045_, lean_object* v_whitespace_6046_){
_start:
{
lean_object* v_res_6047_; 
v_res_6047_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(v_comments_6045_, v_whitespace_6046_);
lean_dec_ref(v_whitespace_6046_);
lean_dec_ref(v_comments_6045_);
return v_res_6047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0(lean_object* v_comments_6048_, lean_object* v_out_6049_, lean_object* v_inst_6050_, lean_object* v_a_6051_){
_start:
{
lean_object* v___x_6052_; 
v___x_6052_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___redArg(v_comments_6048_, v_out_6049_, v_a_6051_);
return v___x_6052_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0___boxed(lean_object* v_comments_6053_, lean_object* v_out_6054_, lean_object* v_inst_6055_, lean_object* v_a_6056_){
_start:
{
lean_object* v_res_6057_; 
v_res_6057_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__0(v_comments_6053_, v_out_6054_, v_inst_6055_, v_a_6056_);
lean_dec(v_out_6054_);
lean_dec_ref(v_comments_6053_);
return v_res_6057_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2(lean_object* v_comments_6058_, lean_object* v_whitespace_6059_, lean_object* v_inst_6060_, lean_object* v_R_6061_, lean_object* v_a_6062_, lean_object* v_b_6063_, lean_object* v_c_6064_){
_start:
{
lean_object* v___x_6065_; 
v___x_6065_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___redArg(v_comments_6058_, v_whitespace_6059_, v_a_6062_, v_b_6063_);
return v___x_6065_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2___boxed(lean_object* v_comments_6066_, lean_object* v_whitespace_6067_, lean_object* v_inst_6068_, lean_object* v_R_6069_, lean_object* v_a_6070_, lean_object* v_b_6071_, lean_object* v_c_6072_){
_start:
{
lean_object* v_res_6073_; 
v_res_6073_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__2(v_comments_6066_, v_whitespace_6067_, v_inst_6068_, v_R_6069_, v_a_6070_, v_b_6071_, v_c_6072_);
lean_dec_ref(v_whitespace_6067_);
lean_dec_ref(v_comments_6066_);
return v_res_6073_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1(lean_object* v_00_u03b2_6074_, lean_object* v_a_6075_, lean_object* v_x_6076_){
_start:
{
uint8_t v___x_6077_; 
v___x_6077_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___redArg(v_a_6075_, v_x_6076_);
return v___x_6077_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1___boxed(lean_object* v_00_u03b2_6078_, lean_object* v_a_6079_, lean_object* v_x_6080_){
_start:
{
uint8_t v_res_6081_; lean_object* v_r_6082_; 
v_res_6081_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__1(v_00_u03b2_6078_, v_a_6079_, v_x_6080_);
lean_dec(v_x_6080_);
lean_dec(v_a_6079_);
v_r_6082_ = lean_box(v_res_6081_);
return v_r_6082_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2(lean_object* v_00_u03b2_6083_, lean_object* v_data_6084_){
_start:
{
lean_object* v___x_6085_; 
v___x_6085_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2___redArg(v_data_6084_);
return v___x_6085_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_6086_, lean_object* v_i_6087_, lean_object* v_source_6088_, lean_object* v_target_6089_){
_start:
{
lean_object* v___x_6090_; 
v___x_6090_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3___redArg(v_i_6087_, v_source_6088_, v_target_6089_);
return v___x_6090_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_6091_, lean_object* v_x_6092_, lean_object* v_x_6093_){
_start:
{
lean_object* v___x_6094_; 
v___x_6094_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_Const_alter___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments_spec__1_spec__2_spec__3_spec__5___redArg(v_x_6092_, v_x_6093_);
return v___x_6094_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg(){
_start:
{
lean_object* v___x_6098_; 
v___x_6098_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___closed__0));
return v___x_6098_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg___boxed(lean_object* v___dummy_6099_){
_start:
{
lean_object* v_res_6100_; 
v_res_6100_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg();
return v_res_6100_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0(void){
_start:
{
lean_object* v___x_6101_; 
v___x_6101_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___redArg();
return v___x_6101_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0(lean_object* v_s_6102_){
_start:
{
lean_object* v___x_6103_; 
v___x_6103_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0);
return v___x_6103_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___boxed(lean_object* v_s_6104_){
_start:
{
lean_object* v_res_6105_; 
v_res_6105_ = l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0(v_s_6104_);
lean_dec_ref(v_s_6104_);
return v_res_6105_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(size_t v_sz_6106_, size_t v_i_6107_, lean_object* v_bs_6108_){
_start:
{
uint8_t v___x_6109_; 
v___x_6109_ = lean_usize_dec_lt(v_i_6107_, v_sz_6106_);
if (v___x_6109_ == 0)
{
return v_bs_6108_;
}
else
{
lean_object* v_v_6110_; lean_object* v_rendered_6111_; lean_object* v___x_6112_; lean_object* v_bs_x27_6113_; size_t v___x_6114_; size_t v___x_6115_; lean_object* v___x_6116_; 
v_v_6110_ = lean_array_uget_borrowed(v_bs_6108_, v_i_6107_);
v_rendered_6111_ = lean_ctor_get(v_v_6110_, 0);
lean_inc_ref(v_rendered_6111_);
v___x_6112_ = lean_unsigned_to_nat(0u);
v_bs_x27_6113_ = lean_array_uset(v_bs_6108_, v_i_6107_, v___x_6112_);
v___x_6114_ = ((size_t)1ULL);
v___x_6115_ = lean_usize_add(v_i_6107_, v___x_6114_);
v___x_6116_ = lean_array_uset(v_bs_x27_6113_, v_i_6107_, v_rendered_6111_);
v_i_6107_ = v___x_6115_;
v_bs_6108_ = v___x_6116_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2___boxed(lean_object* v_sz_6118_, lean_object* v_i_6119_, lean_object* v_bs_6120_){
_start:
{
size_t v_sz_boxed_6121_; size_t v_i_boxed_6122_; lean_object* v_res_6123_; 
v_sz_boxed_6121_ = lean_unbox_usize(v_sz_6118_);
lean_dec(v_sz_6118_);
v_i_boxed_6122_ = lean_unbox_usize(v_i_6119_);
lean_dec(v_i_6119_);
v_res_6123_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(v_sz_boxed_6121_, v_i_boxed_6122_, v_bs_6120_);
return v_res_6123_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_6124_; lean_object* v___x_6125_; lean_object* v___x_6126_; 
v___x_6124_ = lean_box(0);
v___x_6125_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6126_, 0, v___x_6125_);
lean_ctor_set(v___x_6126_, 1, v___x_6124_);
return v___x_6126_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(lean_object* v_upperBound_6127_, lean_object* v_next_6128_, lean_object* v_upperBound_6129_, lean_object* v_a_6130_, lean_object* v_b_6131_){
_start:
{
uint8_t v___x_6132_; 
v___x_6132_ = lean_nat_dec_lt(v_a_6130_, v_upperBound_6127_);
if (v___x_6132_ == 0)
{
lean_dec(v_a_6130_);
return v_b_6131_;
}
else
{
lean_object* v_fst_6133_; lean_object* v___x_6135_; uint8_t v_isShared_6136_; uint8_t v_isSharedCheck_6147_; 
v_fst_6133_ = lean_ctor_get(v_b_6131_, 0);
v_isSharedCheck_6147_ = !lean_is_exclusive(v_b_6131_);
if (v_isSharedCheck_6147_ == 0)
{
lean_object* v_unused_6148_; 
v_unused_6148_ = lean_ctor_get(v_b_6131_, 1);
lean_dec(v_unused_6148_);
v___x_6135_ = v_b_6131_;
v_isShared_6136_ = v_isSharedCheck_6147_;
goto v_resetjp_6134_;
}
else
{
lean_inc(v_fst_6133_);
lean_dec(v_b_6131_);
v___x_6135_ = lean_box(0);
v_isShared_6136_ = v_isSharedCheck_6147_;
goto v_resetjp_6134_;
}
v_resetjp_6134_:
{
uint8_t v___x_6137_; lean_object* v___x_6138_; lean_object* v___x_6139_; lean_object* v___x_6140_; lean_object* v___x_6142_; 
v___x_6137_ = lean_nat_dec_lt(v_next_6128_, v_upperBound_6129_);
v___x_6138_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6139_ = lean_array_push(v_fst_6133_, v___x_6138_);
v___x_6140_ = lean_box(v___x_6137_);
if (v_isShared_6136_ == 0)
{
lean_ctor_set(v___x_6135_, 1, v___x_6140_);
lean_ctor_set(v___x_6135_, 0, v___x_6139_);
v___x_6142_ = v___x_6135_;
goto v_reusejp_6141_;
}
else
{
lean_object* v_reuseFailAlloc_6146_; 
v_reuseFailAlloc_6146_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6146_, 0, v___x_6139_);
lean_ctor_set(v_reuseFailAlloc_6146_, 1, v___x_6140_);
v___x_6142_ = v_reuseFailAlloc_6146_;
goto v_reusejp_6141_;
}
v_reusejp_6141_:
{
lean_object* v___x_6143_; lean_object* v___x_6144_; 
v___x_6143_ = lean_unsigned_to_nat(1u);
v___x_6144_ = lean_nat_add(v_a_6130_, v___x_6143_);
lean_dec(v_a_6130_);
v_a_6130_ = v___x_6144_;
v_b_6131_ = v___x_6142_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___boxed(lean_object* v_upperBound_6149_, lean_object* v_next_6150_, lean_object* v_upperBound_6151_, lean_object* v_a_6152_, lean_object* v_b_6153_){
_start:
{
lean_object* v_res_6154_; 
v_res_6154_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v_upperBound_6149_, v_next_6150_, v_upperBound_6151_, v_a_6152_, v_b_6153_);
lean_dec(v_upperBound_6151_);
lean_dec(v_next_6150_);
lean_dec(v_upperBound_6149_);
return v_res_6154_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(lean_object* v_originalWhitespaceRange_6155_, lean_object* v_fst_6156_, lean_object* v_____r_6157_, uint8_t v_insertedAnyNewlines_6158_, lean_object* v_d_6159_){
_start:
{
lean_object* v___x_6160_; lean_object* v___x_6161_; lean_object* v___x_6162_; lean_object* v___x_6163_; lean_object* v___x_6164_; lean_object* v___x_6165_; 
v___x_6160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6160_, 0, v_originalWhitespaceRange_6155_);
v___x_6161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6161_, 0, v_d_6159_);
lean_ctor_set(v___x_6161_, 1, v___x_6160_);
v___x_6162_ = lean_array_push(v_fst_6156_, v___x_6161_);
v___x_6163_ = lean_box(v_insertedAnyNewlines_6158_);
v___x_6164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6164_, 0, v___x_6162_);
lean_ctor_set(v___x_6164_, 1, v___x_6163_);
v___x_6165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6165_, 0, v___x_6164_);
return v___x_6165_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0___boxed(lean_object* v_originalWhitespaceRange_6166_, lean_object* v_fst_6167_, lean_object* v_____r_6168_, lean_object* v_insertedAnyNewlines_6169_, lean_object* v_d_6170_){
_start:
{
uint8_t v_insertedAnyNewlines_boxed_6171_; lean_object* v_res_6172_; 
v_insertedAnyNewlines_boxed_6171_ = lean_unbox(v_insertedAnyNewlines_6169_);
v_res_6172_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(v_originalWhitespaceRange_6166_, v_fst_6167_, v_____r_6168_, v_insertedAnyNewlines_boxed_6171_, v_d_6170_);
return v_res_6172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(lean_object* v_a_6173_, lean_object* v___x_6174_, lean_object* v___x_6175_, lean_object* v_a_6176_, lean_object* v_b_6177_){
_start:
{
lean_object* v_it_6179_; lean_object* v_startInclusive_6180_; lean_object* v_endExclusive_6181_; 
if (!lean_is_scalar(v_a_6176_))
{
lean_object* v_currPos_6187_; lean_object* v_searcher_6188_; lean_object* v___x_6190_; uint8_t v_isShared_6191_; uint8_t v_isSharedCheck_6211_; 
v_currPos_6187_ = lean_ctor_get(v_a_6176_, 0);
v_searcher_6188_ = lean_ctor_get(v_a_6176_, 1);
v_isSharedCheck_6211_ = !lean_is_exclusive(v_a_6176_);
if (v_isSharedCheck_6211_ == 0)
{
v___x_6190_ = v_a_6176_;
v_isShared_6191_ = v_isSharedCheck_6211_;
goto v_resetjp_6189_;
}
else
{
lean_inc(v_searcher_6188_);
lean_inc(v_currPos_6187_);
lean_dec(v_a_6176_);
v___x_6190_ = lean_box(0);
v_isShared_6191_ = v_isSharedCheck_6211_;
goto v_resetjp_6189_;
}
v_resetjp_6189_:
{
uint8_t v_decide_6192_; 
v_decide_6192_ = lean_nat_dec_eq(v_searcher_6188_, v___x_6175_);
if (v_decide_6192_ == 0)
{
uint32_t v___x_6193_; uint32_t v___x_6194_; uint8_t v___x_6195_; 
v___x_6193_ = 10;
v___x_6194_ = lean_string_utf8_get_fast(v_a_6173_, v_searcher_6188_);
v___x_6195_ = lean_uint32_dec_eq(v___x_6194_, v___x_6193_);
if (v___x_6195_ == 0)
{
lean_object* v___x_6196_; lean_object* v___x_6198_; 
v___x_6196_ = lean_string_utf8_next_fast(v_a_6173_, v_searcher_6188_);
lean_dec(v_searcher_6188_);
if (v_isShared_6191_ == 0)
{
lean_ctor_set(v___x_6190_, 1, v___x_6196_);
v___x_6198_ = v___x_6190_;
goto v_reusejp_6197_;
}
else
{
lean_object* v_reuseFailAlloc_6200_; 
v_reuseFailAlloc_6200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6200_, 0, v_currPos_6187_);
lean_ctor_set(v_reuseFailAlloc_6200_, 1, v___x_6196_);
v___x_6198_ = v_reuseFailAlloc_6200_;
goto v_reusejp_6197_;
}
v_reusejp_6197_:
{
v_a_6176_ = v___x_6198_;
goto _start;
}
}
else
{
lean_object* v___x_6201_; lean_object* v___x_6202_; lean_object* v___x_6203_; lean_object* v_slice_6204_; lean_object* v_nextIt_6206_; 
v___x_6201_ = lean_string_utf8_next_fast(v_a_6173_, v_searcher_6188_);
v___x_6202_ = lean_nat_sub(v___x_6201_, v_searcher_6188_);
v___x_6203_ = lean_nat_add(v_searcher_6188_, v___x_6202_);
lean_dec(v___x_6202_);
v_slice_6204_ = l_String_Slice_subslice_x21(v___x_6174_, v_currPos_6187_, v_searcher_6188_);
lean_inc(v___x_6203_);
if (v_isShared_6191_ == 0)
{
lean_ctor_set(v___x_6190_, 1, v___x_6203_);
lean_ctor_set(v___x_6190_, 0, v___x_6203_);
v_nextIt_6206_ = v___x_6190_;
goto v_reusejp_6205_;
}
else
{
lean_object* v_reuseFailAlloc_6209_; 
v_reuseFailAlloc_6209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6209_, 0, v___x_6203_);
lean_ctor_set(v_reuseFailAlloc_6209_, 1, v___x_6203_);
v_nextIt_6206_ = v_reuseFailAlloc_6209_;
goto v_reusejp_6205_;
}
v_reusejp_6205_:
{
lean_object* v_startInclusive_6207_; lean_object* v_endExclusive_6208_; 
v_startInclusive_6207_ = lean_ctor_get(v_slice_6204_, 0);
lean_inc(v_startInclusive_6207_);
v_endExclusive_6208_ = lean_ctor_get(v_slice_6204_, 1);
lean_inc(v_endExclusive_6208_);
lean_dec_ref(v_slice_6204_);
v_it_6179_ = v_nextIt_6206_;
v_startInclusive_6180_ = v_startInclusive_6207_;
v_endExclusive_6181_ = v_endExclusive_6208_;
goto v___jp_6178_;
}
}
}
else
{
lean_object* v___x_6210_; 
lean_del_object(v___x_6190_);
lean_dec(v_searcher_6188_);
v___x_6210_ = lean_box(1);
lean_inc(v___x_6175_);
v_it_6179_ = v___x_6210_;
v_startInclusive_6180_ = v_currPos_6187_;
v_endExclusive_6181_ = v___x_6175_;
goto v___jp_6178_;
}
}
}
else
{
lean_dec(v___x_6175_);
lean_dec_ref(v_a_6173_);
return v_b_6177_;
}
v___jp_6178_:
{
lean_object* v___x_6182_; lean_object* v___x_6183_; lean_object* v___x_6184_; lean_object* v___x_6185_; 
lean_inc_ref(v_a_6173_);
v___x_6182_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6182_, 0, v_a_6173_);
lean_ctor_set(v___x_6182_, 1, v_startInclusive_6180_);
lean_ctor_set(v___x_6182_, 2, v_endExclusive_6181_);
v___x_6183_ = l_String_Slice_toString(v___x_6182_);
lean_dec_ref_known(v___x_6182_, 3);
v___x_6184_ = l_Lean_Fmt_Doc_text___override___redArg(v___x_6183_);
v___x_6185_ = lean_array_push(v_b_6177_, v___x_6184_);
v_a_6176_ = v_it_6179_;
v_b_6177_ = v___x_6185_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg___boxed(lean_object* v_a_6212_, lean_object* v___x_6213_, lean_object* v___x_6214_, lean_object* v_a_6215_, lean_object* v_b_6216_){
_start:
{
lean_object* v_res_6217_; 
v_res_6217_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_a_6212_, v___x_6213_, v___x_6214_, v_a_6215_, v_b_6216_);
lean_dec_ref(v___x_6213_);
return v_res_6217_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(size_t v_sz_6218_, size_t v_i_6219_, lean_object* v_bs_6220_){
_start:
{
uint8_t v___x_6221_; 
v___x_6221_ = lean_usize_dec_lt(v_i_6219_, v_sz_6218_);
if (v___x_6221_ == 0)
{
return v_bs_6220_;
}
else
{
lean_object* v_v_6222_; lean_object* v___x_6223_; lean_object* v_bs_x27_6224_; lean_object* v___x_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; lean_object* v___x_6231_; lean_object* v___x_6232_; size_t v___x_6233_; size_t v___x_6234_; lean_object* v___x_6235_; 
v_v_6222_ = lean_array_uget(v_bs_6220_, v_i_6219_);
v___x_6223_ = lean_unsigned_to_nat(0u);
v_bs_x27_6224_ = lean_array_uset(v_bs_6220_, v_i_6219_, v___x_6223_);
v___x_6225_ = lean_string_utf8_byte_size(v_v_6222_);
lean_inc(v_v_6222_);
v___x_6226_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6226_, 0, v_v_6222_);
lean_ctor_set(v___x_6226_, 1, v___x_6223_);
lean_ctor_set(v___x_6226_, 2, v___x_6225_);
v___x_6227_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__0___closed__0);
v___x_6228_ = ((lean_object*)(l_Lean_Fmt_fmtRawAsInSource___closed__2));
v___x_6229_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_v_6222_, v___x_6226_, v___x_6225_, v___x_6227_, v___x_6228_);
lean_dec_ref_known(v___x_6226_, 3);
v___x_6230_ = lean_obj_once(&l_Lean_Fmt_fmtRawAsInSource___closed__3, &l_Lean_Fmt_fmtRawAsInSource___closed__3_once, _init_l_Lean_Fmt_fmtRawAsInSource___closed__3);
v___x_6231_ = l_Lean_Fmt_Doc_joinUsing___redArg(v___x_6230_, v___x_6229_);
v___x_6232_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_6231_);
v___x_6233_ = ((size_t)1ULL);
v___x_6234_ = lean_usize_add(v_i_6219_, v___x_6233_);
v___x_6235_ = lean_array_uset(v_bs_x27_6224_, v_i_6219_, v___x_6232_);
v_i_6219_ = v___x_6234_;
v_bs_6220_ = v___x_6235_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg___boxed(lean_object* v_sz_6237_, lean_object* v_i_6238_, lean_object* v_bs_6239_){
_start:
{
size_t v_sz_boxed_6240_; size_t v_i_boxed_6241_; lean_object* v_res_6242_; 
v_sz_boxed_6240_ = lean_unbox_usize(v_sz_6237_);
lean_dec(v_sz_6237_);
v_i_boxed_6241_ = lean_unbox_usize(v_i_6238_);
lean_dec(v_i_6238_);
v_res_6242_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_boxed_6240_, v_i_boxed_6241_, v_bs_6239_);
return v_res_6242_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(lean_object* v_a_6243_, lean_object* v_x_6244_){
_start:
{
if (!lean_is_scalar(v_x_6244_))
{
lean_object* v_key_6246_; lean_object* v_value_6247_; lean_object* v_tail_6248_; uint8_t v___x_6249_; 
v_key_6246_ = lean_ctor_get(v_x_6244_, 0);
v_value_6247_ = lean_ctor_get(v_x_6244_, 1);
v_tail_6248_ = lean_ctor_get(v_x_6244_, 2);
v___x_6249_ = lean_nat_dec_eq(v_key_6246_, v_a_6243_);
if (v___x_6249_ == 0)
{
v_x_6244_ = v_tail_6248_;
goto _start;
}
else
{
lean_object* v___x_6251_; 
lean_inc(v_value_6247_);
v___x_6251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6251_, 0, v_value_6247_);
return v___x_6251_;
}
}
else
{
lean_object* v___x_6245_; 
v___x_6245_ = lean_box(0);
return v___x_6245_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg___boxed(lean_object* v_a_6252_, lean_object* v_x_6253_){
_start:
{
lean_object* v_res_6254_; 
v_res_6254_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6252_, v_x_6253_);
lean_dec(v_x_6253_);
lean_dec(v_a_6252_);
return v_res_6254_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(lean_object* v_m_6255_, lean_object* v_a_6256_){
_start:
{
lean_object* v_buckets_6257_; lean_object* v___x_6258_; uint64_t v___x_6259_; uint64_t v___x_6260_; uint64_t v___x_6261_; uint64_t v_fold_6262_; uint64_t v___x_6263_; uint64_t v___x_6264_; uint64_t v___x_6265_; size_t v___x_6266_; size_t v___x_6267_; size_t v___x_6268_; size_t v___x_6269_; size_t v___x_6270_; lean_object* v___x_6271_; lean_object* v___x_6272_; 
v_buckets_6257_ = lean_ctor_get(v_m_6255_, 1);
v___x_6258_ = lean_array_get_size(v_buckets_6257_);
v___x_6259_ = lean_uint64_of_nat(v_a_6256_);
v___x_6260_ = 32ULL;
v___x_6261_ = lean_uint64_shift_right(v___x_6259_, v___x_6260_);
v_fold_6262_ = lean_uint64_xor(v___x_6259_, v___x_6261_);
v___x_6263_ = 16ULL;
v___x_6264_ = lean_uint64_shift_right(v_fold_6262_, v___x_6263_);
v___x_6265_ = lean_uint64_xor(v_fold_6262_, v___x_6264_);
v___x_6266_ = lean_uint64_to_usize(v___x_6265_);
v___x_6267_ = lean_usize_of_nat(v___x_6258_);
v___x_6268_ = ((size_t)1ULL);
v___x_6269_ = lean_usize_sub(v___x_6267_, v___x_6268_);
v___x_6270_ = lean_usize_land(v___x_6266_, v___x_6269_);
v___x_6271_ = lean_array_uget_borrowed(v_buckets_6257_, v___x_6270_);
v___x_6272_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6256_, v___x_6271_);
return v___x_6272_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg___boxed(lean_object* v_m_6273_, lean_object* v_a_6274_){
_start:
{
lean_object* v_res_6275_; 
v_res_6275_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_m_6273_, v_a_6274_);
lean_dec(v_a_6274_);
lean_dec_ref(v_m_6273_);
return v_res_6275_;
}
}
static uint8_t _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_6276_; uint8_t v___x_6277_; 
v___x_6276_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6277_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_6276_);
return v___x_6277_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(lean_object* v_upperBound_6278_, lean_object* v_comments_6279_, lean_object* v_numNewlinesBeforeComments_6280_, lean_object* v_a_6281_, lean_object* v_b_6282_){
_start:
{
lean_object* v___y_6284_; uint8_t v___x_6290_; lean_object* v___y_6292_; lean_object* v___y_6293_; 
v___x_6290_ = lean_nat_dec_lt(v_a_6281_, v_upperBound_6278_);
if (v___x_6290_ == 0)
{
lean_dec(v_a_6281_);
return v_b_6282_;
}
else
{
lean_object* v_fst_6297_; lean_object* v_snd_6298_; lean_object* v___x_6300_; uint8_t v_isShared_6301_; uint8_t v_isSharedCheck_6364_; 
v_fst_6297_ = lean_ctor_get(v_b_6282_, 0);
v_snd_6298_ = lean_ctor_get(v_b_6282_, 1);
v_isSharedCheck_6364_ = !lean_is_exclusive(v_b_6282_);
if (v_isSharedCheck_6364_ == 0)
{
v___x_6300_ = v_b_6282_;
v_isShared_6301_ = v_isSharedCheck_6364_;
goto v_resetjp_6299_;
}
else
{
lean_inc(v_snd_6298_);
lean_inc(v_fst_6297_);
lean_dec(v_b_6282_);
v___x_6300_ = lean_box(0);
v_isShared_6301_ = v_isSharedCheck_6364_;
goto v_resetjp_6299_;
}
v_resetjp_6299_:
{
lean_object* v___x_6302_; lean_object* v___y_6304_; lean_object* v___y_6338_; lean_object* v___y_6339_; lean_object* v___y_6342_; uint8_t v___y_6345_; lean_object* v___y_6346_; uint8_t v___y_6350_; lean_object* v___y_6351_; uint8_t v___y_6355_; uint8_t v_insertedAnyNewlines_6358_; uint8_t v___x_6359_; 
v___x_6302_ = lean_unsigned_to_nat(0u);
v_insertedAnyNewlines_6358_ = 0;
v___x_6359_ = lean_nat_dec_eq(v_a_6281_, v___x_6302_);
if (v___x_6359_ == 0)
{
lean_object* v___x_6360_; lean_object* v___x_6361_; lean_object* v___x_6362_; uint8_t v_kind_6363_; 
v___x_6360_ = lean_unsigned_to_nat(1u);
v___x_6361_ = lean_nat_sub(v_a_6281_, v___x_6360_);
v___x_6362_ = lean_array_fget_borrowed(v_comments_6279_, v___x_6361_);
lean_dec(v___x_6361_);
v_kind_6363_ = lean_ctor_get_uint8(v___x_6362_, sizeof(void*)*3);
if (v_kind_6363_ == 1)
{
v___y_6355_ = v___x_6290_;
goto v___jp_6354_;
}
else
{
v___y_6355_ = v_insertedAnyNewlines_6358_;
goto v___jp_6354_;
}
}
else
{
v___y_6355_ = v_insertedAnyNewlines_6358_;
goto v___jp_6354_;
}
v___jp_6303_:
{
lean_object* v___x_6306_; 
if (v_isShared_6301_ == 0)
{
v___x_6306_ = v___x_6300_;
goto v_reusejp_6305_;
}
else
{
lean_object* v_reuseFailAlloc_6336_; 
v_reuseFailAlloc_6336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6336_, 0, v_fst_6297_);
lean_ctor_set(v_reuseFailAlloc_6336_, 1, v_snd_6298_);
v___x_6306_ = v_reuseFailAlloc_6336_;
goto v_reusejp_6305_;
}
v_reusejp_6305_:
{
lean_object* v___x_6307_; lean_object* v_fst_6308_; lean_object* v_snd_6309_; lean_object* v___x_6310_; lean_object* v___x_6311_; size_t v_sz_6312_; size_t v___x_6313_; lean_object* v___x_6314_; size_t v_sz_6315_; uint8_t v_kind_6316_; lean_object* v_originalWhitespaceRange_6317_; lean_object* v___x_6318_; lean_object* v___f_6319_; lean_object* v___x_6320_; lean_object* v___x_6321_; 
v___x_6307_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v___y_6304_, v_a_6281_, v_upperBound_6278_, v___x_6302_, v___x_6306_);
lean_dec(v___y_6304_);
v_fst_6308_ = lean_ctor_get(v___x_6307_, 0);
lean_inc_n(v_fst_6308_, 2);
v_snd_6309_ = lean_ctor_get(v___x_6307_, 1);
lean_inc(v_snd_6309_);
lean_dec_ref(v___x_6307_);
v___x_6310_ = lean_array_fget_borrowed(v_comments_6279_, v_a_6281_);
lean_inc(v___x_6310_);
v___x_6311_ = l_Lean_Fmt_Comment_render(v___x_6310_);
v_sz_6312_ = lean_array_size(v___x_6311_);
v___x_6313_ = ((size_t)0ULL);
v___x_6314_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__2(v_sz_6312_, v___x_6313_, v___x_6311_);
v_sz_6315_ = lean_array_size(v___x_6314_);
v_kind_6316_ = lean_ctor_get_uint8(v___x_6310_, sizeof(void*)*3);
v_originalWhitespaceRange_6317_ = lean_ctor_get(v___x_6310_, 1);
v___x_6318_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_6315_, v___x_6313_, v___x_6314_);
lean_inc_ref(v_originalWhitespaceRange_6317_);
v___f_6319_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_6319_, 0, v_originalWhitespaceRange_6317_);
lean_closure_set(v___f_6319_, 1, v_fst_6308_);
v___x_6320_ = l_Lean_Fmt_TaggedDoc_oneOf(v___x_6318_);
v___x_6321_ = l_Lean_Fmt_TaggedDoc_free(v___x_6320_);
if (v_kind_6316_ == 0)
{
lean_object* v___x_6322_; uint8_t v___x_6323_; 
lean_dec(v_snd_6309_);
lean_dec(v_fst_6308_);
v___x_6322_ = l_Lean_Fmt_TaggedDoc_hardNl;
v___x_6323_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v___x_6321_);
if (v___x_6323_ == 0)
{
uint8_t v___x_6324_; 
v___x_6324_ = lean_uint8_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___closed__0);
if (v___x_6324_ == 0)
{
lean_object* v_doc_6325_; lean_object* v_doc_6326_; uint8_t v___x_6327_; 
v_doc_6325_ = lean_ctor_get(v___x_6321_, 0);
lean_inc(v_doc_6325_);
lean_dec_ref(v___x_6321_);
v_doc_6326_ = lean_ctor_get(v___x_6322_, 0);
v___x_6327_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_6325_);
if (v___x_6327_ == 0)
{
uint8_t v___x_6328_; 
v___x_6328_ = l_Lean_Fmt_Doc_isAlwaysEmpty___redArg(v_doc_6326_);
if (v___x_6328_ == 0)
{
lean_object* v___x_6329_; lean_object* v___x_6330_; 
lean_inc(v_doc_6326_);
v___x_6329_ = l_Lean_Fmt_Doc_append___override___redArg(v_doc_6325_, v_doc_6326_);
v___x_6330_ = l_Lean_Fmt_TaggedDoc_untagged(v___x_6329_);
v___y_6292_ = v___f_6319_;
v___y_6293_ = v___x_6330_;
goto v___jp_6291_;
}
else
{
lean_object* v___x_6331_; 
v___x_6331_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_6325_);
v___y_6292_ = v___f_6319_;
v___y_6293_ = v___x_6331_;
goto v___jp_6291_;
}
}
else
{
lean_object* v___x_6332_; 
lean_dec(v_doc_6325_);
lean_inc(v_doc_6326_);
v___x_6332_ = l_Lean_Fmt_TaggedDoc_untagged(v_doc_6326_);
v___y_6292_ = v___f_6319_;
v___y_6293_ = v___x_6332_;
goto v___jp_6291_;
}
}
else
{
v___y_6292_ = v___f_6319_;
v___y_6293_ = v___x_6321_;
goto v___jp_6291_;
}
}
else
{
lean_dec_ref(v___x_6321_);
v___y_6292_ = v___f_6319_;
v___y_6293_ = v___x_6322_;
goto v___jp_6291_;
}
}
else
{
lean_object* v___x_6333_; uint8_t v___x_6334_; lean_object* v___x_6335_; 
lean_dec_ref(v___f_6319_);
v___x_6333_ = lean_box(0);
v___x_6334_ = lean_unbox(v_snd_6309_);
lean_dec(v_snd_6309_);
lean_inc_ref(v_originalWhitespaceRange_6317_);
v___x_6335_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___lam__0(v_originalWhitespaceRange_6317_, v_fst_6308_, v___x_6333_, v___x_6334_, v___x_6321_);
v___y_6284_ = v___x_6335_;
goto v___jp_6283_;
}
}
}
v___jp_6337_:
{
uint8_t v___x_6340_; 
v___x_6340_ = lean_nat_dec_le(v___y_6338_, v___y_6339_);
if (v___x_6340_ == 0)
{
lean_dec(v___y_6338_);
v___y_6304_ = v___y_6339_;
goto v___jp_6303_;
}
else
{
lean_dec(v___y_6339_);
v___y_6304_ = v___y_6338_;
goto v___jp_6303_;
}
}
v___jp_6341_:
{
lean_object* v___x_6343_; 
v___x_6343_ = lean_unsigned_to_nat(2u);
v___y_6338_ = v___y_6342_;
v___y_6339_ = v___x_6343_;
goto v___jp_6337_;
}
v___jp_6344_:
{
uint8_t v___x_6347_; 
v___x_6347_ = lean_nat_dec_eq(v_a_6281_, v___x_6302_);
if (v___x_6347_ == 0)
{
if (v___y_6345_ == 0)
{
lean_object* v___x_6348_; 
v___x_6348_ = lean_unsigned_to_nat(1u);
v___y_6338_ = v___y_6346_;
v___y_6339_ = v___x_6348_;
goto v___jp_6337_;
}
else
{
v___y_6342_ = v___y_6346_;
goto v___jp_6341_;
}
}
else
{
v___y_6342_ = v___y_6346_;
goto v___jp_6341_;
}
}
v___jp_6349_:
{
if (v___y_6350_ == 0)
{
v___y_6345_ = v___y_6350_;
v___y_6346_ = v___y_6351_;
goto v___jp_6344_;
}
else
{
lean_object* v___x_6352_; uint8_t v___x_6353_; 
v___x_6352_ = lean_unsigned_to_nat(1u);
v___x_6353_ = lean_nat_dec_le(v___y_6351_, v___x_6352_);
if (v___x_6353_ == 0)
{
v___y_6345_ = v___y_6350_;
v___y_6346_ = v___y_6351_;
goto v___jp_6344_;
}
else
{
lean_dec(v___y_6351_);
v___y_6345_ = v___y_6350_;
v___y_6346_ = v___x_6352_;
goto v___jp_6344_;
}
}
}
v___jp_6354_:
{
lean_object* v___x_6356_; 
v___x_6356_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_numNewlinesBeforeComments_6280_, v_a_6281_);
if (!lean_is_scalar(v___x_6356_))
{
lean_object* v_val_6357_; 
v_val_6357_ = lean_ctor_get(v___x_6356_, 0);
lean_inc(v_val_6357_);
lean_dec_ref_known(v___x_6356_, 1);
v___y_6350_ = v___y_6355_;
v___y_6351_ = v_val_6357_;
goto v___jp_6349_;
}
else
{
v___y_6350_ = v___y_6355_;
v___y_6351_ = v___x_6302_;
goto v___jp_6349_;
}
}
}
}
v___jp_6283_:
{
if (lean_ptr_tag(v___y_6284_) == 0)
{
lean_object* v_a_6285_; 
lean_dec(v_a_6281_);
v_a_6285_ = lean_ctor_get(v___y_6284_, 0);
lean_inc(v_a_6285_);
lean_dec_ref_known(v___y_6284_, 1);
return v_a_6285_;
}
else
{
lean_object* v_a_6286_; lean_object* v___x_6287_; lean_object* v___x_6288_; 
v_a_6286_ = lean_ctor_get(v___y_6284_, 0);
lean_inc(v_a_6286_);
lean_dec_ref_known(v___y_6284_, 1);
v___x_6287_ = lean_unsigned_to_nat(1u);
v___x_6288_ = lean_nat_add(v_a_6281_, v___x_6287_);
lean_dec(v_a_6281_);
v_a_6281_ = v___x_6288_;
v_b_6282_ = v_a_6286_;
goto _start;
}
}
v___jp_6291_:
{
lean_object* v___x_6294_; lean_object* v___x_6295_; lean_object* v___x_6296_; 
v___x_6294_ = lean_box(0);
v___x_6295_ = lean_box(v___x_6290_);
v___x_6296_ = lean_apply_3(v___y_6292_, v___x_6294_, v___x_6295_, v___y_6293_);
v___y_6284_ = v___x_6296_;
goto v___jp_6283_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg___boxed(lean_object* v_upperBound_6365_, lean_object* v_comments_6366_, lean_object* v_numNewlinesBeforeComments_6367_, lean_object* v_a_6368_, lean_object* v_b_6369_){
_start:
{
lean_object* v_res_6370_; 
v_res_6370_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v_upperBound_6365_, v_comments_6366_, v_numNewlinesBeforeComments_6367_, v_a_6368_, v_b_6369_);
lean_dec_ref(v_numNewlinesBeforeComments_6367_);
lean_dec_ref(v_comments_6366_);
lean_dec(v_upperBound_6365_);
return v_res_6370_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(lean_object* v_upperBound_6371_, lean_object* v_a_6372_, lean_object* v_b_6373_){
_start:
{
uint8_t v___x_6374_; 
v___x_6374_ = lean_nat_dec_lt(v_a_6372_, v_upperBound_6371_);
if (v___x_6374_ == 0)
{
lean_dec(v_a_6372_);
return v_b_6373_;
}
else
{
lean_object* v_fst_6375_; lean_object* v___x_6377_; uint8_t v_isShared_6378_; uint8_t v_isSharedCheck_6388_; 
v_fst_6375_ = lean_ctor_get(v_b_6373_, 0);
v_isSharedCheck_6388_ = !lean_is_exclusive(v_b_6373_);
if (v_isSharedCheck_6388_ == 0)
{
lean_object* v_unused_6389_; 
v_unused_6389_ = lean_ctor_get(v_b_6373_, 1);
lean_dec(v_unused_6389_);
v___x_6377_ = v_b_6373_;
v_isShared_6378_ = v_isSharedCheck_6388_;
goto v_resetjp_6376_;
}
else
{
lean_inc(v_fst_6375_);
lean_dec(v_b_6373_);
v___x_6377_ = lean_box(0);
v_isShared_6378_ = v_isSharedCheck_6388_;
goto v_resetjp_6376_;
}
v_resetjp_6376_:
{
lean_object* v___x_6379_; lean_object* v___x_6380_; lean_object* v___x_6381_; lean_object* v___x_6383_; 
v___x_6379_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6380_ = lean_array_push(v_fst_6375_, v___x_6379_);
v___x_6381_ = lean_box(v___x_6374_);
if (v_isShared_6378_ == 0)
{
lean_ctor_set(v___x_6377_, 1, v___x_6381_);
lean_ctor_set(v___x_6377_, 0, v___x_6380_);
v___x_6383_ = v___x_6377_;
goto v_reusejp_6382_;
}
else
{
lean_object* v_reuseFailAlloc_6387_; 
v_reuseFailAlloc_6387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6387_, 0, v___x_6380_);
lean_ctor_set(v_reuseFailAlloc_6387_, 1, v___x_6381_);
v___x_6383_ = v_reuseFailAlloc_6387_;
goto v_reusejp_6382_;
}
v_reusejp_6382_:
{
lean_object* v___x_6384_; lean_object* v___x_6385_; 
v___x_6384_ = lean_unsigned_to_nat(1u);
v___x_6385_ = lean_nat_add(v_a_6372_, v___x_6384_);
lean_dec(v_a_6372_);
v_a_6372_ = v___x_6385_;
v_b_6373_ = v___x_6383_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg___boxed(lean_object* v_upperBound_6390_, lean_object* v_a_6391_, lean_object* v_b_6392_){
_start:
{
lean_object* v_res_6393_; 
v_res_6393_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v_upperBound_6390_, v_a_6391_, v_b_6392_);
lean_dec(v_upperBound_6390_);
return v_res_6393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(lean_object* v_as_6394_, size_t v_i_6395_, size_t v_stop_6396_, lean_object* v_b_6397_){
_start:
{
lean_object* v___y_6399_; uint8_t v___x_6403_; 
v___x_6403_ = lean_usize_dec_eq(v_i_6395_, v_stop_6396_);
if (v___x_6403_ == 0)
{
lean_object* v___x_6404_; uint8_t v_placement_6405_; 
v___x_6404_ = lean_array_uget_borrowed(v_as_6394_, v_i_6395_);
v_placement_6405_ = lean_ctor_get_uint8(v___x_6404_, sizeof(void*)*3 + 1);
if (v_placement_6405_ == 0)
{
v___y_6399_ = v_b_6397_;
goto v___jp_6398_;
}
else
{
lean_object* v___x_6406_; 
lean_inc(v___x_6404_);
v___x_6406_ = lean_array_push(v_b_6397_, v___x_6404_);
v___y_6399_ = v___x_6406_;
goto v___jp_6398_;
}
}
else
{
return v_b_6397_;
}
v___jp_6398_:
{
size_t v___x_6400_; size_t v___x_6401_; 
v___x_6400_ = ((size_t)1ULL);
v___x_6401_ = lean_usize_add(v_i_6395_, v___x_6400_);
v_i_6395_ = v___x_6401_;
v_b_6397_ = v___y_6399_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8___boxed(lean_object* v_as_6407_, lean_object* v_i_6408_, lean_object* v_stop_6409_, lean_object* v_b_6410_){
_start:
{
size_t v_i_boxed_6411_; size_t v_stop_boxed_6412_; lean_object* v_res_6413_; 
v_i_boxed_6411_ = lean_unbox_usize(v_i_6408_);
lean_dec(v_i_6408_);
v_stop_boxed_6412_ = lean_unbox_usize(v_stop_6409_);
lean_dec(v_stop_6409_);
v_res_6413_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v_as_6407_, v_i_boxed_6411_, v_stop_boxed_6412_, v_b_6410_);
lean_dec_ref(v_as_6407_);
return v_res_6413_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(lean_object* v_comments_6420_, lean_object* v_whitespace_6421_, uint8_t v_isLeading_6422_){
_start:
{
lean_object* v___x_6423_; lean_object* v___x_6424_; lean_object* v___y_6426_; lean_object* v___y_6427_; lean_object* v___y_6428_; lean_object* v___y_6441_; lean_object* v___y_6442_; lean_object* v___y_6443_; lean_object* v___y_6444_; lean_object* v___x_6446_; uint8_t v___y_6448_; lean_object* v___y_6449_; lean_object* v___y_6450_; lean_object* v___y_6451_; uint8_t v___y_6457_; lean_object* v___y_6458_; lean_object* v___y_6459_; lean_object* v___y_6460_; lean_object* v___y_6464_; lean_object* v___y_6465_; lean_object* v___y_6466_; uint8_t v___y_6467_; lean_object* v___y_6471_; lean_object* v___x_6484_; uint8_t v___x_6485_; 
v___x_6423_ = l_Lean_Fmt_instInhabitedComment_default;
v___x_6424_ = lean_unsigned_to_nat(0u);
v___x_6446_ = lean_array_get_size(v_comments_6420_);
v___x_6484_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1));
v___x_6485_ = lean_nat_dec_lt(v___x_6424_, v___x_6446_);
if (v___x_6485_ == 0)
{
v___y_6471_ = v___x_6484_;
goto v___jp_6470_;
}
else
{
size_t v___x_6486_; size_t v___x_6487_; lean_object* v___x_6488_; 
v___x_6486_ = ((size_t)0ULL);
v___x_6487_ = lean_usize_of_nat(v___x_6446_);
v___x_6488_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v_comments_6420_, v___x_6486_, v___x_6487_, v___x_6484_);
v___y_6471_ = v___x_6488_;
goto v___jp_6470_;
}
v___jp_6425_:
{
lean_object* v___x_6429_; lean_object* v___x_6430_; lean_object* v_fst_6431_; lean_object* v_snd_6432_; lean_object* v___x_6434_; uint8_t v_isShared_6435_; uint8_t v_isSharedCheck_6439_; 
v___x_6429_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6429_, 0, v___y_6427_);
lean_ctor_set(v___x_6429_, 1, v___y_6426_);
v___x_6430_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v___y_6428_, v___x_6424_, v___x_6429_);
lean_dec(v___y_6428_);
v_fst_6431_ = lean_ctor_get(v___x_6430_, 0);
v_snd_6432_ = lean_ctor_get(v___x_6430_, 1);
v_isSharedCheck_6439_ = !lean_is_exclusive(v___x_6430_);
if (v_isSharedCheck_6439_ == 0)
{
v___x_6434_ = v___x_6430_;
v_isShared_6435_ = v_isSharedCheck_6439_;
goto v_resetjp_6433_;
}
else
{
lean_inc(v_snd_6432_);
lean_inc(v_fst_6431_);
lean_dec(v___x_6430_);
v___x_6434_ = lean_box(0);
v_isShared_6435_ = v_isSharedCheck_6439_;
goto v_resetjp_6433_;
}
v_resetjp_6433_:
{
lean_object* v___x_6437_; 
if (v_isShared_6435_ == 0)
{
v___x_6437_ = v___x_6434_;
goto v_reusejp_6436_;
}
else
{
lean_object* v_reuseFailAlloc_6438_; 
v_reuseFailAlloc_6438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6438_, 0, v_fst_6431_);
lean_ctor_set(v_reuseFailAlloc_6438_, 1, v_snd_6432_);
v___x_6437_ = v_reuseFailAlloc_6438_;
goto v_reusejp_6436_;
}
v_reusejp_6436_:
{
return v___x_6437_;
}
}
}
v___jp_6440_:
{
uint8_t v___x_6445_; 
v___x_6445_ = lean_nat_dec_le(v___y_6442_, v___y_6444_);
if (v___x_6445_ == 0)
{
lean_dec(v___y_6442_);
v___y_6426_ = v___y_6441_;
v___y_6427_ = v___y_6443_;
v___y_6428_ = v___y_6444_;
goto v___jp_6425_;
}
else
{
lean_dec(v___y_6444_);
v___y_6426_ = v___y_6441_;
v___y_6427_ = v___y_6443_;
v___y_6428_ = v___y_6442_;
goto v___jp_6425_;
}
}
v___jp_6447_:
{
uint8_t v___x_6452_; 
v___x_6452_ = lean_nat_dec_eq(v___x_6446_, v___x_6424_);
if (v___x_6452_ == 0)
{
if (v___y_6448_ == 0)
{
lean_object* v___x_6453_; 
v___x_6453_ = lean_unsigned_to_nat(1u);
v___y_6441_ = v___y_6449_;
v___y_6442_ = v___y_6451_;
v___y_6443_ = v___y_6450_;
v___y_6444_ = v___x_6453_;
goto v___jp_6440_;
}
else
{
lean_object* v___x_6454_; 
v___x_6454_ = lean_unsigned_to_nat(2u);
v___y_6441_ = v___y_6449_;
v___y_6442_ = v___y_6451_;
v___y_6443_ = v___y_6450_;
v___y_6444_ = v___x_6454_;
goto v___jp_6440_;
}
}
else
{
if (v_isLeading_6422_ == 0)
{
lean_object* v___x_6455_; 
v___x_6455_ = lean_unsigned_to_nat(2u);
v___y_6441_ = v___y_6449_;
v___y_6442_ = v___y_6451_;
v___y_6443_ = v___y_6450_;
v___y_6444_ = v___x_6455_;
goto v___jp_6440_;
}
else
{
v___y_6441_ = v___y_6449_;
v___y_6442_ = v___y_6451_;
v___y_6443_ = v___y_6450_;
v___y_6444_ = v___x_6424_;
goto v___jp_6440_;
}
}
}
v___jp_6456_:
{
if (v___y_6457_ == 0)
{
v___y_6448_ = v___y_6457_;
v___y_6449_ = v___y_6458_;
v___y_6450_ = v___y_6459_;
v___y_6451_ = v___y_6460_;
goto v___jp_6447_;
}
else
{
lean_object* v___x_6461_; uint8_t v___x_6462_; 
v___x_6461_ = lean_unsigned_to_nat(1u);
v___x_6462_ = lean_nat_dec_le(v___y_6460_, v___x_6461_);
if (v___x_6462_ == 0)
{
v___y_6448_ = v___y_6457_;
v___y_6449_ = v___y_6458_;
v___y_6450_ = v___y_6459_;
v___y_6451_ = v___y_6460_;
goto v___jp_6447_;
}
else
{
lean_dec(v___y_6460_);
v___y_6448_ = v___y_6457_;
v___y_6449_ = v___y_6458_;
v___y_6450_ = v___y_6459_;
v___y_6451_ = v___x_6461_;
goto v___jp_6447_;
}
}
}
v___jp_6463_:
{
lean_object* v___x_6468_; 
v___x_6468_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v___y_6465_, v___x_6446_);
lean_dec_ref(v___y_6465_);
if (!lean_is_scalar(v___x_6468_))
{
lean_object* v_val_6469_; 
v_val_6469_ = lean_ctor_get(v___x_6468_, 0);
lean_inc(v_val_6469_);
lean_dec_ref_known(v___x_6468_, 1);
v___y_6457_ = v___y_6467_;
v___y_6458_ = v___y_6464_;
v___y_6459_ = v___y_6466_;
v___y_6460_ = v_val_6469_;
goto v___jp_6456_;
}
else
{
v___y_6457_ = v___y_6467_;
v___y_6458_ = v___y_6464_;
v___y_6459_ = v___y_6466_;
v___y_6460_ = v___x_6424_;
goto v___jp_6456_;
}
}
v___jp_6470_:
{
lean_object* v_numNewlinesBeforeComments_6472_; uint8_t v_insertedAnyNewlines_6473_; lean_object* v___x_6474_; lean_object* v___x_6475_; lean_object* v_fst_6476_; lean_object* v_snd_6477_; uint8_t v___x_6478_; 
v_numNewlinesBeforeComments_6472_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_countNewlinesBeforeComments(v___y_6471_, v_whitespace_6421_);
lean_dec_ref(v___y_6471_);
v_insertedAnyNewlines_6473_ = 0;
v___x_6474_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__0));
v___x_6475_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v___x_6446_, v_comments_6420_, v_numNewlinesBeforeComments_6472_, v___x_6424_, v___x_6474_);
v_fst_6476_ = lean_ctor_get(v___x_6475_, 0);
lean_inc(v_fst_6476_);
v_snd_6477_ = lean_ctor_get(v___x_6475_, 1);
lean_inc(v_snd_6477_);
lean_dec_ref(v___x_6475_);
v___x_6478_ = lean_nat_dec_eq(v___x_6446_, v___x_6424_);
if (v___x_6478_ == 0)
{
lean_object* v___x_6479_; lean_object* v___x_6480_; lean_object* v___x_6481_; uint8_t v_kind_6482_; 
v___x_6479_ = lean_unsigned_to_nat(1u);
v___x_6480_ = lean_nat_sub(v___x_6446_, v___x_6479_);
v___x_6481_ = lean_array_get_borrowed(v___x_6423_, v_comments_6420_, v___x_6480_);
lean_dec(v___x_6480_);
v_kind_6482_ = lean_ctor_get_uint8(v___x_6481_, sizeof(void*)*3);
if (v_kind_6482_ == 1)
{
uint8_t v___x_6483_; 
v___x_6483_ = 1;
v___y_6464_ = v_snd_6477_;
v___y_6465_ = v_numNewlinesBeforeComments_6472_;
v___y_6466_ = v_fst_6476_;
v___y_6467_ = v___x_6483_;
goto v___jp_6463_;
}
else
{
v___y_6464_ = v_snd_6477_;
v___y_6465_ = v_numNewlinesBeforeComments_6472_;
v___y_6466_ = v_fst_6476_;
v___y_6467_ = v_insertedAnyNewlines_6473_;
goto v___jp_6463_;
}
}
else
{
v___y_6464_ = v_snd_6477_;
v___y_6465_ = v_numNewlinesBeforeComments_6472_;
v___y_6466_ = v_fst_6476_;
v___y_6467_ = v_insertedAnyNewlines_6473_;
goto v___jp_6463_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___boxed(lean_object* v_comments_6489_, lean_object* v_whitespace_6490_, lean_object* v_isLeading_6491_){
_start:
{
uint8_t v_isLeading_boxed_6492_; lean_object* v_res_6493_; 
v_isLeading_boxed_6492_ = lean_unbox(v_isLeading_6491_);
v_res_6493_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v_comments_6489_, v_whitespace_6490_, v_isLeading_boxed_6492_);
lean_dec_ref(v_whitespace_6490_);
lean_dec_ref(v_comments_6489_);
return v_res_6493_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1(lean_object* v_a_6494_, lean_object* v___x_6495_, lean_object* v___x_6496_, lean_object* v_inst_6497_, lean_object* v_R_6498_, lean_object* v_a_6499_, lean_object* v_b_6500_){
_start:
{
lean_object* v___x_6501_; 
v___x_6501_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___redArg(v_a_6494_, v___x_6495_, v___x_6496_, v_a_6499_, v_b_6500_);
return v___x_6501_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1___boxed(lean_object* v_a_6502_, lean_object* v___x_6503_, lean_object* v___x_6504_, lean_object* v_inst_6505_, lean_object* v_R_6506_, lean_object* v_a_6507_, lean_object* v_b_6508_){
_start:
{
lean_object* v_res_6509_; 
v_res_6509_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__1(v_a_6502_, v___x_6503_, v___x_6504_, v_inst_6505_, v_R_6506_, v_a_6507_, v_b_6508_);
lean_dec_ref(v___x_6503_);
return v_res_6509_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3(lean_object* v_as_6510_, size_t v_sz_6511_, size_t v_i_6512_, lean_object* v_bs_6513_){
_start:
{
lean_object* v___x_6514_; 
v___x_6514_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___redArg(v_sz_6511_, v_i_6512_, v_bs_6513_);
return v___x_6514_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3___boxed(lean_object* v_as_6515_, lean_object* v_sz_6516_, lean_object* v_i_6517_, lean_object* v_bs_6518_){
_start:
{
size_t v_sz_boxed_6519_; size_t v_i_boxed_6520_; lean_object* v_res_6521_; 
v_sz_boxed_6519_ = lean_unbox_usize(v_sz_6516_);
lean_dec(v_sz_6516_);
v_i_boxed_6520_ = lean_unbox_usize(v_i_6517_);
lean_dec(v_i_6517_);
v_res_6521_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__3(v_as_6515_, v_sz_boxed_6519_, v_i_boxed_6520_, v_bs_6518_);
lean_dec_ref(v_as_6515_);
return v_res_6521_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4(lean_object* v_upperBound_6522_, lean_object* v_next_6523_, lean_object* v_upperBound_6524_, lean_object* v_inst_6525_, lean_object* v_R_6526_, lean_object* v_a_6527_, lean_object* v_b_6528_, lean_object* v_c_6529_){
_start:
{
lean_object* v___x_6530_; 
v___x_6530_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg(v_upperBound_6522_, v_next_6523_, v_upperBound_6524_, v_a_6527_, v_b_6528_);
return v___x_6530_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___boxed(lean_object* v_upperBound_6531_, lean_object* v_next_6532_, lean_object* v_upperBound_6533_, lean_object* v_inst_6534_, lean_object* v_R_6535_, lean_object* v_a_6536_, lean_object* v_b_6537_, lean_object* v_c_6538_){
_start:
{
lean_object* v_res_6539_; 
v_res_6539_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4(v_upperBound_6531_, v_next_6532_, v_upperBound_6533_, v_inst_6534_, v_R_6535_, v_a_6536_, v_b_6537_, v_c_6538_);
lean_dec(v_upperBound_6533_);
lean_dec(v_next_6532_);
lean_dec(v_upperBound_6531_);
return v_res_6539_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5(lean_object* v_00_u03b2_6540_, lean_object* v_m_6541_, lean_object* v_a_6542_){
_start:
{
lean_object* v___x_6543_; 
v___x_6543_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___redArg(v_m_6541_, v_a_6542_);
return v___x_6543_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5___boxed(lean_object* v_00_u03b2_6544_, lean_object* v_m_6545_, lean_object* v_a_6546_){
_start:
{
lean_object* v_res_6547_; 
v_res_6547_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5(v_00_u03b2_6544_, v_m_6545_, v_a_6546_);
lean_dec(v_a_6546_);
lean_dec_ref(v_m_6545_);
return v_res_6547_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6(lean_object* v_upperBound_6548_, lean_object* v_inst_6549_, lean_object* v_R_6550_, lean_object* v_a_6551_, lean_object* v_b_6552_, lean_object* v_c_6553_){
_start:
{
lean_object* v___x_6554_; 
v___x_6554_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___redArg(v_upperBound_6548_, v_a_6551_, v_b_6552_);
return v___x_6554_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6___boxed(lean_object* v_upperBound_6555_, lean_object* v_inst_6556_, lean_object* v_R_6557_, lean_object* v_a_6558_, lean_object* v_b_6559_, lean_object* v_c_6560_){
_start:
{
lean_object* v_res_6561_; 
v_res_6561_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__6(v_upperBound_6555_, v_inst_6556_, v_R_6557_, v_a_6558_, v_b_6559_, v_c_6560_);
lean_dec(v_upperBound_6555_);
return v_res_6561_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7(lean_object* v_upperBound_6562_, lean_object* v_comments_6563_, lean_object* v_numNewlinesBeforeComments_6564_, lean_object* v_inst_6565_, lean_object* v_R_6566_, lean_object* v_a_6567_, lean_object* v_b_6568_, lean_object* v_c_6569_){
_start:
{
lean_object* v___x_6570_; 
v___x_6570_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___redArg(v_upperBound_6562_, v_comments_6563_, v_numNewlinesBeforeComments_6564_, v_a_6567_, v_b_6568_);
return v___x_6570_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7___boxed(lean_object* v_upperBound_6571_, lean_object* v_comments_6572_, lean_object* v_numNewlinesBeforeComments_6573_, lean_object* v_inst_6574_, lean_object* v_R_6575_, lean_object* v_a_6576_, lean_object* v_b_6577_, lean_object* v_c_6578_){
_start:
{
lean_object* v_res_6579_; 
v_res_6579_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__7(v_upperBound_6571_, v_comments_6572_, v_numNewlinesBeforeComments_6573_, v_inst_6574_, v_R_6575_, v_a_6576_, v_b_6577_, v_c_6578_);
lean_dec_ref(v_numNewlinesBeforeComments_6573_);
lean_dec_ref(v_comments_6572_);
lean_dec(v_upperBound_6571_);
return v_res_6579_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5(lean_object* v_00_u03b2_6580_, lean_object* v_a_6581_, lean_object* v_x_6582_){
_start:
{
lean_object* v___x_6583_; 
v___x_6583_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___redArg(v_a_6581_, v_x_6582_);
return v___x_6583_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5___boxed(lean_object* v_00_u03b2_6584_, lean_object* v_a_6585_, lean_object* v_x_6586_){
_start:
{
lean_object* v_res_6587_; 
v_res_6587_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__5_spec__5(v_00_u03b2_6584_, v_a_6585_, v_x_6586_);
lean_dec(v_x_6586_);
lean_dec(v_a_6585_);
return v_res_6587_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0(lean_object* v_leadingTk_6590_, lean_object* v_leading_6591_, lean_object* v___y_6592_, lean_object* v___y_6593_){
_start:
{
uint8_t v___x_6600_; lean_object* v___x_6601_; 
v___x_6600_ = 0;
v___x_6601_ = l_Lean_Syntax_getRange_x3f(v_leadingTk_6590_, v___x_6600_);
if (lean_obj_tag(v___x_6601_) == 1)
{
lean_object* v_val_6602_; lean_object* v_str_6603_; lean_object* v_startPos_6604_; lean_object* v_stopPos_6605_; lean_object* v___x_6607_; uint8_t v_isShared_6608_; uint8_t v_isSharedCheck_6628_; 
v_val_6602_ = lean_ctor_get(v___x_6601_, 0);
lean_inc(v_val_6602_);
lean_dec_ref_known(v___x_6601_, 1);
v_str_6603_ = lean_ctor_get(v_leading_6591_, 0);
v_startPos_6604_ = lean_ctor_get(v_leading_6591_, 1);
v_stopPos_6605_ = lean_ctor_get(v_leading_6591_, 2);
v_isSharedCheck_6628_ = !lean_is_exclusive(v_leading_6591_);
if (v_isSharedCheck_6628_ == 0)
{
v___x_6607_ = v_leading_6591_;
v_isShared_6608_ = v_isSharedCheck_6628_;
goto v_resetjp_6606_;
}
else
{
lean_inc(v_stopPos_6605_);
lean_inc(v_startPos_6604_);
lean_inc(v_str_6603_);
lean_dec(v_leading_6591_);
v___x_6607_ = lean_box(0);
v_isShared_6608_ = v_isSharedCheck_6628_;
goto v_resetjp_6606_;
}
v_resetjp_6606_:
{
uint8_t v___x_6609_; 
v___x_6609_ = lean_string_is_valid_pos(v_str_6603_, v_startPos_6604_);
if (v___x_6609_ == 0)
{
lean_del_object(v___x_6607_);
lean_dec(v_stopPos_6605_);
lean_dec(v_startPos_6604_);
lean_dec_ref(v_str_6603_);
lean_dec(v_val_6602_);
goto v___jp_6594_;
}
else
{
uint8_t v___x_6610_; 
v___x_6610_ = lean_string_is_valid_pos(v_str_6603_, v_stopPos_6605_);
if (v___x_6610_ == 0)
{
lean_del_object(v___x_6607_);
lean_dec(v_stopPos_6605_);
lean_dec(v_startPos_6604_);
lean_dec_ref(v_str_6603_);
lean_dec(v_val_6602_);
goto v___jp_6594_;
}
else
{
uint8_t v___x_6611_; 
v___x_6611_ = lean_nat_dec_le(v_startPos_6604_, v_stopPos_6605_);
if (v___x_6611_ == 0)
{
lean_del_object(v___x_6607_);
lean_dec(v_stopPos_6605_);
lean_dec(v_startPos_6604_);
lean_dec_ref(v_str_6603_);
lean_dec(v_val_6602_);
goto v___jp_6594_;
}
else
{
lean_object* v_lineInfos_6612_; lean_object* v___x_6614_; 
lean_dec(v_leadingTk_6590_);
v_lineInfos_6612_ = lean_ctor_get(v___y_6592_, 4);
if (v_isShared_6608_ == 0)
{
v___x_6614_ = v___x_6607_;
goto v_reusejp_6613_;
}
else
{
lean_object* v_reuseFailAlloc_6627_; 
v_reuseFailAlloc_6627_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6627_, 0, v_str_6603_);
lean_ctor_set(v_reuseFailAlloc_6627_, 1, v_startPos_6604_);
lean_ctor_set(v_reuseFailAlloc_6627_, 2, v_stopPos_6605_);
v___x_6614_ = v_reuseFailAlloc_6627_;
goto v_reusejp_6613_;
}
v_reusejp_6613_:
{
uint8_t v___x_6615_; lean_object* v___x_6616_; lean_object* v___x_6617_; lean_object* v_fst_6618_; lean_object* v___x_6620_; uint8_t v_isShared_6621_; uint8_t v_isSharedCheck_6625_; 
v___x_6615_ = 0;
lean_inc_ref(v___x_6614_);
v___x_6616_ = l_Lean_Fmt_parseComments(v_lineInfos_6612_, v_val_6602_, v___x_6615_, v___x_6614_);
v___x_6617_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v___x_6616_, v___x_6614_, v___x_6611_);
lean_dec_ref(v___x_6614_);
lean_dec_ref(v___x_6616_);
v_fst_6618_ = lean_ctor_get(v___x_6617_, 0);
v_isSharedCheck_6625_ = !lean_is_exclusive(v___x_6617_);
if (v_isSharedCheck_6625_ == 0)
{
lean_object* v_unused_6626_; 
v_unused_6626_ = lean_ctor_get(v___x_6617_, 1);
lean_dec(v_unused_6626_);
v___x_6620_ = v___x_6617_;
v_isShared_6621_ = v_isSharedCheck_6625_;
goto v_resetjp_6619_;
}
else
{
lean_inc(v_fst_6618_);
lean_dec(v___x_6617_);
v___x_6620_ = lean_box(0);
v_isShared_6621_ = v_isSharedCheck_6625_;
goto v_resetjp_6619_;
}
v_resetjp_6619_:
{
lean_object* v___x_6623_; 
if (v_isShared_6621_ == 0)
{
lean_ctor_set(v___x_6620_, 1, v___y_6593_);
v___x_6623_ = v___x_6620_;
goto v_reusejp_6622_;
}
else
{
lean_object* v_reuseFailAlloc_6624_; 
v_reuseFailAlloc_6624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6624_, 0, v_fst_6618_);
lean_ctor_set(v_reuseFailAlloc_6624_, 1, v___y_6593_);
v___x_6623_ = v_reuseFailAlloc_6624_;
goto v_reusejp_6622_;
}
v_reusejp_6622_:
{
return v___x_6623_;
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
lean_object* v___x_6629_; lean_object* v___x_6630_; lean_object* v___x_6631_; lean_object* v___x_6632_; lean_object* v___x_6633_; 
lean_dec(v___x_6601_);
lean_dec_ref(v_leading_6591_);
v___x_6629_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0));
v___x_6630_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1));
v___x_6631_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6631_, 0, v_leadingTk_6590_);
lean_ctor_set(v___x_6631_, 1, v___x_6629_);
lean_ctor_set(v___x_6631_, 2, v___x_6630_);
v___x_6632_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6632_, 0, v___x_6631_);
v___x_6633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6633_, 0, v___x_6632_);
lean_ctor_set(v___x_6633_, 1, v___y_6593_);
return v___x_6633_;
}
v___jp_6594_:
{
lean_object* v___x_6595_; lean_object* v___x_6596_; lean_object* v___x_6597_; lean_object* v___x_6598_; lean_object* v___x_6599_; 
v___x_6595_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_6596_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_6597_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6597_, 0, v_leadingTk_6590_);
lean_ctor_set(v___x_6597_, 1, v___x_6595_);
lean_ctor_set(v___x_6597_, 2, v___x_6596_);
v___x_6598_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6598_, 0, v___x_6597_);
v___x_6599_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6599_, 0, v___x_6598_);
lean_ctor_set(v___x_6599_, 1, v___y_6593_);
return v___x_6599_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___boxed(lean_object* v_leadingTk_6634_, lean_object* v_leading_6635_, lean_object* v___y_6636_, lean_object* v___y_6637_){
_start:
{
lean_object* v_res_6638_; 
v_res_6638_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0(v_leadingTk_6634_, v_leading_6635_, v___y_6636_, v___y_6637_);
lean_dec_ref(v___y_6636_);
return v_res_6638_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments(lean_object* v_stx_6640_, lean_object* v_a_6641_, lean_object* v_a_6642_){
_start:
{
lean_object* v___f_6643_; lean_object* v___x_6644_; 
v___f_6643_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___closed__0));
v___x_6644_ = l_Lean_Fmt_fmtLeadingWhitespace(v_stx_6640_, v___f_6643_, v_a_6641_, v_a_6642_);
return v___x_6644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___boxed(lean_object* v_stx_6645_, lean_object* v_a_6646_, lean_object* v_a_6647_){
_start:
{
lean_object* v_res_6648_; 
v_res_6648_ = l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments(v_stx_6645_, v_a_6646_, v_a_6647_);
lean_dec_ref(v_a_6646_);
return v_res_6648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0(uint8_t v_atleastOneNewline_6649_, lean_object* v_trailingTk_6650_, lean_object* v_trailing_6651_, lean_object* v___y_6652_, lean_object* v___y_6653_){
_start:
{
uint8_t v___x_6660_; lean_object* v___x_6661_; 
v___x_6660_ = 0;
v___x_6661_ = l_Lean_Syntax_getRange_x3f(v_trailingTk_6650_, v___x_6660_);
if (lean_obj_tag(v___x_6661_) == 1)
{
lean_object* v_val_6662_; lean_object* v_str_6663_; lean_object* v_startPos_6664_; lean_object* v_stopPos_6665_; lean_object* v___x_6667_; uint8_t v_isShared_6668_; uint8_t v_isSharedCheck_6719_; 
v_val_6662_ = lean_ctor_get(v___x_6661_, 0);
lean_inc(v_val_6662_);
lean_dec_ref_known(v___x_6661_, 1);
v_str_6663_ = lean_ctor_get(v_trailing_6651_, 0);
v_startPos_6664_ = lean_ctor_get(v_trailing_6651_, 1);
v_stopPos_6665_ = lean_ctor_get(v_trailing_6651_, 2);
v_isSharedCheck_6719_ = !lean_is_exclusive(v_trailing_6651_);
if (v_isSharedCheck_6719_ == 0)
{
v___x_6667_ = v_trailing_6651_;
v_isShared_6668_ = v_isSharedCheck_6719_;
goto v_resetjp_6666_;
}
else
{
lean_inc(v_stopPos_6665_);
lean_inc(v_startPos_6664_);
lean_inc(v_str_6663_);
lean_dec(v_trailing_6651_);
v___x_6667_ = lean_box(0);
v_isShared_6668_ = v_isSharedCheck_6719_;
goto v_resetjp_6666_;
}
v_resetjp_6666_:
{
uint8_t v___x_6669_; 
v___x_6669_ = lean_string_is_valid_pos(v_str_6663_, v_startPos_6664_);
if (v___x_6669_ == 0)
{
lean_del_object(v___x_6667_);
lean_dec(v_stopPos_6665_);
lean_dec(v_startPos_6664_);
lean_dec_ref(v_str_6663_);
lean_dec(v_val_6662_);
goto v___jp_6654_;
}
else
{
uint8_t v___x_6670_; 
v___x_6670_ = lean_string_is_valid_pos(v_str_6663_, v_stopPos_6665_);
if (v___x_6670_ == 0)
{
lean_del_object(v___x_6667_);
lean_dec(v_stopPos_6665_);
lean_dec(v_startPos_6664_);
lean_dec_ref(v_str_6663_);
lean_dec(v_val_6662_);
goto v___jp_6654_;
}
else
{
uint8_t v___x_6671_; 
v___x_6671_ = lean_nat_dec_le(v_startPos_6664_, v_stopPos_6665_);
if (v___x_6671_ == 0)
{
lean_del_object(v___x_6667_);
lean_dec(v_stopPos_6665_);
lean_dec(v_startPos_6664_);
lean_dec_ref(v_str_6663_);
lean_dec(v_val_6662_);
goto v___jp_6654_;
}
else
{
lean_object* v_lineInfos_6672_; lean_object* v___x_6674_; 
lean_dec(v_trailingTk_6650_);
v_lineInfos_6672_ = lean_ctor_get(v___y_6652_, 4);
if (v_isShared_6668_ == 0)
{
v___x_6674_ = v___x_6667_;
goto v_reusejp_6673_;
}
else
{
lean_object* v_reuseFailAlloc_6718_; 
v_reuseFailAlloc_6718_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_6718_, 0, v_str_6663_);
lean_ctor_set(v_reuseFailAlloc_6718_, 1, v_startPos_6664_);
lean_ctor_set(v_reuseFailAlloc_6718_, 2, v_stopPos_6665_);
v___x_6674_ = v_reuseFailAlloc_6718_;
goto v_reusejp_6673_;
}
v_reusejp_6673_:
{
lean_object* v___y_6676_; uint8_t v___x_6709_; lean_object* v___x_6710_; lean_object* v___x_6711_; lean_object* v___x_6712_; lean_object* v___x_6713_; uint8_t v___x_6714_; 
v___x_6709_ = 1;
lean_inc_ref(v___x_6674_);
v___x_6710_ = l_Lean_Fmt_parseComments(v_lineInfos_6672_, v_val_6662_, v___x_6709_, v___x_6674_);
v___x_6711_ = lean_unsigned_to_nat(0u);
v___x_6712_ = lean_array_get_size(v___x_6710_);
v___x_6713_ = ((lean_object*)(l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines___closed__1));
v___x_6714_ = lean_nat_dec_lt(v___x_6711_, v___x_6712_);
if (v___x_6714_ == 0)
{
lean_dec_ref(v___x_6710_);
v___y_6676_ = v___x_6713_;
goto v___jp_6675_;
}
else
{
size_t v___x_6715_; size_t v___x_6716_; lean_object* v___x_6717_; 
v___x_6715_ = ((size_t)0ULL);
v___x_6716_ = lean_usize_of_nat(v___x_6712_);
v___x_6717_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__8(v___x_6710_, v___x_6715_, v___x_6716_, v___x_6713_);
lean_dec_ref(v___x_6710_);
v___y_6676_ = v___x_6717_;
goto v___jp_6675_;
}
v___jp_6675_:
{
lean_object* v___x_6677_; lean_object* v_snd_6678_; uint8_t v___x_6679_; 
v___x_6677_ = l___private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines(v___y_6676_, v___x_6674_, v___x_6660_);
lean_dec_ref(v___x_6674_);
lean_dec_ref(v___y_6676_);
v_snd_6678_ = lean_ctor_get(v___x_6677_, 1);
v___x_6679_ = lean_unbox(v_snd_6678_);
if (v___x_6679_ == 0)
{
if (v_atleastOneNewline_6649_ == 0)
{
lean_object* v_fst_6680_; lean_object* v___x_6682_; uint8_t v_isShared_6683_; uint8_t v_isSharedCheck_6687_; 
v_fst_6680_ = lean_ctor_get(v___x_6677_, 0);
v_isSharedCheck_6687_ = !lean_is_exclusive(v___x_6677_);
if (v_isSharedCheck_6687_ == 0)
{
lean_object* v_unused_6688_; 
v_unused_6688_ = lean_ctor_get(v___x_6677_, 1);
lean_dec(v_unused_6688_);
v___x_6682_ = v___x_6677_;
v_isShared_6683_ = v_isSharedCheck_6687_;
goto v_resetjp_6681_;
}
else
{
lean_inc(v_fst_6680_);
lean_dec(v___x_6677_);
v___x_6682_ = lean_box(0);
v_isShared_6683_ = v_isSharedCheck_6687_;
goto v_resetjp_6681_;
}
v_resetjp_6681_:
{
lean_object* v___x_6685_; 
if (v_isShared_6683_ == 0)
{
lean_ctor_set(v___x_6682_, 1, v___y_6653_);
v___x_6685_ = v___x_6682_;
goto v_reusejp_6684_;
}
else
{
lean_object* v_reuseFailAlloc_6686_; 
v_reuseFailAlloc_6686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6686_, 0, v_fst_6680_);
lean_ctor_set(v_reuseFailAlloc_6686_, 1, v___y_6653_);
v___x_6685_ = v_reuseFailAlloc_6686_;
goto v_reusejp_6684_;
}
v_reusejp_6684_:
{
return v___x_6685_;
}
}
}
else
{
lean_object* v_fst_6689_; lean_object* v___x_6691_; uint8_t v_isShared_6692_; uint8_t v_isSharedCheck_6698_; 
v_fst_6689_ = lean_ctor_get(v___x_6677_, 0);
v_isSharedCheck_6698_ = !lean_is_exclusive(v___x_6677_);
if (v_isSharedCheck_6698_ == 0)
{
lean_object* v_unused_6699_; 
v_unused_6699_ = lean_ctor_get(v___x_6677_, 1);
lean_dec(v_unused_6699_);
v___x_6691_ = v___x_6677_;
v_isShared_6692_ = v_isSharedCheck_6698_;
goto v_resetjp_6690_;
}
else
{
lean_inc(v_fst_6689_);
lean_dec(v___x_6677_);
v___x_6691_ = lean_box(0);
v_isShared_6692_ = v_isSharedCheck_6698_;
goto v_resetjp_6690_;
}
v_resetjp_6690_:
{
lean_object* v___x_6693_; lean_object* v___x_6694_; lean_object* v___x_6696_; 
v___x_6693_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Fmt_FmtM_Basic_0__Lean_Fmt_fmtCommentsWithRetainedNewlines_spec__4___redArg___closed__0);
v___x_6694_ = lean_array_push(v_fst_6689_, v___x_6693_);
if (v_isShared_6692_ == 0)
{
lean_ctor_set(v___x_6691_, 1, v___y_6653_);
lean_ctor_set(v___x_6691_, 0, v___x_6694_);
v___x_6696_ = v___x_6691_;
goto v_reusejp_6695_;
}
else
{
lean_object* v_reuseFailAlloc_6697_; 
v_reuseFailAlloc_6697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6697_, 0, v___x_6694_);
lean_ctor_set(v_reuseFailAlloc_6697_, 1, v___y_6653_);
v___x_6696_ = v_reuseFailAlloc_6697_;
goto v_reusejp_6695_;
}
v_reusejp_6695_:
{
return v___x_6696_;
}
}
}
}
else
{
lean_object* v_fst_6700_; lean_object* v___x_6702_; uint8_t v_isShared_6703_; uint8_t v_isSharedCheck_6707_; 
v_fst_6700_ = lean_ctor_get(v___x_6677_, 0);
v_isSharedCheck_6707_ = !lean_is_exclusive(v___x_6677_);
if (v_isSharedCheck_6707_ == 0)
{
lean_object* v_unused_6708_; 
v_unused_6708_ = lean_ctor_get(v___x_6677_, 1);
lean_dec(v_unused_6708_);
v___x_6702_ = v___x_6677_;
v_isShared_6703_ = v_isSharedCheck_6707_;
goto v_resetjp_6701_;
}
else
{
lean_inc(v_fst_6700_);
lean_dec(v___x_6677_);
v___x_6702_ = lean_box(0);
v_isShared_6703_ = v_isSharedCheck_6707_;
goto v_resetjp_6701_;
}
v_resetjp_6701_:
{
lean_object* v___x_6705_; 
if (v_isShared_6703_ == 0)
{
lean_ctor_set(v___x_6702_, 1, v___y_6653_);
v___x_6705_ = v___x_6702_;
goto v_reusejp_6704_;
}
else
{
lean_object* v_reuseFailAlloc_6706_; 
v_reuseFailAlloc_6706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6706_, 0, v_fst_6700_);
lean_ctor_set(v_reuseFailAlloc_6706_, 1, v___y_6653_);
v___x_6705_ = v_reuseFailAlloc_6706_;
goto v_reusejp_6704_;
}
v_reusejp_6704_:
{
return v___x_6705_;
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
lean_object* v___x_6720_; lean_object* v___x_6721_; lean_object* v___x_6722_; lean_object* v___x_6723_; lean_object* v___x_6724_; 
lean_dec(v___x_6661_);
lean_dec_ref(v_trailing_6651_);
v___x_6720_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__0));
v___x_6721_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlinesAndComments___lam__0___closed__1));
v___x_6722_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6722_, 0, v_trailingTk_6650_);
lean_ctor_set(v___x_6722_, 1, v___x_6720_);
lean_ctor_set(v___x_6722_, 2, v___x_6721_);
v___x_6723_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6723_, 0, v___x_6722_);
v___x_6724_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6724_, 0, v___x_6723_);
lean_ctor_set(v___x_6724_, 1, v___y_6653_);
return v___x_6724_;
}
v___jp_6654_:
{
lean_object* v___x_6655_; lean_object* v___x_6656_; lean_object* v___x_6657_; lean_object* v___x_6658_; lean_object* v___x_6659_; 
v___x_6655_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__0));
v___x_6656_ = ((lean_object*)(l_Lean_Fmt_fmtLeadingWithRetainedNewlines___lam__0___closed__1));
v___x_6657_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_6657_, 0, v_trailingTk_6650_);
lean_ctor_set(v___x_6657_, 1, v___x_6655_);
lean_ctor_set(v___x_6657_, 2, v___x_6656_);
v___x_6658_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_6658_, 0, v___x_6657_);
v___x_6659_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_6659_, 0, v___x_6658_);
lean_ctor_set(v___x_6659_, 1, v___y_6653_);
return v___x_6659_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0___boxed(lean_object* v_atleastOneNewline_6725_, lean_object* v_trailingTk_6726_, lean_object* v_trailing_6727_, lean_object* v___y_6728_, lean_object* v___y_6729_){
_start:
{
uint8_t v_atleastOneNewline_boxed_6730_; lean_object* v_res_6731_; 
v_atleastOneNewline_boxed_6730_ = lean_unbox(v_atleastOneNewline_6725_);
v_res_6731_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0(v_atleastOneNewline_boxed_6730_, v_trailingTk_6726_, v_trailing_6727_, v___y_6728_, v___y_6729_);
lean_dec_ref(v___y_6728_);
return v_res_6731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(lean_object* v_stx_6732_, uint8_t v_atleastOneNewline_6733_, lean_object* v_a_6734_, lean_object* v_a_6735_){
_start:
{
lean_object* v___x_6736_; lean_object* v___f_6737_; lean_object* v___x_6738_; 
v___x_6736_ = lean_box(v_atleastOneNewline_6733_);
v___f_6737_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___lam__0___boxed), 5, 1);
lean_closure_set(v___f_6737_, 0, v___x_6736_);
v___x_6738_ = l_Lean_Fmt_fmtTrailingWhitespace(v_stx_6732_, v___f_6737_, v_a_6734_, v_a_6735_);
return v___x_6738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments___boxed(lean_object* v_stx_6739_, lean_object* v_atleastOneNewline_6740_, lean_object* v_a_6741_, lean_object* v_a_6742_){
_start:
{
uint8_t v_atleastOneNewline_boxed_6743_; lean_object* v_res_6744_; 
v_atleastOneNewline_boxed_6743_ = lean_unbox(v_atleastOneNewline_6740_);
v_res_6744_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v_stx_6739_, v_atleastOneNewline_boxed_6743_, v_a_6741_, v_a_6742_);
lean_dec_ref(v_a_6741_);
return v_res_6744_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(lean_object* v_upperBound_6745_, lean_object* v_stxs_6746_, lean_object* v_f_6747_, lean_object* v___x_6748_, lean_object* v_a_6749_, lean_object* v_b_6750_, lean_object* v___y_6751_, lean_object* v___y_6752_){
_start:
{
uint8_t v___x_6753_; 
v___x_6753_ = lean_nat_dec_lt(v_a_6749_, v_upperBound_6745_);
if (v___x_6753_ == 0)
{
lean_object* v___x_6754_; 
lean_dec(v_a_6749_);
lean_dec_ref(v_f_6747_);
v___x_6754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6754_, 0, v_b_6750_);
lean_ctor_set(v___x_6754_, 1, v___y_6752_);
return v___x_6754_;
}
else
{
lean_object* v___x_6755_; lean_object* v___x_6756_; 
v___x_6755_ = lean_array_fget_borrowed(v_stxs_6746_, v_a_6749_);
lean_inc_ref(v_f_6747_);
lean_inc_ref(v___y_6751_);
lean_inc(v___x_6755_);
v___x_6756_ = lean_apply_3(v_f_6747_, v___x_6755_, v___y_6751_, v___y_6752_);
if (lean_ptr_tag(v___x_6756_) == 0)
{
lean_object* v_a_6757_; lean_object* v_a_6758_; lean_object* v___x_6759_; lean_object* v___y_6761_; lean_object* v___x_6786_; uint8_t v___x_6787_; 
v_a_6757_ = lean_ctor_get(v___x_6756_, 0);
lean_inc(v_a_6757_);
v_a_6758_ = lean_ctor_get(v___x_6756_, 1);
lean_inc(v_a_6758_);
lean_dec_ref_known(v___x_6756_, 2);
v___x_6759_ = lean_unsigned_to_nat(1u);
v___x_6786_ = lean_nat_sub(v___x_6748_, v___x_6759_);
v___x_6787_ = lean_nat_dec_lt(v_a_6749_, v___x_6786_);
lean_dec(v___x_6786_);
if (v___x_6787_ == 0)
{
lean_object* v___x_6788_; lean_object* v___x_6789_; 
v___x_6788_ = l_Lean_Fmt_TaggedDoc_empty;
v___x_6789_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_6750_, v_a_6757_, v___x_6788_, v___y_6751_, v_a_6758_);
v___y_6761_ = v___x_6789_;
goto v___jp_6760_;
}
else
{
lean_object* v___x_6790_; 
lean_inc(v___x_6755_);
v___x_6790_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v___x_6755_, v___x_6787_, v___y_6751_, v_a_6758_);
if (lean_ptr_tag(v___x_6790_) == 0)
{
lean_object* v_a_6791_; lean_object* v_a_6792_; lean_object* v___x_6793_; 
v_a_6791_ = lean_ctor_get(v___x_6790_, 0);
lean_inc(v_a_6791_);
v_a_6792_ = lean_ctor_get(v___x_6790_, 1);
lean_inc(v_a_6792_);
lean_dec_ref_known(v___x_6790_, 2);
v___x_6793_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines_spec__0___redArg___lam__0(v_b_6750_, v_a_6757_, v_a_6791_, v___y_6751_, v_a_6792_);
v___y_6761_ = v___x_6793_;
goto v___jp_6760_;
}
else
{
lean_object* v_a_6794_; lean_object* v_a_6795_; lean_object* v___x_6797_; uint8_t v_isShared_6798_; uint8_t v_isSharedCheck_6802_; 
lean_dec(v_a_6757_);
lean_dec_ref(v_b_6750_);
lean_dec(v_a_6749_);
lean_dec_ref(v_f_6747_);
v_a_6794_ = lean_ctor_get(v___x_6790_, 0);
v_a_6795_ = lean_ctor_get(v___x_6790_, 1);
v_isSharedCheck_6802_ = !lean_is_exclusive(v___x_6790_);
if (v_isSharedCheck_6802_ == 0)
{
v___x_6797_ = v___x_6790_;
v_isShared_6798_ = v_isSharedCheck_6802_;
goto v_resetjp_6796_;
}
else
{
lean_inc(v_a_6795_);
lean_inc(v_a_6794_);
lean_dec(v___x_6790_);
v___x_6797_ = lean_box(0);
v_isShared_6798_ = v_isSharedCheck_6802_;
goto v_resetjp_6796_;
}
v_resetjp_6796_:
{
lean_object* v___x_6800_; 
if (v_isShared_6798_ == 0)
{
v___x_6800_ = v___x_6797_;
goto v_reusejp_6799_;
}
else
{
lean_object* v_reuseFailAlloc_6801_; 
v_reuseFailAlloc_6801_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6801_, 0, v_a_6794_);
lean_ctor_set(v_reuseFailAlloc_6801_, 1, v_a_6795_);
v___x_6800_ = v_reuseFailAlloc_6801_;
goto v_reusejp_6799_;
}
v_reusejp_6799_:
{
return v___x_6800_;
}
}
}
}
v___jp_6760_:
{
if (lean_ptr_tag(v___y_6761_) == 0)
{
lean_object* v_a_6762_; 
v_a_6762_ = lean_ctor_get(v___y_6761_, 0);
lean_inc(v_a_6762_);
if (lean_obj_tag(v_a_6762_) == 0)
{
lean_object* v_a_6763_; lean_object* v___x_6765_; uint8_t v_isShared_6766_; uint8_t v_isSharedCheck_6771_; 
lean_dec(v_a_6749_);
lean_dec_ref(v_f_6747_);
v_a_6763_ = lean_ctor_get(v___y_6761_, 1);
v_isSharedCheck_6771_ = !lean_is_exclusive(v___y_6761_);
if (v_isSharedCheck_6771_ == 0)
{
lean_object* v_unused_6772_; 
v_unused_6772_ = lean_ctor_get(v___y_6761_, 0);
lean_dec(v_unused_6772_);
v___x_6765_ = v___y_6761_;
v_isShared_6766_ = v_isSharedCheck_6771_;
goto v_resetjp_6764_;
}
else
{
lean_inc(v_a_6763_);
lean_dec(v___y_6761_);
v___x_6765_ = lean_box(0);
v_isShared_6766_ = v_isSharedCheck_6771_;
goto v_resetjp_6764_;
}
v_resetjp_6764_:
{
lean_object* v_a_6767_; lean_object* v___x_6769_; 
v_a_6767_ = lean_ctor_get(v_a_6762_, 0);
lean_inc(v_a_6767_);
lean_dec_ref_known(v_a_6762_, 1);
if (v_isShared_6766_ == 0)
{
lean_ctor_set(v___x_6765_, 0, v_a_6767_);
v___x_6769_ = v___x_6765_;
goto v_reusejp_6768_;
}
else
{
lean_object* v_reuseFailAlloc_6770_; 
v_reuseFailAlloc_6770_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6770_, 0, v_a_6767_);
lean_ctor_set(v_reuseFailAlloc_6770_, 1, v_a_6763_);
v___x_6769_ = v_reuseFailAlloc_6770_;
goto v_reusejp_6768_;
}
v_reusejp_6768_:
{
return v___x_6769_;
}
}
}
else
{
lean_object* v_a_6773_; lean_object* v_a_6774_; lean_object* v___x_6775_; 
v_a_6773_ = lean_ctor_get(v___y_6761_, 1);
lean_inc(v_a_6773_);
lean_dec_ref_known(v___y_6761_, 2);
v_a_6774_ = lean_ctor_get(v_a_6762_, 0);
lean_inc(v_a_6774_);
lean_dec_ref_known(v_a_6762_, 1);
v___x_6775_ = lean_nat_add(v_a_6749_, v___x_6759_);
lean_dec(v_a_6749_);
v_a_6749_ = v___x_6775_;
v_b_6750_ = v_a_6774_;
v___y_6752_ = v_a_6773_;
goto _start;
}
}
else
{
lean_object* v_a_6777_; lean_object* v_a_6778_; lean_object* v___x_6780_; uint8_t v_isShared_6781_; uint8_t v_isSharedCheck_6785_; 
lean_dec(v_a_6749_);
lean_dec_ref(v_f_6747_);
v_a_6777_ = lean_ctor_get(v___y_6761_, 0);
v_a_6778_ = lean_ctor_get(v___y_6761_, 1);
v_isSharedCheck_6785_ = !lean_is_exclusive(v___y_6761_);
if (v_isSharedCheck_6785_ == 0)
{
v___x_6780_ = v___y_6761_;
v_isShared_6781_ = v_isSharedCheck_6785_;
goto v_resetjp_6779_;
}
else
{
lean_inc(v_a_6778_);
lean_inc(v_a_6777_);
lean_dec(v___y_6761_);
v___x_6780_ = lean_box(0);
v_isShared_6781_ = v_isSharedCheck_6785_;
goto v_resetjp_6779_;
}
v_resetjp_6779_:
{
lean_object* v___x_6783_; 
if (v_isShared_6781_ == 0)
{
v___x_6783_ = v___x_6780_;
goto v_reusejp_6782_;
}
else
{
lean_object* v_reuseFailAlloc_6784_; 
v_reuseFailAlloc_6784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6784_, 0, v_a_6777_);
lean_ctor_set(v_reuseFailAlloc_6784_, 1, v_a_6778_);
v___x_6783_ = v_reuseFailAlloc_6784_;
goto v_reusejp_6782_;
}
v_reusejp_6782_:
{
return v___x_6783_;
}
}
}
}
}
else
{
lean_object* v_a_6803_; lean_object* v_a_6804_; lean_object* v___x_6806_; uint8_t v_isShared_6807_; uint8_t v_isSharedCheck_6811_; 
lean_dec_ref(v_b_6750_);
lean_dec(v_a_6749_);
lean_dec_ref(v_f_6747_);
v_a_6803_ = lean_ctor_get(v___x_6756_, 0);
v_a_6804_ = lean_ctor_get(v___x_6756_, 1);
v_isSharedCheck_6811_ = !lean_is_exclusive(v___x_6756_);
if (v_isSharedCheck_6811_ == 0)
{
v___x_6806_ = v___x_6756_;
v_isShared_6807_ = v_isSharedCheck_6811_;
goto v_resetjp_6805_;
}
else
{
lean_inc(v_a_6804_);
lean_inc(v_a_6803_);
lean_dec(v___x_6756_);
v___x_6806_ = lean_box(0);
v_isShared_6807_ = v_isSharedCheck_6811_;
goto v_resetjp_6805_;
}
v_resetjp_6805_:
{
lean_object* v___x_6809_; 
if (v_isShared_6807_ == 0)
{
v___x_6809_ = v___x_6806_;
goto v_reusejp_6808_;
}
else
{
lean_object* v_reuseFailAlloc_6810_; 
v_reuseFailAlloc_6810_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6810_, 0, v_a_6803_);
lean_ctor_set(v_reuseFailAlloc_6810_, 1, v_a_6804_);
v___x_6809_ = v_reuseFailAlloc_6810_;
goto v_reusejp_6808_;
}
v_reusejp_6808_:
{
return v___x_6809_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg___boxed(lean_object* v_upperBound_6812_, lean_object* v_stxs_6813_, lean_object* v_f_6814_, lean_object* v___x_6815_, lean_object* v_a_6816_, lean_object* v_b_6817_, lean_object* v___y_6818_, lean_object* v___y_6819_){
_start:
{
lean_object* v_res_6820_; 
v_res_6820_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v_upperBound_6812_, v_stxs_6813_, v_f_6814_, v___x_6815_, v_a_6816_, v_b_6817_, v___y_6818_, v___y_6819_);
lean_dec_ref(v___y_6818_);
lean_dec(v___x_6815_);
lean_dec_ref(v_stxs_6813_);
lean_dec(v_upperBound_6812_);
return v_res_6820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(lean_object* v_f_6821_, lean_object* v_stxs_6822_, lean_object* v_a_6823_, lean_object* v_a_6824_){
_start:
{
lean_object* v___x_6825_; lean_object* v___x_6826_; uint8_t v___x_6827_; 
v___x_6825_ = lean_array_get_size(v_stxs_6822_);
v___x_6826_ = lean_unsigned_to_nat(1u);
v___x_6827_ = lean_nat_dec_eq(v___x_6825_, v___x_6826_);
if (v___x_6827_ == 0)
{
lean_object* v___x_6828_; lean_object* v_acc_6829_; lean_object* v___x_6830_; 
v___x_6828_ = lean_unsigned_to_nat(0u);
v_acc_6829_ = ((lean_object*)(l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlines___closed__0));
v___x_6830_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v___x_6825_, v_stxs_6822_, v_f_6821_, v___x_6825_, v___x_6828_, v_acc_6829_, v_a_6823_, v_a_6824_);
if (lean_ptr_tag(v___x_6830_) == 0)
{
lean_object* v_a_6831_; lean_object* v_a_6832_; lean_object* v___x_6834_; uint8_t v_isShared_6835_; uint8_t v_isSharedCheck_6840_; 
v_a_6831_ = lean_ctor_get(v___x_6830_, 0);
v_a_6832_ = lean_ctor_get(v___x_6830_, 1);
v_isSharedCheck_6840_ = !lean_is_exclusive(v___x_6830_);
if (v_isSharedCheck_6840_ == 0)
{
v___x_6834_ = v___x_6830_;
v_isShared_6835_ = v_isSharedCheck_6840_;
goto v_resetjp_6833_;
}
else
{
lean_inc(v_a_6832_);
lean_inc(v_a_6831_);
lean_dec(v___x_6830_);
v___x_6834_ = lean_box(0);
v_isShared_6835_ = v_isSharedCheck_6840_;
goto v_resetjp_6833_;
}
v_resetjp_6833_:
{
lean_object* v___x_6836_; lean_object* v___x_6838_; 
v___x_6836_ = l_Lean_Fmt_TaggedDoc_join(v_a_6831_);
if (v_isShared_6835_ == 0)
{
lean_ctor_set(v___x_6834_, 0, v___x_6836_);
v___x_6838_ = v___x_6834_;
goto v_reusejp_6837_;
}
else
{
lean_object* v_reuseFailAlloc_6839_; 
v_reuseFailAlloc_6839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6839_, 0, v___x_6836_);
lean_ctor_set(v_reuseFailAlloc_6839_, 1, v_a_6832_);
v___x_6838_ = v_reuseFailAlloc_6839_;
goto v_reusejp_6837_;
}
v_reusejp_6837_:
{
return v___x_6838_;
}
}
}
else
{
lean_object* v_a_6841_; lean_object* v_a_6842_; lean_object* v___x_6844_; uint8_t v_isShared_6845_; uint8_t v_isSharedCheck_6849_; 
v_a_6841_ = lean_ctor_get(v___x_6830_, 0);
v_a_6842_ = lean_ctor_get(v___x_6830_, 1);
v_isSharedCheck_6849_ = !lean_is_exclusive(v___x_6830_);
if (v_isSharedCheck_6849_ == 0)
{
v___x_6844_ = v___x_6830_;
v_isShared_6845_ = v_isSharedCheck_6849_;
goto v_resetjp_6843_;
}
else
{
lean_inc(v_a_6842_);
lean_inc(v_a_6841_);
lean_dec(v___x_6830_);
v___x_6844_ = lean_box(0);
v_isShared_6845_ = v_isSharedCheck_6849_;
goto v_resetjp_6843_;
}
v_resetjp_6843_:
{
lean_object* v___x_6847_; 
if (v_isShared_6845_ == 0)
{
v___x_6847_ = v___x_6844_;
goto v_reusejp_6846_;
}
else
{
lean_object* v_reuseFailAlloc_6848_; 
v_reuseFailAlloc_6848_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_6848_, 0, v_a_6841_);
lean_ctor_set(v_reuseFailAlloc_6848_, 1, v_a_6842_);
v___x_6847_ = v_reuseFailAlloc_6848_;
goto v_reusejp_6846_;
}
v_reusejp_6846_:
{
return v___x_6847_;
}
}
}
}
else
{
lean_object* v___x_6850_; lean_object* v___x_6851_; lean_object* v___x_6852_; lean_object* v___x_6853_; 
v___x_6850_ = lean_box(0);
v___x_6851_ = lean_unsigned_to_nat(0u);
v___x_6852_ = lean_array_get_borrowed(v___x_6850_, v_stxs_6822_, v___x_6851_);
lean_inc_ref(v_a_6823_);
lean_inc(v___x_6852_);
v___x_6853_ = lean_apply_3(v_f_6821_, v___x_6852_, v_a_6823_, v_a_6824_);
return v___x_6853_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith___boxed(lean_object* v_f_6854_, lean_object* v_stxs_6855_, lean_object* v_a_6856_, lean_object* v_a_6857_){
_start:
{
lean_object* v_res_6858_; 
v_res_6858_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(v_f_6854_, v_stxs_6855_, v_a_6856_, v_a_6857_);
lean_dec_ref(v_a_6856_);
lean_dec_ref(v_stxs_6855_);
return v_res_6858_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0(lean_object* v_upperBound_6859_, lean_object* v_stxs_6860_, lean_object* v_f_6861_, lean_object* v___x_6862_, lean_object* v_inst_6863_, lean_object* v_R_6864_, lean_object* v_a_6865_, lean_object* v_b_6866_, lean_object* v_c_6867_, lean_object* v___y_6868_, lean_object* v___y_6869_){
_start:
{
lean_object* v___x_6870_; 
v___x_6870_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___redArg(v_upperBound_6859_, v_stxs_6860_, v_f_6861_, v___x_6862_, v_a_6865_, v_b_6866_, v___y_6868_, v___y_6869_);
return v___x_6870_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0___boxed(lean_object* v_upperBound_6871_, lean_object* v_stxs_6872_, lean_object* v_f_6873_, lean_object* v___x_6874_, lean_object* v_inst_6875_, lean_object* v_R_6876_, lean_object* v_a_6877_, lean_object* v_b_6878_, lean_object* v_c_6879_, lean_object* v___y_6880_, lean_object* v___y_6881_){
_start:
{
lean_object* v_res_6882_; 
v_res_6882_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith_spec__0(v_upperBound_6871_, v_stxs_6872_, v_f_6873_, v___x_6874_, v_inst_6875_, v_R_6876_, v_a_6877_, v_b_6878_, v_c_6879_, v___y_6880_, v___y_6881_);
lean_dec_ref(v___y_6880_);
lean_dec(v___x_6874_);
lean_dec_ref(v_stxs_6872_);
lean_dec(v_upperBound_6871_);
return v_res_6882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(lean_object* v_stxs_6883_, lean_object* v_a_6884_, lean_object* v_a_6885_){
_start:
{
lean_object* v___x_6886_; lean_object* v___x_6887_; 
v___x_6886_ = lean_alloc_closure((void*)(l_Lean_Fmt_fmt___boxed), 3, 0);
v___x_6887_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndCommentsWith(v___x_6886_, v_stxs_6883_, v_a_6884_, v_a_6885_);
return v___x_6887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments___boxed(lean_object* v_stxs_6888_, lean_object* v_a_6889_, lean_object* v_a_6890_){
_start:
{
lean_object* v_res_6891_; 
v_res_6891_ = l_Lean_Fmt_fmtArrayWithRetainedIntermediateNewlinesAndComments(v_stxs_6888_, v_a_6889_, v_a_6890_);
lean_dec_ref(v_a_6889_);
lean_dec_ref(v_stxs_6888_);
return v_res_6891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg(lean_object* v_x_6892_){
_start:
{
lean_object* v___x_6893_; 
v___x_6893_ = lean_obj_tag_nat(v_x_6892_);
return v___x_6893_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg___boxed(lean_object* v_x_6894_){
_start:
{
lean_object* v_res_6895_; 
v_res_6895_ = l_Lean_Fmt_TrailingGroup_ctorIdx___impl___redArg(v_x_6894_);
lean_dec_ref(v_x_6894_);
return v_res_6895_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl(lean_object* v_sep_6896_, lean_object* v_x_6897_){
_start:
{
lean_object* v___x_6898_; 
v___x_6898_ = lean_obj_tag_nat(v_x_6897_);
return v___x_6898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorIdx___impl___boxed(lean_object* v_sep_6899_, lean_object* v_x_6900_){
_start:
{
lean_object* v_res_6901_; 
v_res_6901_ = l_Lean_Fmt_TrailingGroup_ctorIdx___impl(v_sep_6899_, v_x_6900_);
lean_dec_ref(v_x_6900_);
lean_dec_ref(v_sep_6899_);
return v_res_6901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim___redArg(lean_object* v_t_6902_, lean_object* v_k_6903_){
_start:
{
lean_object* v_g_6904_; lean_object* v___x_6905_; 
v_g_6904_ = lean_ctor_get(v_t_6902_, 0);
lean_inc_ref(v_g_6904_);
lean_dec_ref(v_t_6902_);
v___x_6905_ = lean_apply_1(v_k_6903_, v_g_6904_);
return v___x_6905_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim(lean_object* v_sep_6906_, lean_object* v_motive_6907_, lean_object* v_ctorIdx_6908_, lean_object* v_t_6909_, lean_object* v_h_6910_, lean_object* v_k_6911_){
_start:
{
lean_object* v___x_6912_; 
v___x_6912_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6909_, v_k_6911_);
return v___x_6912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_ctorElim___boxed(lean_object* v_sep_6913_, lean_object* v_motive_6914_, lean_object* v_ctorIdx_6915_, lean_object* v_t_6916_, lean_object* v_h_6917_, lean_object* v_k_6918_){
_start:
{
lean_object* v_res_6919_; 
v_res_6919_ = l_Lean_Fmt_TrailingGroup_ctorElim(v_sep_6913_, v_motive_6914_, v_ctorIdx_6915_, v_t_6916_, v_h_6917_, v_k_6918_);
lean_dec(v_ctorIdx_6915_);
lean_dec_ref(v_sep_6913_);
return v_res_6919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim___redArg(lean_object* v_t_6920_, lean_object* v_group_6921_){
_start:
{
lean_object* v___x_6922_; 
v___x_6922_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6920_, v_group_6921_);
return v___x_6922_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim(lean_object* v_sep_6923_, lean_object* v_motive_6924_, lean_object* v_t_6925_, lean_object* v_h_6926_, lean_object* v_group_6927_){
_start:
{
lean_object* v___x_6928_; 
v___x_6928_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6925_, v_group_6927_);
return v___x_6928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_group_elim___boxed(lean_object* v_sep_6929_, lean_object* v_motive_6930_, lean_object* v_t_6931_, lean_object* v_h_6932_, lean_object* v_group_6933_){
_start:
{
lean_object* v_res_6934_; 
v_res_6934_ = l_Lean_Fmt_TrailingGroup_group_elim(v_sep_6929_, v_motive_6930_, v_t_6931_, v_h_6932_, v_group_6933_);
lean_dec_ref(v_sep_6929_);
return v_res_6934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim___redArg(lean_object* v_t_6935_, lean_object* v_trailing_6936_){
_start:
{
lean_object* v___x_6937_; 
v___x_6937_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6935_, v_trailing_6936_);
return v___x_6937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim(lean_object* v_sep_6938_, lean_object* v_motive_6939_, lean_object* v_t_6940_, lean_object* v_h_6941_, lean_object* v_trailing_6942_){
_start:
{
lean_object* v___x_6943_; 
v___x_6943_ = l_Lean_Fmt_TrailingGroup_ctorElim___redArg(v_t_6940_, v_trailing_6942_);
return v___x_6943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_TrailingGroup_trailing_elim___boxed(lean_object* v_sep_6944_, lean_object* v_motive_6945_, lean_object* v_t_6946_, lean_object* v_h_6947_, lean_object* v_trailing_6948_){
_start:
{
lean_object* v_res_6949_; 
v_res_6949_ = l_Lean_Fmt_TrailingGroup_trailing_elim(v_sep_6944_, v_motive_6945_, v_t_6946_, v_h_6947_, v_trailing_6948_);
lean_dec_ref(v_sep_6944_);
return v_res_6949_;
}
}
static lean_object* _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0(void){
_start:
{
lean_object* v___x_6950_; lean_object* v___x_6951_; 
v___x_6950_ = l_Lean_Fmt_instInhabitedTaggedDoc_default;
v___x_6951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6951_, 0, v___x_6950_);
return v___x_6951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg(){
_start:
{
lean_object* v___x_6953_; 
v___x_6953_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___closed__0);
return v___x_6953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg___boxed(lean_object* v___dummy_6954_){
_start:
{
lean_object* v_res_6955_; 
v_res_6955_ = l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg();
return v_res_6955_;
}
}
static lean_object* _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0(void){
_start:
{
lean_object* v___x_6956_; 
v___x_6956_ = l_Lean_Fmt_instInhabitedTrailingGroup_default___redArg();
return v___x_6956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default(lean_object* v_sep_6957_){
_start:
{
lean_object* v___x_6958_; 
v___x_6958_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup_default___boxed(lean_object* v_sep_6959_){
_start:
{
lean_object* v_res_6960_; 
v_res_6960_ = l_Lean_Fmt_instInhabitedTrailingGroup_default(v_sep_6959_);
lean_dec_ref(v_sep_6959_);
return v_res_6960_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___redArg(){
_start:
{
lean_object* v___x_6962_; 
v___x_6962_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6962_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___redArg___boxed(lean_object* v___dummy_6963_){
_start:
{
lean_object* v_res_6964_; 
v_res_6964_ = l_Lean_Fmt_instInhabitedTrailingGroup___redArg();
return v_res_6964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup(lean_object* v_a_6965_){
_start:
{
lean_object* v___x_6966_; 
v___x_6966_ = lean_obj_once(&l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0, &l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0_once, _init_l_Lean_Fmt_instInhabitedTrailingGroup_default___closed__0);
return v___x_6966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_instInhabitedTrailingGroup___boxed(lean_object* v_a_6967_){
_start:
{
lean_object* v_res_6968_; 
v_res_6968_ = l_Lean_Fmt_instInhabitedTrailingGroup(v_a_6967_);
lean_dec_ref(v_a_6967_);
return v_res_6968_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(lean_object* v_upperBound_6969_, lean_object* v_elemsAndSeps_6970_, lean_object* v_pendingGroup_6971_, lean_object* v___x_6972_, lean_object* v_a_6973_, lean_object* v_b_6974_, lean_object* v___y_6975_, lean_object* v___y_6976_){
_start:
{
lean_object* v_a_6978_; lean_object* v_a_6979_; uint8_t v___x_6983_; 
v___x_6983_ = lean_nat_dec_lt(v_a_6973_, v_upperBound_6969_);
if (v___x_6983_ == 0)
{
lean_object* v___x_6984_; 
lean_dec(v_a_6973_);
lean_dec_ref(v_pendingGroup_6971_);
v___x_6984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6984_, 0, v_b_6974_);
lean_ctor_set(v___x_6984_, 1, v___y_6976_);
return v___x_6984_;
}
else
{
lean_object* v___x_6985_; lean_object* v___x_6986_; 
v___x_6985_ = lean_array_fget_borrowed(v_elemsAndSeps_6970_, v_a_6973_);
lean_inc(v___x_6985_);
v___x_6986_ = l_Lean_Fmt_fmt(v___x_6985_, v___y_6975_, v___y_6976_);
if (lean_ptr_tag(v___x_6986_) == 0)
{
lean_object* v_a_6987_; lean_object* v_a_6988_; lean_object* v_fst_6989_; lean_object* v_snd_6990_; lean_object* v___x_6992_; uint8_t v_isShared_6993_; uint8_t v_isSharedCheck_7037_; 
v_a_6987_ = lean_ctor_get(v___x_6986_, 0);
lean_inc(v_a_6987_);
v_a_6988_ = lean_ctor_get(v___x_6986_, 1);
lean_inc(v_a_6988_);
lean_dec_ref_known(v___x_6986_, 2);
v_fst_6989_ = lean_ctor_get(v_b_6974_, 0);
v_snd_6990_ = lean_ctor_get(v_b_6974_, 1);
v_isSharedCheck_7037_ = !lean_is_exclusive(v_b_6974_);
if (v_isSharedCheck_7037_ == 0)
{
v___x_6992_ = v_b_6974_;
v_isShared_6993_ = v_isSharedCheck_7037_;
goto v_resetjp_6991_;
}
else
{
lean_inc(v_snd_6990_);
lean_inc(v_fst_6989_);
lean_dec(v_b_6974_);
v___x_6992_ = lean_box(0);
v_isShared_6993_ = v_isSharedCheck_7037_;
goto v_resetjp_6991_;
}
v_resetjp_6991_:
{
lean_object* v___x_6994_; lean_object* v___x_6995_; lean_object* v___x_6996_; lean_object* v___y_6998_; uint8_t v___y_7026_; lean_object* v___x_7033_; lean_object* v___x_7034_; uint8_t v___x_7035_; 
v___x_6994_ = lean_unsigned_to_nat(0u);
v___x_6995_ = lean_box(0);
v___x_6996_ = lean_array_push(v_snd_6990_, v_a_6987_);
v___x_7033_ = lean_unsigned_to_nat(2u);
v___x_7034_ = lean_nat_mod(v_a_6973_, v___x_7033_);
v___x_7035_ = lean_nat_dec_eq(v___x_7034_, v___x_6994_);
lean_dec(v___x_7034_);
if (v___x_7035_ == 0)
{
v___y_7026_ = v___x_6983_;
goto v___jp_7025_;
}
else
{
uint8_t v___x_7036_; 
v___x_7036_ = 0;
v___y_7026_ = v___x_7036_;
goto v___jp_7025_;
}
v___jp_6997_:
{
uint8_t v___x_6999_; lean_object* v___x_7000_; 
v___x_6999_ = 0;
v___x_7000_ = l_Lean_Fmt_fmtTrailingWithRetainedNewlinesAndComments(v___y_6998_, v___x_6999_, v___y_6975_, v_a_6988_);
if (lean_ptr_tag(v___x_7000_) == 0)
{
lean_object* v_a_7001_; lean_object* v_a_7002_; uint8_t v___x_7003_; 
v_a_7001_ = lean_ctor_get(v___x_7000_, 0);
lean_inc(v_a_7001_);
v_a_7002_ = lean_ctor_get(v___x_7000_, 1);
lean_inc(v_a_7002_);
lean_dec_ref_known(v___x_7000_, 2);
v___x_7003_ = l_Lean_Fmt_TaggedDoc_isAlwaysEmpty(v_a_7001_);
if (v___x_7003_ == 0)
{
lean_object* v___x_7004_; lean_object* v___x_7005_; lean_object* v___x_7006_; lean_object* v___x_7007_; lean_object* v___x_7009_; 
v___x_7004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7004_, 0, v___x_6996_);
v___x_7005_ = lean_array_push(v_fst_6989_, v___x_7004_);
v___x_7006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_7006_, 0, v_a_7001_);
v___x_7007_ = lean_array_push(v___x_7005_, v___x_7006_);
lean_inc_ref(v_pendingGroup_6971_);
if (v_isShared_6993_ == 0)
{
lean_ctor_set(v___x_6992_, 1, v_pendingGroup_6971_);
lean_ctor_set(v___x_6992_, 0, v___x_7007_);
v___x_7009_ = v___x_6992_;
goto v_reusejp_7008_;
}
else
{
lean_object* v_reuseFailAlloc_7010_; 
v_reuseFailAlloc_7010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7010_, 0, v___x_7007_);
lean_ctor_set(v_reuseFailAlloc_7010_, 1, v_pendingGroup_6971_);
v___x_7009_ = v_reuseFailAlloc_7010_;
goto v_reusejp_7008_;
}
v_reusejp_7008_:
{
v_a_6978_ = v___x_7009_;
v_a_6979_ = v_a_7002_;
goto v___jp_6977_;
}
}
else
{
lean_object* v___x_7012_; 
lean_dec(v_a_7001_);
if (v_isShared_6993_ == 0)
{
lean_ctor_set(v___x_6992_, 1, v___x_6996_);
v___x_7012_ = v___x_6992_;
goto v_reusejp_7011_;
}
else
{
lean_object* v_reuseFailAlloc_7013_; 
v_reuseFailAlloc_7013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7013_, 0, v_fst_6989_);
lean_ctor_set(v_reuseFailAlloc_7013_, 1, v___x_6996_);
v___x_7012_ = v_reuseFailAlloc_7013_;
goto v_reusejp_7011_;
}
v_reusejp_7011_:
{
v_a_6978_ = v___x_7012_;
v_a_6979_ = v_a_7002_;
goto v___jp_6977_;
}
}
}
else
{
lean_object* v_a_7014_; lean_object* v_a_7015_; lean_object* v___x_7017_; uint8_t v_isShared_7018_; uint8_t v_isSharedCheck_7022_; 
lean_dec_ref(v___x_6996_);
lean_del_object(v___x_6992_);
lean_dec(v_fst_6989_);
lean_dec(v_a_6973_);
lean_dec_ref(v_pendingGroup_6971_);
v_a_7014_ = lean_ctor_get(v___x_7000_, 0);
v_a_7015_ = lean_ctor_get(v___x_7000_, 1);
v_isSharedCheck_7022_ = !lean_is_exclusive(v___x_7000_);
if (v_isSharedCheck_7022_ == 0)
{
v___x_7017_ = v___x_7000_;
v_isShared_7018_ = v_isSharedCheck_7022_;
goto v_resetjp_7016_;
}
else
{
lean_inc(v_a_7015_);
lean_inc(v_a_7014_);
lean_dec(v___x_7000_);
v___x_7017_ = lean_box(0);
v_isShared_7018_ = v_isSharedCheck_7022_;
goto v_resetjp_7016_;
}
v_resetjp_7016_:
{
lean_object* v___x_7020_; 
if (v_isShared_7018_ == 0)
{
v___x_7020_ = v___x_7017_;
goto v_reusejp_7019_;
}
else
{
lean_object* v_reuseFailAlloc_7021_; 
v_reuseFailAlloc_7021_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7021_, 0, v_a_7014_);
lean_ctor_set(v_reuseFailAlloc_7021_, 1, v_a_7015_);
v___x_7020_ = v_reuseFailAlloc_7021_;
goto v_reusejp_7019_;
}
v_reusejp_7019_:
{
return v___x_7020_;
}
}
}
}
v___jp_7023_:
{
lean_object* v___x_7024_; 
v___x_7024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7024_, 0, v_fst_6989_);
lean_ctor_set(v___x_7024_, 1, v___x_6996_);
v_a_6978_ = v___x_7024_;
v_a_6979_ = v_a_6988_;
goto v___jp_6977_;
}
v___jp_7025_:
{
lean_object* v___x_7027_; lean_object* v___x_7028_; uint8_t v___x_7029_; 
v___x_7027_ = lean_unsigned_to_nat(1u);
v___x_7028_ = lean_nat_sub(v___x_6972_, v___x_7027_);
v___x_7029_ = lean_nat_dec_lt(v_a_6973_, v___x_7028_);
lean_dec(v___x_7028_);
if (v___x_7029_ == 0)
{
lean_del_object(v___x_6992_);
goto v___jp_7023_;
}
else
{
if (v___y_7026_ == 0)
{
lean_del_object(v___x_6992_);
goto v___jp_7023_;
}
else
{
uint8_t v___x_7030_; 
lean_inc(v___x_6985_);
v___x_7030_ = l_Lean_Syntax_matchesNull(v___x_6985_, v___x_6994_);
if (v___x_7030_ == 0)
{
lean_inc(v___x_6985_);
v___y_6998_ = v___x_6985_;
goto v___jp_6997_;
}
else
{
lean_object* v___x_7031_; lean_object* v___x_7032_; 
v___x_7031_ = lean_nat_sub(v_a_6973_, v___x_7027_);
v___x_7032_ = lean_array_get_borrowed(v___x_6995_, v_elemsAndSeps_6970_, v___x_7031_);
lean_dec(v___x_7031_);
lean_inc(v___x_7032_);
v___y_6998_ = v___x_7032_;
goto v___jp_6997_;
}
}
}
}
}
}
else
{
lean_object* v_a_7038_; lean_object* v_a_7039_; lean_object* v___x_7041_; uint8_t v_isShared_7042_; uint8_t v_isSharedCheck_7046_; 
lean_dec_ref(v_b_6974_);
lean_dec(v_a_6973_);
lean_dec_ref(v_pendingGroup_6971_);
v_a_7038_ = lean_ctor_get(v___x_6986_, 0);
v_a_7039_ = lean_ctor_get(v___x_6986_, 1);
v_isSharedCheck_7046_ = !lean_is_exclusive(v___x_6986_);
if (v_isSharedCheck_7046_ == 0)
{
v___x_7041_ = v___x_6986_;
v_isShared_7042_ = v_isSharedCheck_7046_;
goto v_resetjp_7040_;
}
else
{
lean_inc(v_a_7039_);
lean_inc(v_a_7038_);
lean_dec(v___x_6986_);
v___x_7041_ = lean_box(0);
v_isShared_7042_ = v_isSharedCheck_7046_;
goto v_resetjp_7040_;
}
v_resetjp_7040_:
{
lean_object* v___x_7044_; 
if (v_isShared_7042_ == 0)
{
v___x_7044_ = v___x_7041_;
goto v_reusejp_7043_;
}
else
{
lean_object* v_reuseFailAlloc_7045_; 
v_reuseFailAlloc_7045_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7045_, 0, v_a_7038_);
lean_ctor_set(v_reuseFailAlloc_7045_, 1, v_a_7039_);
v___x_7044_ = v_reuseFailAlloc_7045_;
goto v_reusejp_7043_;
}
v_reusejp_7043_:
{
return v___x_7044_;
}
}
}
}
v___jp_6977_:
{
lean_object* v___x_6980_; lean_object* v___x_6981_; 
v___x_6980_ = lean_unsigned_to_nat(1u);
v___x_6981_ = lean_nat_add(v_a_6973_, v___x_6980_);
lean_dec(v_a_6973_);
v_a_6973_ = v___x_6981_;
v_b_6974_ = v_a_6978_;
v___y_6976_ = v_a_6979_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg___boxed(lean_object* v_upperBound_7047_, lean_object* v_elemsAndSeps_7048_, lean_object* v_pendingGroup_7049_, lean_object* v___x_7050_, lean_object* v_a_7051_, lean_object* v_b_7052_, lean_object* v___y_7053_, lean_object* v___y_7054_){
_start:
{
lean_object* v_res_7055_; 
v_res_7055_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v_upperBound_7047_, v_elemsAndSeps_7048_, v_pendingGroup_7049_, v___x_7050_, v_a_7051_, v_b_7052_, v___y_7053_, v___y_7054_);
lean_dec_ref(v___y_7053_);
lean_dec(v___x_7050_);
lean_dec_ref(v_elemsAndSeps_7048_);
lean_dec(v_upperBound_7047_);
return v_res_7055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(lean_object* v_sep_7060_, lean_object* v_stxs_7061_, lean_object* v_a_7062_, lean_object* v_a_7063_){
_start:
{
lean_object* v___x_7064_; lean_object* v___x_7065_; lean_object* v_acc_7066_; lean_object* v___x_7067_; lean_object* v___x_7068_; 
v___x_7064_ = lean_unsigned_to_nat(0u);
v___x_7065_ = lean_array_get_size(v_stxs_7061_);
v_acc_7066_ = ((lean_object*)(l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__0));
v___x_7067_ = ((lean_object*)(l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___closed__1));
v___x_7068_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v___x_7065_, v_stxs_7061_, v_acc_7066_, v___x_7065_, v___x_7064_, v___x_7067_, v_a_7062_, v_a_7063_);
if (lean_ptr_tag(v___x_7068_) == 0)
{
lean_object* v_a_7069_; lean_object* v_a_7070_; lean_object* v___x_7072_; uint8_t v_isShared_7073_; uint8_t v_isSharedCheck_7086_; 
v_a_7069_ = lean_ctor_get(v___x_7068_, 0);
v_a_7070_ = lean_ctor_get(v___x_7068_, 1);
v_isSharedCheck_7086_ = !lean_is_exclusive(v___x_7068_);
if (v_isSharedCheck_7086_ == 0)
{
v___x_7072_ = v___x_7068_;
v_isShared_7073_ = v_isSharedCheck_7086_;
goto v_resetjp_7071_;
}
else
{
lean_inc(v_a_7070_);
lean_inc(v_a_7069_);
lean_dec(v___x_7068_);
v___x_7072_ = lean_box(0);
v_isShared_7073_ = v_isSharedCheck_7086_;
goto v_resetjp_7071_;
}
v_resetjp_7071_:
{
lean_object* v_fst_7074_; lean_object* v_snd_7075_; lean_object* v___x_7076_; uint8_t v___x_7077_; 
v_fst_7074_ = lean_ctor_get(v_a_7069_, 0);
lean_inc(v_fst_7074_);
v_snd_7075_ = lean_ctor_get(v_a_7069_, 1);
lean_inc(v_snd_7075_);
lean_dec(v_a_7069_);
v___x_7076_ = lean_array_get_size(v_snd_7075_);
v___x_7077_ = lean_nat_dec_eq(v___x_7076_, v___x_7064_);
if (v___x_7077_ == 0)
{
lean_object* v___x_7078_; lean_object* v___x_7079_; lean_object* v___x_7081_; 
v___x_7078_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_7078_, 0, v_snd_7075_);
v___x_7079_ = lean_array_push(v_fst_7074_, v___x_7078_);
if (v_isShared_7073_ == 0)
{
lean_ctor_set(v___x_7072_, 0, v___x_7079_);
v___x_7081_ = v___x_7072_;
goto v_reusejp_7080_;
}
else
{
lean_object* v_reuseFailAlloc_7082_; 
v_reuseFailAlloc_7082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7082_, 0, v___x_7079_);
lean_ctor_set(v_reuseFailAlloc_7082_, 1, v_a_7070_);
v___x_7081_ = v_reuseFailAlloc_7082_;
goto v_reusejp_7080_;
}
v_reusejp_7080_:
{
return v___x_7081_;
}
}
else
{
lean_object* v___x_7084_; 
lean_dec(v_snd_7075_);
if (v_isShared_7073_ == 0)
{
lean_ctor_set(v___x_7072_, 0, v_fst_7074_);
v___x_7084_ = v___x_7072_;
goto v_reusejp_7083_;
}
else
{
lean_object* v_reuseFailAlloc_7085_; 
v_reuseFailAlloc_7085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7085_, 0, v_fst_7074_);
lean_ctor_set(v_reuseFailAlloc_7085_, 1, v_a_7070_);
v___x_7084_ = v_reuseFailAlloc_7085_;
goto v_reusejp_7083_;
}
v_reusejp_7083_:
{
return v___x_7084_;
}
}
}
}
else
{
lean_object* v_a_7087_; lean_object* v_a_7088_; lean_object* v___x_7090_; uint8_t v_isShared_7091_; uint8_t v_isSharedCheck_7095_; 
v_a_7087_ = lean_ctor_get(v___x_7068_, 0);
v_a_7088_ = lean_ctor_get(v___x_7068_, 1);
v_isSharedCheck_7095_ = !lean_is_exclusive(v___x_7068_);
if (v_isSharedCheck_7095_ == 0)
{
v___x_7090_ = v___x_7068_;
v_isShared_7091_ = v_isSharedCheck_7095_;
goto v_resetjp_7089_;
}
else
{
lean_inc(v_a_7088_);
lean_inc(v_a_7087_);
lean_dec(v___x_7068_);
v___x_7090_ = lean_box(0);
v_isShared_7091_ = v_isSharedCheck_7095_;
goto v_resetjp_7089_;
}
v_resetjp_7089_:
{
lean_object* v___x_7093_; 
if (v_isShared_7091_ == 0)
{
v___x_7093_ = v___x_7090_;
goto v_reusejp_7092_;
}
else
{
lean_object* v_reuseFailAlloc_7094_; 
v_reuseFailAlloc_7094_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7094_, 0, v_a_7087_);
lean_ctor_set(v_reuseFailAlloc_7094_, 1, v_a_7088_);
v___x_7093_ = v_reuseFailAlloc_7094_;
goto v_reusejp_7092_;
}
v_reusejp_7092_:
{
return v___x_7093_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg___boxed(lean_object* v_sep_7096_, lean_object* v_stxs_7097_, lean_object* v_a_7098_, lean_object* v_a_7099_){
_start:
{
lean_object* v_res_7100_; 
v_res_7100_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7096_, v_stxs_7097_, v_a_7098_, v_a_7099_);
lean_dec_ref(v_a_7098_);
lean_dec_ref(v_stxs_7097_);
lean_dec_ref(v_sep_7096_);
return v_res_7100_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups(lean_object* v_ks_7101_, lean_object* v_sep_7102_, lean_object* v_stxs_7103_, lean_object* v_a_7104_, lean_object* v_a_7105_){
_start:
{
lean_object* v___x_7106_; 
v___x_7106_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7102_, v_stxs_7103_, v_a_7104_, v_a_7105_);
return v___x_7106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayTrailingGroups___boxed(lean_object* v_ks_7107_, lean_object* v_sep_7108_, lean_object* v_stxs_7109_, lean_object* v_a_7110_, lean_object* v_a_7111_){
_start:
{
lean_object* v_res_7112_; 
v_res_7112_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups(v_ks_7107_, v_sep_7108_, v_stxs_7109_, v_a_7110_, v_a_7111_);
lean_dec_ref(v_a_7110_);
lean_dec_ref(v_stxs_7109_);
lean_dec_ref(v_sep_7108_);
lean_dec(v_ks_7107_);
return v_res_7112_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0(lean_object* v_upperBound_7113_, lean_object* v_elemsAndSeps_7114_, lean_object* v_sep_7115_, lean_object* v_pendingGroup_7116_, lean_object* v___x_7117_, lean_object* v_inst_7118_, lean_object* v_R_7119_, lean_object* v_a_7120_, lean_object* v_b_7121_, lean_object* v_c_7122_, lean_object* v___y_7123_, lean_object* v___y_7124_){
_start:
{
lean_object* v___x_7125_; 
v___x_7125_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___redArg(v_upperBound_7113_, v_elemsAndSeps_7114_, v_pendingGroup_7116_, v___x_7117_, v_a_7120_, v_b_7121_, v___y_7123_, v___y_7124_);
return v___x_7125_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0___boxed(lean_object* v_upperBound_7126_, lean_object* v_elemsAndSeps_7127_, lean_object* v_sep_7128_, lean_object* v_pendingGroup_7129_, lean_object* v___x_7130_, lean_object* v_inst_7131_, lean_object* v_R_7132_, lean_object* v_a_7133_, lean_object* v_b_7134_, lean_object* v_c_7135_, lean_object* v___y_7136_, lean_object* v___y_7137_){
_start:
{
lean_object* v_res_7138_; 
v_res_7138_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Fmt_fmtTSepArrayTrailingGroups_spec__0(v_upperBound_7126_, v_elemsAndSeps_7127_, v_sep_7128_, v_pendingGroup_7129_, v___x_7130_, v_inst_7131_, v_R_7132_, v_a_7133_, v_b_7134_, v_c_7135_, v___y_7136_, v___y_7137_);
lean_dec_ref(v___y_7136_);
lean_dec(v___x_7130_);
lean_dec_ref(v_sep_7128_);
lean_dec_ref(v_elemsAndSeps_7127_);
lean_dec(v_upperBound_7126_);
return v_res_7138_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(lean_object* v_sep_7142_, size_t v_sz_7143_, size_t v_i_7144_, lean_object* v_bs_7145_){
_start:
{
uint8_t v___x_7146_; 
v___x_7146_ = lean_usize_dec_lt(v_i_7144_, v_sz_7143_);
if (v___x_7146_ == 0)
{
lean_dec_ref(v_sep_7142_);
return v_bs_7145_;
}
else
{
lean_object* v_v_7147_; lean_object* v___x_7148_; lean_object* v_bs_x27_7149_; lean_object* v___y_7151_; 
v_v_7147_ = lean_array_uget(v_bs_7145_, v_i_7144_);
v___x_7148_ = lean_unsigned_to_nat(0u);
v_bs_x27_7149_ = lean_array_uset(v_bs_7145_, v_i_7144_, v___x_7148_);
if (lean_obj_tag(v_v_7147_) == 0)
{
lean_object* v_g_7156_; lean_object* v___x_7157_; lean_object* v___x_7158_; 
v_g_7156_ = lean_ctor_get(v_v_7147_, 0);
lean_inc_ref(v_g_7156_);
lean_dec_ref_known(v_v_7147_, 1);
v___x_7157_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___closed__0));
lean_inc_ref(v_sep_7142_);
v___x_7158_ = l_Lean_Fmt_Layouts_sepArray(v_sep_7142_, v_g_7156_, v___x_7157_);
lean_dec_ref(v_g_7156_);
v___y_7151_ = v___x_7158_;
goto v___jp_7150_;
}
else
{
lean_object* v_t_7159_; 
v_t_7159_ = lean_ctor_get(v_v_7147_, 0);
lean_inc_ref(v_t_7159_);
lean_dec_ref_known(v_v_7147_, 1);
v___y_7151_ = v_t_7159_;
goto v___jp_7150_;
}
v___jp_7150_:
{
size_t v___x_7152_; size_t v___x_7153_; lean_object* v___x_7154_; 
v___x_7152_ = ((size_t)1ULL);
v___x_7153_ = lean_usize_add(v_i_7144_, v___x_7152_);
v___x_7154_ = lean_array_uset(v_bs_x27_7149_, v_i_7144_, v___y_7151_);
v_i_7144_ = v___x_7153_;
v_bs_7145_ = v___x_7154_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0___boxed(lean_object* v_sep_7160_, lean_object* v_sz_7161_, lean_object* v_i_7162_, lean_object* v_bs_7163_){
_start:
{
size_t v_sz_boxed_7164_; size_t v_i_boxed_7165_; lean_object* v_res_7166_; 
v_sz_boxed_7164_ = lean_unbox_usize(v_sz_7161_);
lean_dec(v_sz_7161_);
v_i_boxed_7165_ = lean_unbox_usize(v_i_7162_);
lean_dec(v_i_7162_);
v_res_7166_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(v_sep_7160_, v_sz_boxed_7164_, v_i_boxed_7165_, v_bs_7163_);
return v_res_7166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(lean_object* v_sep_7167_, lean_object* v_stxs_7168_, lean_object* v_a_7169_, lean_object* v_a_7170_){
_start:
{
lean_object* v___x_7171_; 
v___x_7171_ = l_Lean_Fmt_fmtTSepArrayTrailingGroups___redArg(v_sep_7167_, v_stxs_7168_, v_a_7169_, v_a_7170_);
if (lean_ptr_tag(v___x_7171_) == 0)
{
lean_object* v_a_7172_; lean_object* v_a_7173_; lean_object* v___x_7175_; uint8_t v_isShared_7176_; uint8_t v_isSharedCheck_7184_; 
v_a_7172_ = lean_ctor_get(v___x_7171_, 0);
v_a_7173_ = lean_ctor_get(v___x_7171_, 1);
v_isSharedCheck_7184_ = !lean_is_exclusive(v___x_7171_);
if (v_isSharedCheck_7184_ == 0)
{
v___x_7175_ = v___x_7171_;
v_isShared_7176_ = v_isSharedCheck_7184_;
goto v_resetjp_7174_;
}
else
{
lean_inc(v_a_7173_);
lean_inc(v_a_7172_);
lean_dec(v___x_7171_);
v___x_7175_ = lean_box(0);
v_isShared_7176_ = v_isSharedCheck_7184_;
goto v_resetjp_7174_;
}
v_resetjp_7174_:
{
size_t v_sz_7177_; size_t v___x_7178_; lean_object* v___x_7179_; lean_object* v___x_7180_; lean_object* v___x_7182_; 
v_sz_7177_ = lean_array_size(v_a_7172_);
v___x_7178_ = ((size_t)0ULL);
v___x_7179_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments_spec__0(v_sep_7167_, v_sz_7177_, v___x_7178_, v_a_7172_);
v___x_7180_ = l_Lean_Fmt_TaggedDoc_join(v___x_7179_);
if (v_isShared_7176_ == 0)
{
lean_ctor_set(v___x_7175_, 0, v___x_7180_);
v___x_7182_ = v___x_7175_;
goto v_reusejp_7181_;
}
else
{
lean_object* v_reuseFailAlloc_7183_; 
v_reuseFailAlloc_7183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7183_, 0, v___x_7180_);
lean_ctor_set(v_reuseFailAlloc_7183_, 1, v_a_7173_);
v___x_7182_ = v_reuseFailAlloc_7183_;
goto v_reusejp_7181_;
}
v_reusejp_7181_:
{
return v___x_7182_;
}
}
}
else
{
lean_object* v_a_7185_; lean_object* v_a_7186_; lean_object* v___x_7188_; uint8_t v_isShared_7189_; uint8_t v_isSharedCheck_7193_; 
lean_dec_ref(v_sep_7167_);
v_a_7185_ = lean_ctor_get(v___x_7171_, 0);
v_a_7186_ = lean_ctor_get(v___x_7171_, 1);
v_isSharedCheck_7193_ = !lean_is_exclusive(v___x_7171_);
if (v_isSharedCheck_7193_ == 0)
{
v___x_7188_ = v___x_7171_;
v_isShared_7189_ = v_isSharedCheck_7193_;
goto v_resetjp_7187_;
}
else
{
lean_inc(v_a_7186_);
lean_inc(v_a_7185_);
lean_dec(v___x_7171_);
v___x_7188_ = lean_box(0);
v_isShared_7189_ = v_isSharedCheck_7193_;
goto v_resetjp_7187_;
}
v_resetjp_7187_:
{
lean_object* v___x_7191_; 
if (v_isShared_7189_ == 0)
{
v___x_7191_ = v___x_7188_;
goto v_reusejp_7190_;
}
else
{
lean_object* v_reuseFailAlloc_7192_; 
v_reuseFailAlloc_7192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_7192_, 0, v_a_7185_);
lean_ctor_set(v_reuseFailAlloc_7192_, 1, v_a_7186_);
v___x_7191_ = v_reuseFailAlloc_7192_;
goto v_reusejp_7190_;
}
v_reusejp_7190_:
{
return v___x_7191_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg___boxed(lean_object* v_sep_7194_, lean_object* v_stxs_7195_, lean_object* v_a_7196_, lean_object* v_a_7197_){
_start:
{
lean_object* v_res_7198_; 
v_res_7198_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(v_sep_7194_, v_stxs_7195_, v_a_7196_, v_a_7197_);
lean_dec_ref(v_a_7196_);
lean_dec_ref(v_stxs_7195_);
return v_res_7198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments(lean_object* v_ks_7199_, lean_object* v_sep_7200_, lean_object* v_stxs_7201_, lean_object* v_a_7202_, lean_object* v_a_7203_){
_start:
{
lean_object* v___x_7204_; 
v___x_7204_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___redArg(v_sep_7200_, v_stxs_7201_, v_a_7202_, v_a_7203_);
return v___x_7204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments___boxed(lean_object* v_ks_7205_, lean_object* v_sep_7206_, lean_object* v_stxs_7207_, lean_object* v_a_7208_, lean_object* v_a_7209_){
_start:
{
lean_object* v_res_7210_; 
v_res_7210_ = l_Lean_Fmt_fmtTSepArrayWithRetainedIntermediateNewlinesAndComments(v_ks_7205_, v_sep_7206_, v_stxs_7207_, v_a_7208_, v_a_7209_);
lean_dec_ref(v_a_7208_);
lean_dec_ref(v_stxs_7207_);
lean_dec(v_ks_7205_);
return v_res_7210_;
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
