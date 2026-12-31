// Lean compiler output
// Module: Lean.Data.Markdown.Parser.Emphasis
// Imports: import Init.While import Init.Data.Vector.Basic public import Lean.Data.Markdown.Inline public import Lean.Data.Markdown.InlineCursor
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
lean_object* l_Lean_Markdown_instInhabitedInline_default(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_InlineSource_linesBetween(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_shrink___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Fin_mul(lean_object*, lean_object*, lean_object*);
lean_object* l_Fin_add(lean_object*, lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_subsliceClamped___redArg(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Markdown_instInhabitedDelimSequence_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(65, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Markdown_instInhabitedDelimSequence_default___redArg___closed__0 = (const lean_object*)&l_Lean_Markdown_instInhabitedDelimSequence_default___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_inline_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_inline_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_inline_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_delim_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_delim_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_delim_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineTok_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineTok_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineTok(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineTok___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_pushTokText___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_pushTokText(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_pushTokText___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Markdown_instInhabitedOpenerFrame_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(65, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Markdown_instInhabitedOpenerFrame_default___redArg___closed__0 = (const lean_object*)&l_Lean_Markdown_instInhabitedOpenerFrame_default___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenerFrame_default___redArg();
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenerFrame_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenerFrame_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenerFrame_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_instInhabitedOpenerFrame___redArg();
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_instInhabitedOpenerFrame___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_instInhabitedOpenerFrame(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_instInhabitedOpenerFrame___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg();
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter___redArg(lean_object*, uint32_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter(lean_object*, uint32_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_abandonOpener___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_abandonOpener(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_abandonOpener___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg___closed__0 = (const lean_object*)&l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_processEmphasis_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_processEmphasis_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_processEmphasis(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_processEmphasis___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice(lean_object* v_s_1_, lean_object* v_p_2_, lean_object* v_n_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; 
lean_inc(v_p_2_);
v___x_4_ = l_String_Slice_Pos_nextn(v_s_1_, v_p_2_, v_n_3_);
v___x_5_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5_, 0, v_p_2_);
lean_ctor_set(v___x_5_, 1, v___x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice___boxed(lean_object* v_s_6_, lean_object* v_p_7_, lean_object* v_n_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice(v_s_6_, v_p_7_, v_n_8_);
lean_dec_ref(v_s_6_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence_default___redArg(){
_start:
{
lean_object* v___x_15_; 
v___x_15_ = ((lean_object*)(l_Lean_Markdown_instInhabitedDelimSequence_default___redArg___closed__0));
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence_default___redArg___boxed(lean_object* v___dummy_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = l_Lean_Markdown_instInhabitedDelimSequence_default___redArg();
return v_res_17_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0(void){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = l_Lean_Markdown_instInhabitedDelimSequence_default___redArg();
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence_default(lean_object* v_s_19_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lean_obj_once(&l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0, &l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence_default___boxed(lean_object* v_s_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_Markdown_instInhabitedDelimSequence_default(v_s_21_);
lean_dec_ref(v_s_21_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence___redArg(){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = lean_obj_once(&l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0, &l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence___redArg___boxed(lean_object* v___dummy_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l_Lean_Markdown_instInhabitedDelimSequence___redArg();
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence(lean_object* v_a_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = lean_obj_once(&l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0, &l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedDelimSequence_default___closed__0);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedDelimSequence___boxed(lean_object* v_a_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Lean_Markdown_instInhabitedDelimSequence(v_a_29_);
lean_dec_ref(v_a_29_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorIdx___impl___redArg(lean_object* v_x_31_){
_start:
{
lean_object* v___x_32_; 
v___x_32_ = lean_obj_tag_nat(v_x_31_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorIdx___impl___redArg___boxed(lean_object* v_x_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Lean_Markdown_InlineTok_ctorIdx___impl___redArg(v_x_33_);
lean_dec_ref(v_x_33_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorIdx___impl(lean_object* v_s_35_, lean_object* v_x_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = lean_obj_tag_nat(v_x_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorIdx___impl___boxed(lean_object* v_s_38_, lean_object* v_x_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Lean_Markdown_InlineTok_ctorIdx___impl(v_s_38_, v_x_39_);
lean_dec_ref(v_x_39_);
lean_dec_ref(v_s_38_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorElim___redArg(lean_object* v_t_41_, lean_object* v_k_42_){
_start:
{
lean_object* v_i_43_; lean_object* v___x_44_; 
v_i_43_ = lean_ctor_get(v_t_41_, 0);
lean_inc_ref(v_i_43_);
lean_dec_ref(v_t_41_);
v___x_44_ = lean_apply_1(v_k_42_, v_i_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorElim(lean_object* v_s_45_, lean_object* v_motive_46_, lean_object* v_ctorIdx_47_, lean_object* v_t_48_, lean_object* v_h_49_, lean_object* v_k_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l_Lean_Markdown_InlineTok_ctorElim___redArg(v_t_48_, v_k_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_ctorElim___boxed(lean_object* v_s_52_, lean_object* v_motive_53_, lean_object* v_ctorIdx_54_, lean_object* v_t_55_, lean_object* v_h_56_, lean_object* v_k_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Lean_Markdown_InlineTok_ctorElim(v_s_52_, v_motive_53_, v_ctorIdx_54_, v_t_55_, v_h_56_, v_k_57_);
lean_dec(v_ctorIdx_54_);
lean_dec_ref(v_s_52_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_inline_elim___redArg(lean_object* v_t_59_, lean_object* v_inline_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_Lean_Markdown_InlineTok_ctorElim___redArg(v_t_59_, v_inline_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_inline_elim(lean_object* v_s_62_, lean_object* v_motive_63_, lean_object* v_t_64_, lean_object* v_h_65_, lean_object* v_inline_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = l_Lean_Markdown_InlineTok_ctorElim___redArg(v_t_64_, v_inline_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_inline_elim___boxed(lean_object* v_s_68_, lean_object* v_motive_69_, lean_object* v_t_70_, lean_object* v_h_71_, lean_object* v_inline_72_){
_start:
{
lean_object* v_res_73_; 
v_res_73_ = l_Lean_Markdown_InlineTok_inline_elim(v_s_68_, v_motive_69_, v_t_70_, v_h_71_, v_inline_72_);
lean_dec_ref(v_s_68_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_delim_elim___redArg(lean_object* v_t_74_, lean_object* v_delim_75_){
_start:
{
lean_object* v___x_76_; 
v___x_76_ = l_Lean_Markdown_InlineTok_ctorElim___redArg(v_t_74_, v_delim_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_delim_elim(lean_object* v_s_77_, lean_object* v_motive_78_, lean_object* v_t_79_, lean_object* v_h_80_, lean_object* v_delim_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = l_Lean_Markdown_InlineTok_ctorElim___redArg(v_t_79_, v_delim_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineTok_delim_elim___boxed(lean_object* v_s_83_, lean_object* v_motive_84_, lean_object* v_t_85_, lean_object* v_h_86_, lean_object* v_delim_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l_Lean_Markdown_InlineTok_delim_elim(v_s_83_, v_motive_84_, v_t_85_, v_h_86_, v_delim_87_);
lean_dec_ref(v_s_83_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineTok_default(lean_object* v_s_89_){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = l_Lean_Markdown_instInhabitedInline_default(v_s_89_);
v___x_91_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineTok_default___boxed(lean_object* v_s_92_){
_start:
{
lean_object* v_res_93_; 
v_res_93_ = l_Lean_Markdown_instInhabitedInlineTok_default(v_s_92_);
lean_dec_ref(v_s_92_);
return v_res_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineTok(lean_object* v_a_94_){
_start:
{
lean_object* v___x_95_; 
v___x_95_ = l_Lean_Markdown_instInhabitedInlineTok_default(v_a_94_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineTok___boxed(lean_object* v_a_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l_Lean_Markdown_instInhabitedInlineTok(v_a_96_);
lean_dec_ref(v_a_96_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_pushTokText___redArg(lean_object* v_out_98_, lean_object* v_textStart_99_, lean_object* v_pos_100_){
_start:
{
uint8_t v___x_101_; 
v___x_101_ = lean_nat_dec_lt(v_textStart_99_, v_pos_100_);
if (v___x_101_ == 0)
{
lean_dec(v_pos_100_);
lean_dec(v_textStart_99_);
return v_out_98_;
}
else
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_102_ = l_Lean_Markdown_subsliceClamped___redArg(v_textStart_99_, v_pos_100_);
v___x_103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_103_, 0, v___x_102_);
v___x_104_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_104_, 0, v___x_103_);
v___x_105_ = lean_array_push(v_out_98_, v___x_104_);
return v___x_105_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_pushTokText(lean_object* v_s_106_, lean_object* v_out_107_, lean_object* v_textStart_108_, lean_object* v_pos_109_){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = l_Lean_Markdown_pushTokText___redArg(v_out_107_, v_textStart_108_, v_pos_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_pushTokText___boxed(lean_object* v_s_111_, lean_object* v_out_112_, lean_object* v_textStart_113_, lean_object* v_pos_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = l_Lean_Markdown_pushTokText(v_s_111_, v_out_112_, v_textStart_113_, v_pos_114_);
lean_dec_ref(v_s_111_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenerFrame_default___redArg(){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = ((lean_object*)(l_Lean_Markdown_instInhabitedOpenerFrame_default___redArg___closed__0));
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenerFrame_default___redArg___boxed(lean_object* v___dummy_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_Lean_Markdown_instInhabitedOpenerFrame_default___redArg();
return v_res_123_;
}
}
static lean_object* _init_l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0(void){
_start:
{
lean_object* v___x_124_; 
v___x_124_ = l_Lean_Markdown_instInhabitedOpenerFrame_default___redArg();
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenerFrame_default(lean_object* v_s_125_){
_start:
{
lean_object* v___x_126_; 
v___x_126_ = lean_obj_once(&l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0, &l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedOpenerFrame_default___boxed(lean_object* v_s_127_){
_start:
{
lean_object* v_res_128_; 
v_res_128_ = l_Lean_Markdown_instInhabitedOpenerFrame_default(v_s_127_);
lean_dec_ref(v_s_127_);
return v_res_128_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_instInhabitedOpenerFrame___redArg(){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = lean_obj_once(&l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0, &l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_instInhabitedOpenerFrame___redArg___boxed(lean_object* v___dummy_131_){
_start:
{
lean_object* v_res_132_; 
v_res_132_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_instInhabitedOpenerFrame___redArg();
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_instInhabitedOpenerFrame(lean_object* v_a_133_){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = lean_obj_once(&l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0, &l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_instInhabitedOpenerFrame___boxed(lean_object* v_a_135_){
_start:
{
lean_object* v_res_136_; 
v_res_136_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_instInhabitedOpenerFrame(v_a_135_);
lean_dec_ref(v_a_135_);
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey___redArg(lean_object* v_seq_137_){
_start:
{
uint32_t v_ch_138_; lean_object* v_origLen_139_; uint8_t v_canOpen_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v_lenMod3_143_; lean_object* v___y_145_; uint32_t v___x_153_; uint8_t v___x_154_; 
v_ch_138_ = lean_ctor_get_uint32(v_seq_137_, sizeof(void*)*2);
v_origLen_139_ = lean_ctor_get(v_seq_137_, 1);
v_canOpen_140_ = lean_ctor_get_uint8(v_seq_137_, sizeof(void*)*2 + 4);
v___x_141_ = lean_unsigned_to_nat(12u);
v___x_142_ = lean_unsigned_to_nat(3u);
v_lenMod3_143_ = lean_nat_mod(v_origLen_139_, v___x_142_);
v___x_153_ = 42;
v___x_154_ = lean_uint32_dec_eq(v_ch_138_, v___x_153_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; 
v___x_155_ = lean_unsigned_to_nat(6u);
v___y_145_ = v___x_155_;
goto v___jp_144_;
}
else
{
lean_object* v___x_156_; 
v___x_156_ = lean_unsigned_to_nat(0u);
v___y_145_ = v___x_156_;
goto v___jp_144_;
}
v___jp_144_:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_146_ = lean_unsigned_to_nat(2u);
v___x_147_ = l_Fin_mul(v___x_141_, v_lenMod3_143_, v___x_146_);
lean_dec(v_lenMod3_143_);
v___x_148_ = l_Fin_add(v___x_141_, v___y_145_, v___x_147_);
lean_dec(v___x_147_);
if (v_canOpen_140_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_149_ = lean_unsigned_to_nat(0u);
v___x_150_ = l_Fin_add(v___x_141_, v___x_148_, v___x_149_);
lean_dec(v___x_148_);
return v___x_150_;
}
else
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = lean_unsigned_to_nat(1u);
v___x_152_ = l_Fin_add(v___x_141_, v___x_148_, v___x_151_);
lean_dec(v___x_148_);
return v___x_152_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey___redArg___boxed(lean_object* v_seq_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey___redArg(v_seq_157_);
lean_dec_ref(v_seq_157_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey(lean_object* v_s_159_, lean_object* v_seq_160_){
_start:
{
lean_object* v___x_161_; 
v___x_161_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey___redArg(v_seq_160_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey___boxed(lean_object* v_s_162_, lean_object* v_seq_163_){
_start:
{
lean_object* v_res_164_; 
v_res_164_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey(v_s_162_, v_seq_163_);
lean_dec_ref(v_seq_163_);
lean_dec_ref(v_s_162_);
return v_res_164_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__1(void){
_start:
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_167_ = lean_unsigned_to_nat(0u);
v___x_168_ = lean_unsigned_to_nat(12u);
v___x_169_ = lean_mk_array(v___x_168_, v___x_167_);
return v___x_169_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__2(void){
_start:
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_170_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__1, &l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__1_once, _init_l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__1);
v___x_171_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__0));
v___x_172_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_172_, 0, v___x_171_);
lean_ctor_set(v___x_172_, 1, v___x_171_);
lean_ctor_set(v___x_172_, 2, v___x_171_);
lean_ctor_set(v___x_172_, 3, v___x_170_);
return v___x_172_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg(){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__2, &l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__2_once, _init_l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__2);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___boxed(lean_object* v___dummy_175_){
_start:
{
lean_object* v_res_176_; 
v_res_176_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg();
return v_res_176_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___closed__0(void){
_start:
{
lean_object* v___x_177_; 
v___x_177_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg();
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty(lean_object* v_s_178_){
_start:
{
lean_object* v___x_179_; 
v___x_179_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___closed__0, &l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___closed__0);
return v___x_179_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___boxed(lean_object* v_s_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty(v_s_180_);
lean_dec_ref(v_s_180_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0___redArg(lean_object* v_as_182_, size_t v_i_183_, size_t v_stop_184_, lean_object* v_b_185_){
_start:
{
lean_object* v___y_187_; uint8_t v___x_191_; 
v___x_191_ = lean_usize_dec_eq(v_i_183_, v_stop_184_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; 
v___x_192_ = lean_array_uget_borrowed(v_as_182_, v_i_183_);
if (lean_obj_tag(v___x_192_) == 0)
{
lean_object* v_range_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v_range_193_ = lean_ctor_get(v___x_192_, 0);
v___x_194_ = lean_array_get_size(v_b_185_);
v___x_195_ = lean_unsigned_to_nat(1u);
v___x_196_ = lean_nat_sub(v___x_194_, v___x_195_);
v___x_197_ = lean_nat_dec_lt(v___x_196_, v___x_194_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; 
lean_dec(v___x_196_);
lean_inc_ref(v___x_192_);
v___x_198_ = lean_array_push(v_b_185_, v___x_192_);
v___y_187_ = v___x_198_;
goto v___jp_186_;
}
else
{
lean_object* v___x_199_; 
v___x_199_ = lean_array_fget(v_b_185_, v___x_196_);
lean_dec(v___x_196_);
if (lean_obj_tag(v___x_199_) == 0)
{
lean_object* v_range_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_216_; 
v_range_200_ = lean_ctor_get(v___x_199_, 0);
v_isSharedCheck_216_ = !lean_is_exclusive(v___x_199_);
if (v_isSharedCheck_216_ == 0)
{
v___x_202_ = v___x_199_;
v_isShared_203_ = v_isSharedCheck_216_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_range_200_);
lean_dec(v___x_199_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_216_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v_startInclusive_204_; lean_object* v_endExclusive_205_; lean_object* v_startInclusive_206_; lean_object* v_endExclusive_207_; uint8_t v_decide_208_; 
v_startInclusive_204_ = lean_ctor_get(v_range_200_, 0);
lean_inc(v_startInclusive_204_);
v_endExclusive_205_ = lean_ctor_get(v_range_200_, 1);
lean_inc(v_endExclusive_205_);
lean_dec_ref(v_range_200_);
v_startInclusive_206_ = lean_ctor_get(v_range_193_, 0);
v_endExclusive_207_ = lean_ctor_get(v_range_193_, 1);
v_decide_208_ = lean_nat_dec_eq(v_endExclusive_205_, v_startInclusive_206_);
lean_dec(v_endExclusive_205_);
if (v_decide_208_ == 0)
{
lean_object* v___x_209_; 
lean_dec(v_startInclusive_204_);
lean_del_object(v___x_202_);
lean_inc_ref(v___x_192_);
v___x_209_ = lean_array_push(v_b_185_, v___x_192_);
v___y_187_ = v___x_209_;
goto v___jp_186_;
}
else
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_213_; 
v___x_210_ = lean_array_pop(v_b_185_);
lean_inc(v_endExclusive_207_);
v___x_211_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_204_, v_endExclusive_207_);
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 0, v___x_211_);
v___x_213_ = v___x_202_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_211_);
v___x_213_ = v_reuseFailAlloc_215_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
lean_object* v___x_214_; 
v___x_214_ = lean_array_push(v___x_210_, v___x_213_);
v___y_187_ = v___x_214_;
goto v___jp_186_;
}
}
}
}
else
{
lean_object* v___x_217_; 
lean_dec(v___x_199_);
lean_inc_ref(v___x_192_);
v___x_217_ = lean_array_push(v_b_185_, v___x_192_);
v___y_187_ = v___x_217_;
goto v___jp_186_;
}
}
}
else
{
lean_object* v___x_218_; 
lean_inc(v___x_192_);
v___x_218_ = lean_array_push(v_b_185_, v___x_192_);
v___y_187_ = v___x_218_;
goto v___jp_186_;
}
}
else
{
return v_b_185_;
}
v___jp_186_:
{
size_t v___x_188_; size_t v___x_189_; 
v___x_188_ = ((size_t)1ULL);
v___x_189_ = lean_usize_add(v_i_183_, v___x_188_);
v_i_183_ = v___x_189_;
v_b_185_ = v___y_187_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0___redArg___boxed(lean_object* v_as_219_, lean_object* v_i_220_, lean_object* v_stop_221_, lean_object* v_b_222_){
_start:
{
size_t v_i_boxed_223_; size_t v_stop_boxed_224_; lean_object* v_res_225_; 
v_i_boxed_223_ = lean_unbox_usize(v_i_220_);
lean_dec(v_i_220_);
v_stop_boxed_224_ = lean_unbox_usize(v_stop_221_);
lean_dec(v_stop_221_);
v_res_225_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0___redArg(v_as_219_, v_i_boxed_223_, v_stop_boxed_224_, v_b_222_);
lean_dec_ref(v_as_219_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText(lean_object* v_s_226_, lean_object* v_inlines_227_){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v___x_228_ = lean_array_get_size(v_inlines_227_);
v___x_229_ = lean_mk_empty_array_with_capacity(v___x_228_);
v___x_230_ = lean_unsigned_to_nat(0u);
v___x_231_ = lean_nat_dec_lt(v___x_230_, v___x_228_);
if (v___x_231_ == 0)
{
return v___x_229_;
}
else
{
size_t v___x_232_; size_t v___x_233_; lean_object* v___x_234_; 
v___x_232_ = ((size_t)0ULL);
v___x_233_ = lean_usize_of_nat(v___x_228_);
v___x_234_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0___redArg(v_inlines_227_, v___x_232_, v___x_233_, v___x_229_);
return v___x_234_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText___boxed(lean_object* v_s_235_, lean_object* v_inlines_236_){
_start:
{
lean_object* v_res_237_; 
v_res_237_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText(v_s_235_, v_inlines_236_);
lean_dec_ref(v_inlines_236_);
lean_dec_ref(v_s_235_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0(lean_object* v_s_238_, lean_object* v_as_239_, size_t v_i_240_, size_t v_stop_241_, lean_object* v_b_242_){
_start:
{
lean_object* v___x_243_; 
v___x_243_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0___redArg(v_as_239_, v_i_240_, v_stop_241_, v_b_242_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0___boxed(lean_object* v_s_244_, lean_object* v_as_245_, lean_object* v_i_246_, lean_object* v_stop_247_, lean_object* v_b_248_){
_start:
{
size_t v_i_boxed_249_; size_t v_stop_boxed_250_; lean_object* v_res_251_; 
v_i_boxed_249_ = lean_unbox_usize(v_i_246_);
lean_dec(v_i_246_);
v_stop_boxed_250_ = lean_unbox_usize(v_stop_247_);
lean_dec(v_stop_247_);
v_res_251_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText_spec__0(v_s_244_, v_as_245_, v_i_boxed_249_, v_stop_boxed_250_, v_b_248_);
lean_dec_ref(v_as_245_);
lean_dec_ref(v_s_244_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit___redArg(lean_object* v_inl_252_, lean_object* v_a_253_){
_start:
{
lean_object* v_delimiters_254_; lean_object* v_output_255_; lean_object* v_mathOpeners_256_; lean_object* v_openersBottom_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_267_; 
v_delimiters_254_ = lean_ctor_get(v_a_253_, 0);
v_output_255_ = lean_ctor_get(v_a_253_, 1);
v_mathOpeners_256_ = lean_ctor_get(v_a_253_, 2);
v_openersBottom_257_ = lean_ctor_get(v_a_253_, 3);
v_isSharedCheck_267_ = !lean_is_exclusive(v_a_253_);
if (v_isSharedCheck_267_ == 0)
{
v___x_259_ = v_a_253_;
v_isShared_260_ = v_isSharedCheck_267_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_openersBottom_257_);
lean_inc(v_mathOpeners_256_);
lean_inc(v_output_255_);
lean_inc(v_delimiters_254_);
lean_dec(v_a_253_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_267_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_264_; 
v___x_261_ = lean_box(0);
v___x_262_ = lean_array_push(v_output_255_, v_inl_252_);
if (v_isShared_260_ == 0)
{
lean_ctor_set(v___x_259_, 1, v___x_262_);
v___x_264_ = v___x_259_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v_delimiters_254_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v___x_262_);
lean_ctor_set(v_reuseFailAlloc_266_, 2, v_mathOpeners_256_);
lean_ctor_set(v_reuseFailAlloc_266_, 3, v_openersBottom_257_);
v___x_264_ = v_reuseFailAlloc_266_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
lean_object* v___x_265_; 
v___x_265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_261_);
lean_ctor_set(v___x_265_, 1, v___x_264_);
return v___x_265_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit(lean_object* v_s_268_, lean_object* v_inl_269_, lean_object* v_a_270_, lean_object* v_a_271_){
_start:
{
lean_object* v___x_272_; 
v___x_272_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit___redArg(v_inl_269_, v_a_271_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit___boxed(lean_object* v_s_273_, lean_object* v_inl_274_, lean_object* v_a_275_, lean_object* v_a_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit(v_s_273_, v_inl_274_, v_a_275_, v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec_ref(v_s_273_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter_spec__0(lean_object* v_size_278_, size_t v_sz_279_, size_t v_i_280_, lean_object* v_bs_281_){
_start:
{
uint8_t v___x_282_; 
v___x_282_ = lean_usize_dec_lt(v_i_280_, v_sz_279_);
if (v___x_282_ == 0)
{
lean_dec(v_size_278_);
return v_bs_281_;
}
else
{
lean_object* v_v_283_; lean_object* v___x_284_; lean_object* v_bs_x27_285_; lean_object* v___y_287_; uint8_t v___x_292_; 
v_v_283_ = lean_array_uget(v_bs_281_, v_i_280_);
v___x_284_ = lean_unsigned_to_nat(0u);
v_bs_x27_285_ = lean_array_uset(v_bs_281_, v_i_280_, v___x_284_);
v___x_292_ = lean_nat_dec_le(v_v_283_, v_size_278_);
if (v___x_292_ == 0)
{
lean_dec(v_v_283_);
lean_inc(v_size_278_);
v___y_287_ = v_size_278_;
goto v___jp_286_;
}
else
{
v___y_287_ = v_v_283_;
goto v___jp_286_;
}
v___jp_286_:
{
size_t v___x_288_; size_t v___x_289_; lean_object* v___x_290_; 
v___x_288_ = ((size_t)1ULL);
v___x_289_ = lean_usize_add(v_i_280_, v___x_288_);
v___x_290_ = lean_array_uset(v_bs_x27_285_, v_i_280_, v___y_287_);
v_i_280_ = v___x_289_;
v_bs_281_ = v___x_290_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter_spec__0___boxed(lean_object* v_size_293_, lean_object* v_sz_294_, lean_object* v_i_295_, lean_object* v_bs_296_){
_start:
{
size_t v_sz_boxed_297_; size_t v_i_boxed_298_; lean_object* v_res_299_; 
v_sz_boxed_297_ = lean_unbox_usize(v_sz_294_);
lean_dec(v_sz_294_);
v_i_boxed_298_ = lean_unbox_usize(v_i_295_);
lean_dec(v_i_295_);
v_res_299_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter_spec__0(v_size_293_, v_sz_boxed_297_, v_i_boxed_298_, v_bs_296_);
return v_res_299_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter___redArg(lean_object* v_s_300_, uint32_t v_ch_301_, lean_object* v_startPos_302_, lean_object* v_origLen_303_, lean_object* v_remaining_304_, uint8_t v_canClose_305_, lean_object* v_a_306_){
_start:
{
lean_object* v_delimiters_307_; lean_object* v_output_308_; lean_object* v_mathOpeners_309_; lean_object* v_openersBottom_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_329_; 
v_delimiters_307_ = lean_ctor_get(v_a_306_, 0);
v_output_308_ = lean_ctor_get(v_a_306_, 1);
v_mathOpeners_309_ = lean_ctor_get(v_a_306_, 2);
v_openersBottom_310_ = lean_ctor_get(v_a_306_, 3);
v_isSharedCheck_329_ = !lean_is_exclusive(v_a_306_);
if (v_isSharedCheck_329_ == 0)
{
v___x_312_ = v_a_306_;
v_isShared_313_ = v_isSharedCheck_329_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_openersBottom_310_);
lean_inc(v_mathOpeners_309_);
lean_inc(v_output_308_);
lean_inc(v_delimiters_307_);
lean_dec(v_a_306_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_329_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
lean_object* v___x_314_; lean_object* v_size_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; size_t v_sz_322_; size_t v___x_323_; lean_object* v___x_324_; lean_object* v___x_326_; 
v___x_314_ = lean_box(0);
v_size_315_ = lean_array_get_size(v_delimiters_307_);
v___x_316_ = lean_array_get_size(v_output_308_);
lean_inc(v_remaining_304_);
lean_inc(v_startPos_302_);
v___x_317_ = lean_alloc_ctor(0, 4, 5);
lean_ctor_set(v___x_317_, 0, v_startPos_302_);
lean_ctor_set(v___x_317_, 1, v_origLen_303_);
lean_ctor_set(v___x_317_, 2, v_remaining_304_);
lean_ctor_set(v___x_317_, 3, v___x_316_);
lean_ctor_set_uint32(v___x_317_, sizeof(void*)*4, v_ch_301_);
lean_ctor_set_uint8(v___x_317_, sizeof(void*)*4 + 4, v_canClose_305_);
v___x_318_ = lean_array_push(v_delimiters_307_, v___x_317_);
v___x_319_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice(v_s_300_, v_startPos_302_, v_remaining_304_);
v___x_320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
v___x_321_ = lean_array_push(v_output_308_, v___x_320_);
v_sz_322_ = lean_array_size(v_openersBottom_310_);
v___x_323_ = ((size_t)0ULL);
v___x_324_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter_spec__0(v_size_315_, v_sz_322_, v___x_323_, v_openersBottom_310_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 3, v___x_324_);
lean_ctor_set(v___x_312_, 1, v___x_321_);
lean_ctor_set(v___x_312_, 0, v___x_318_);
v___x_326_ = v___x_312_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_328_; 
v_reuseFailAlloc_328_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_328_, 0, v___x_318_);
lean_ctor_set(v_reuseFailAlloc_328_, 1, v___x_321_);
lean_ctor_set(v_reuseFailAlloc_328_, 2, v_mathOpeners_309_);
lean_ctor_set(v_reuseFailAlloc_328_, 3, v___x_324_);
v___x_326_ = v_reuseFailAlloc_328_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
lean_object* v___x_327_; 
v___x_327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_314_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
return v___x_327_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter___redArg___boxed(lean_object* v_s_330_, lean_object* v_ch_331_, lean_object* v_startPos_332_, lean_object* v_origLen_333_, lean_object* v_remaining_334_, lean_object* v_canClose_335_, lean_object* v_a_336_){
_start:
{
uint32_t v_ch_boxed_337_; uint8_t v_canClose_boxed_338_; lean_object* v_res_339_; 
v_ch_boxed_337_ = lean_unbox_uint32(v_ch_331_);
lean_dec(v_ch_331_);
v_canClose_boxed_338_ = lean_unbox(v_canClose_335_);
v_res_339_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter___redArg(v_s_330_, v_ch_boxed_337_, v_startPos_332_, v_origLen_333_, v_remaining_334_, v_canClose_boxed_338_, v_a_336_);
lean_dec_ref(v_s_330_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter(lean_object* v_s_340_, uint32_t v_ch_341_, lean_object* v_startPos_342_, lean_object* v_origLen_343_, lean_object* v_remaining_344_, uint8_t v_canClose_345_, lean_object* v_a_346_, lean_object* v_a_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter___redArg(v_s_340_, v_ch_341_, v_startPos_342_, v_origLen_343_, v_remaining_344_, v_canClose_345_, v_a_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter___boxed(lean_object* v_s_349_, lean_object* v_ch_350_, lean_object* v_startPos_351_, lean_object* v_origLen_352_, lean_object* v_remaining_353_, lean_object* v_canClose_354_, lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
uint32_t v_ch_boxed_357_; uint8_t v_canClose_boxed_358_; lean_object* v_res_359_; 
v_ch_boxed_357_ = lean_unbox_uint32(v_ch_350_);
lean_dec(v_ch_350_);
v_canClose_boxed_358_ = lean_unbox(v_canClose_354_);
v_res_359_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter(v_s_349_, v_ch_boxed_357_, v_startPos_351_, v_origLen_352_, v_remaining_353_, v_canClose_boxed_358_, v_a_355_, v_a_356_);
lean_dec_ref(v_a_355_);
lean_dec_ref(v_s_349_);
return v_res_359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_abandonOpener___redArg(lean_object* v_a_360_){
_start:
{
lean_object* v_delimiters_361_; lean_object* v_output_362_; lean_object* v_mathOpeners_363_; lean_object* v_openersBottom_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_374_; 
v_delimiters_361_ = lean_ctor_get(v_a_360_, 0);
v_output_362_ = lean_ctor_get(v_a_360_, 1);
v_mathOpeners_363_ = lean_ctor_get(v_a_360_, 2);
v_openersBottom_364_ = lean_ctor_get(v_a_360_, 3);
v_isSharedCheck_374_ = !lean_is_exclusive(v_a_360_);
if (v_isSharedCheck_374_ == 0)
{
v___x_366_ = v_a_360_;
v_isShared_367_ = v_isSharedCheck_374_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_openersBottom_364_);
lean_inc(v_mathOpeners_363_);
lean_inc(v_output_362_);
lean_inc(v_delimiters_361_);
lean_dec(v_a_360_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_374_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_371_; 
v___x_368_ = lean_box(0);
v___x_369_ = lean_array_pop(v_delimiters_361_);
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 0, v___x_369_);
v___x_371_ = v___x_366_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v___x_369_);
lean_ctor_set(v_reuseFailAlloc_373_, 1, v_output_362_);
lean_ctor_set(v_reuseFailAlloc_373_, 2, v_mathOpeners_363_);
lean_ctor_set(v_reuseFailAlloc_373_, 3, v_openersBottom_364_);
v___x_371_ = v_reuseFailAlloc_373_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
lean_object* v___x_372_; 
v___x_372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_372_, 0, v___x_368_);
lean_ctor_set(v___x_372_, 1, v___x_371_);
return v___x_372_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_abandonOpener(lean_object* v_s_375_, lean_object* v_a_376_, lean_object* v_a_377_){
_start:
{
lean_object* v___x_378_; 
v___x_378_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_abandonOpener___redArg(v_a_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_abandonOpener___boxed(lean_object* v_s_379_, lean_object* v_a_380_, lean_object* v_a_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_abandonOpener(v_s_379_, v_a_380_, v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec_ref(v_s_379_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched_spec__0(lean_object* v___x_383_, lean_object* v_as_384_, size_t v_i_385_, size_t v_stop_386_, lean_object* v_b_387_){
_start:
{
lean_object* v___y_389_; uint8_t v___x_393_; 
v___x_393_ = lean_usize_dec_eq(v_i_385_, v_stop_386_);
if (v___x_393_ == 0)
{
lean_object* v___x_394_; lean_object* v_snd_395_; lean_object* v_snd_396_; uint8_t v___x_397_; 
v___x_394_ = lean_array_uget_borrowed(v_as_384_, v_i_385_);
v_snd_395_ = lean_ctor_get(v___x_394_, 1);
v_snd_396_ = lean_ctor_get(v_snd_395_, 1);
v___x_397_ = lean_nat_dec_le(v_snd_396_, v___x_383_);
if (v___x_397_ == 0)
{
v___y_389_ = v_b_387_;
goto v___jp_388_;
}
else
{
lean_object* v___x_398_; 
lean_inc(v___x_394_);
v___x_398_ = lean_array_push(v_b_387_, v___x_394_);
v___y_389_ = v___x_398_;
goto v___jp_388_;
}
}
else
{
return v_b_387_;
}
v___jp_388_:
{
size_t v___x_390_; size_t v___x_391_; 
v___x_390_ = ((size_t)1ULL);
v___x_391_ = lean_usize_add(v_i_385_, v___x_390_);
v_i_385_ = v___x_391_;
v_b_387_ = v___y_389_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched_spec__0___boxed(lean_object* v___x_399_, lean_object* v_as_400_, lean_object* v_i_401_, lean_object* v_stop_402_, lean_object* v_b_403_){
_start:
{
size_t v_i_boxed_404_; size_t v_stop_boxed_405_; lean_object* v_res_406_; 
v_i_boxed_404_ = lean_unbox_usize(v_i_401_);
lean_dec(v_i_401_);
v_stop_boxed_405_ = lean_unbox_usize(v_stop_402_);
lean_dec(v_stop_402_);
v_res_406_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched_spec__0(v___x_399_, v_as_400_, v_i_boxed_404_, v_stop_boxed_405_, v_b_403_);
lean_dec_ref(v_as_400_);
lean_dec(v___x_399_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg(lean_object* v_s_409_, lean_object* v_matchLen_410_, lean_object* v_openDelim_411_, lean_object* v_closeDelim_412_, lean_object* v_a_413_){
_start:
{
lean_object* v_delimiters_414_; lean_object* v_output_415_; lean_object* v_mathOpeners_416_; lean_object* v_openersBottom_417_; lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_481_; 
v_delimiters_414_ = lean_ctor_get(v_a_413_, 0);
v_output_415_ = lean_ctor_get(v_a_413_, 1);
v_mathOpeners_416_ = lean_ctor_get(v_a_413_, 2);
v_openersBottom_417_ = lean_ctor_get(v_a_413_, 3);
v_isSharedCheck_481_ = !lean_is_exclusive(v_a_413_);
if (v_isSharedCheck_481_ == 0)
{
v___x_419_ = v_a_413_;
v_isShared_420_ = v_isSharedCheck_481_;
goto v_resetjp_418_;
}
else
{
lean_inc(v_openersBottom_417_);
lean_inc(v_mathOpeners_416_);
lean_inc(v_output_415_);
lean_inc(v_delimiters_414_);
lean_dec(v_a_413_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_481_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; uint32_t v_ch_426_; lean_object* v_startPos_427_; lean_object* v_origLen_428_; lean_object* v_remaining_429_; uint8_t v_canClose_430_; lean_object* v_outIdx_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_480_; 
v___x_421_ = lean_obj_once(&l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0, &l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0);
v___x_422_ = lean_array_get_size(v_delimiters_414_);
v___x_423_ = lean_unsigned_to_nat(1u);
v___x_424_ = lean_nat_sub(v___x_422_, v___x_423_);
v___x_425_ = lean_array_get(v___x_421_, v_delimiters_414_, v___x_424_);
lean_dec(v___x_424_);
v_ch_426_ = lean_ctor_get_uint32(v___x_425_, sizeof(void*)*4);
v_startPos_427_ = lean_ctor_get(v___x_425_, 0);
v_origLen_428_ = lean_ctor_get(v___x_425_, 1);
v_remaining_429_ = lean_ctor_get(v___x_425_, 2);
v_canClose_430_ = lean_ctor_get_uint8(v___x_425_, sizeof(void*)*4 + 4);
v_outIdx_431_ = lean_ctor_get(v___x_425_, 3);
v_isSharedCheck_480_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_480_ == 0)
{
v___x_433_ = v___x_425_;
v_isShared_434_ = v_isSharedCheck_480_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_outIdx_431_);
lean_inc(v_remaining_429_);
lean_inc(v_origLen_428_);
lean_inc(v_startPos_427_);
lean_dec(v___x_425_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_480_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___y_439_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v___y_465_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_435_ = lean_nat_sub(v_remaining_429_, v_matchLen_410_);
lean_dec(v_remaining_429_);
v___x_436_ = lean_box(0);
v___x_437_ = lean_nat_add(v_outIdx_431_, v___x_423_);
v___x_473_ = lean_array_get_size(v_output_415_);
lean_inc(v___x_437_);
v___x_474_ = l_Array_extract___redArg(v_output_415_, v___x_437_, v___x_473_);
v___x_475_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText(v_s_409_, v___x_474_);
lean_dec_ref(v___x_474_);
v___x_476_ = lean_unsigned_to_nat(2u);
v___x_477_ = lean_nat_dec_eq(v_matchLen_410_, v___x_476_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; 
v___x_478_ = lean_alloc_ctor(2, 3, 0);
lean_ctor_set(v___x_478_, 0, v_openDelim_411_);
lean_ctor_set(v___x_478_, 1, v___x_475_);
lean_ctor_set(v___x_478_, 2, v_closeDelim_412_);
v___y_465_ = v___x_478_;
goto v___jp_464_;
}
else
{
lean_object* v___x_479_; 
v___x_479_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v___x_479_, 0, v_openDelim_411_);
lean_ctor_set(v___x_479_, 1, v___x_475_);
lean_ctor_set(v___x_479_, 2, v_closeDelim_412_);
v___y_465_ = v___x_479_;
goto v___jp_464_;
}
v___jp_438_:
{
uint8_t v___x_442_; 
v___x_442_ = lean_nat_dec_eq(v___x_435_, v___y_440_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; lean_object* v___x_445_; 
v___x_443_ = lean_array_pop(v_delimiters_414_);
lean_inc(v_outIdx_431_);
lean_inc(v___x_435_);
lean_inc(v_startPos_427_);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 2, v___x_435_);
v___x_445_ = v___x_433_;
goto v_reusejp_444_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 4, 5);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v_startPos_427_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v_origLen_428_);
lean_ctor_set(v_reuseFailAlloc_456_, 2, v___x_435_);
lean_ctor_set(v_reuseFailAlloc_456_, 3, v_outIdx_431_);
lean_ctor_set_uint32(v_reuseFailAlloc_456_, sizeof(void*)*4, v_ch_426_);
lean_ctor_set_uint8(v_reuseFailAlloc_456_, sizeof(void*)*4 + 4, v_canClose_430_);
v___x_445_ = v_reuseFailAlloc_456_;
goto v_reusejp_444_;
}
v_reusejp_444_:
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_453_; 
v___x_446_ = lean_array_push(v___x_443_, v___x_445_);
v___x_447_ = l_Array_shrink___redArg(v_output_415_, v___x_437_);
lean_dec(v___x_437_);
v___x_448_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice(v_s_409_, v_startPos_427_, v___x_435_);
v___x_449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_449_, 0, v___x_448_);
v___x_450_ = lean_array_set(v___x_447_, v_outIdx_431_, v___x_449_);
lean_dec(v_outIdx_431_);
v___x_451_ = lean_array_push(v___x_450_, v___y_439_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 2, v___y_441_);
lean_ctor_set(v___x_419_, 1, v___x_451_);
lean_ctor_set(v___x_419_, 0, v___x_446_);
v___x_453_ = v___x_419_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_446_);
lean_ctor_set(v_reuseFailAlloc_455_, 1, v___x_451_);
lean_ctor_set(v_reuseFailAlloc_455_, 2, v___y_441_);
lean_ctor_set(v_reuseFailAlloc_455_, 3, v_openersBottom_417_);
v___x_453_ = v_reuseFailAlloc_455_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
lean_object* v___x_454_; 
v___x_454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_454_, 0, v___x_436_);
lean_ctor_set(v___x_454_, 1, v___x_453_);
return v___x_454_;
}
}
}
else
{
lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_461_; 
lean_dec(v___x_437_);
lean_dec(v___x_435_);
lean_del_object(v___x_433_);
lean_dec(v_origLen_428_);
lean_dec(v_startPos_427_);
v___x_457_ = lean_array_pop(v_delimiters_414_);
v___x_458_ = l_Array_shrink___redArg(v_output_415_, v_outIdx_431_);
lean_dec(v_outIdx_431_);
v___x_459_ = lean_array_push(v___x_458_, v___y_439_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 2, v___y_441_);
lean_ctor_set(v___x_419_, 1, v___x_459_);
lean_ctor_set(v___x_419_, 0, v___x_457_);
v___x_461_ = v___x_419_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_457_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v___x_459_);
lean_ctor_set(v_reuseFailAlloc_463_, 2, v___y_441_);
lean_ctor_set(v_reuseFailAlloc_463_, 3, v_openersBottom_417_);
v___x_461_ = v_reuseFailAlloc_463_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
lean_object* v___x_462_; 
v___x_462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_462_, 0, v___x_436_);
lean_ctor_set(v___x_462_, 1, v___x_461_);
return v___x_462_;
}
}
}
v___jp_464_:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; uint8_t v___x_469_; 
v___x_466_ = lean_unsigned_to_nat(0u);
v___x_467_ = lean_array_get_size(v_mathOpeners_416_);
v___x_468_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg___closed__0));
v___x_469_ = lean_nat_dec_lt(v___x_466_, v___x_467_);
if (v___x_469_ == 0)
{
lean_dec_ref(v_mathOpeners_416_);
v___y_439_ = v___y_465_;
v___y_440_ = v___x_466_;
v___y_441_ = v___x_468_;
goto v___jp_438_;
}
else
{
size_t v___x_470_; size_t v___x_471_; lean_object* v___x_472_; 
v___x_470_ = ((size_t)0ULL);
v___x_471_ = lean_usize_of_nat(v___x_467_);
v___x_472_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched_spec__0(v_outIdx_431_, v_mathOpeners_416_, v___x_470_, v___x_471_, v___x_468_);
lean_dec_ref(v_mathOpeners_416_);
v___y_439_ = v___y_465_;
v___y_440_ = v___x_466_;
v___y_441_ = v___x_472_;
goto v___jp_438_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg___boxed(lean_object* v_s_482_, lean_object* v_matchLen_483_, lean_object* v_openDelim_484_, lean_object* v_closeDelim_485_, lean_object* v_a_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg(v_s_482_, v_matchLen_483_, v_openDelim_484_, v_closeDelim_485_, v_a_486_);
lean_dec(v_matchLen_483_);
lean_dec_ref(v_s_482_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched(lean_object* v_s_488_, lean_object* v_matchLen_489_, lean_object* v_openDelim_490_, lean_object* v_closeDelim_491_, lean_object* v_a_492_, lean_object* v_a_493_){
_start:
{
lean_object* v___x_494_; 
v___x_494_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg(v_s_488_, v_matchLen_489_, v_openDelim_490_, v_closeDelim_491_, v_a_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___boxed(lean_object* v_s_495_, lean_object* v_matchLen_496_, lean_object* v_openDelim_497_, lean_object* v_closeDelim_498_, lean_object* v_a_499_, lean_object* v_a_500_){
_start:
{
lean_object* v_res_501_; 
v_res_501_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched(v_s_495_, v_matchLen_496_, v_openDelim_497_, v_closeDelim_498_, v_a_499_, v_a_500_);
lean_dec_ref(v_a_499_);
lean_dec(v_matchLen_496_);
lean_dec_ref(v_s_495_);
return v_res_501_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis___redArg(lean_object* v_s_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_output_504_; lean_object* v_mathOpeners_505_; lean_object* v_openersBottom_506_; lean_object* v___x_508_; uint8_t v_isShared_509_; uint8_t v_isSharedCheck_516_; 
v_output_504_ = lean_ctor_get(v_a_503_, 1);
v_mathOpeners_505_ = lean_ctor_get(v_a_503_, 2);
v_openersBottom_506_ = lean_ctor_get(v_a_503_, 3);
v_isSharedCheck_516_ = !lean_is_exclusive(v_a_503_);
if (v_isSharedCheck_516_ == 0)
{
lean_object* v_unused_517_; 
v_unused_517_ = lean_ctor_get(v_a_503_, 0);
lean_dec(v_unused_517_);
v___x_508_ = v_a_503_;
v_isShared_509_ = v_isSharedCheck_516_;
goto v_resetjp_507_;
}
else
{
lean_inc(v_openersBottom_506_);
lean_inc(v_mathOpeners_505_);
lean_inc(v_output_504_);
lean_dec(v_a_503_);
v___x_508_ = lean_box(0);
v_isShared_509_ = v_isSharedCheck_516_;
goto v_resetjp_507_;
}
v_resetjp_507_:
{
lean_object* v___x_510_; lean_object* v___x_512_; 
v___x_510_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__0));
lean_inc_ref(v_output_504_);
if (v_isShared_509_ == 0)
{
lean_ctor_set(v___x_508_, 0, v___x_510_);
v___x_512_ = v___x_508_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_515_; 
v_reuseFailAlloc_515_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_515_, 0, v___x_510_);
lean_ctor_set(v_reuseFailAlloc_515_, 1, v_output_504_);
lean_ctor_set(v_reuseFailAlloc_515_, 2, v_mathOpeners_505_);
lean_ctor_set(v_reuseFailAlloc_515_, 3, v_openersBottom_506_);
v___x_512_ = v_reuseFailAlloc_515_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_coalesceText(v_s_502_, v_output_504_);
lean_dec_ref(v_output_504_);
v___x_514_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_514_, 0, v___x_513_);
lean_ctor_set(v___x_514_, 1, v___x_512_);
return v___x_514_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis___redArg___boxed(lean_object* v_s_518_, lean_object* v_a_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis___redArg(v_s_518_, v_a_519_);
lean_dec_ref(v_s_518_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis(lean_object* v_s_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis___redArg(v_s_521_, v_a_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis___boxed(lean_object* v_s_525_, lean_object* v_a_526_, lean_object* v_a_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis(v_s_525_, v_a_526_, v_a_527_);
lean_dec_ref(v_a_526_);
lean_dec_ref(v_s_525_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg(lean_object* v_bottom_531_, lean_object* v_stack_532_, lean_object* v_seq_533_, lean_object* v_a_534_){
_start:
{
lean_object* v_snd_535_; lean_object* v___x_537_; uint8_t v_isShared_538_; uint8_t v_isSharedCheck_579_; 
v_snd_535_ = lean_ctor_get(v_a_534_, 1);
v_isSharedCheck_579_ = !lean_is_exclusive(v_a_534_);
if (v_isSharedCheck_579_ == 0)
{
lean_object* v_unused_580_; 
v_unused_580_ = lean_ctor_get(v_a_534_, 0);
lean_dec(v_unused_580_);
v___x_537_ = v_a_534_;
v_isShared_538_ = v_isSharedCheck_579_;
goto v_resetjp_536_;
}
else
{
lean_inc(v_snd_535_);
lean_dec(v_a_534_);
v___x_537_ = lean_box(0);
v_isShared_538_ = v_isSharedCheck_579_;
goto v_resetjp_536_;
}
v_resetjp_536_:
{
lean_object* v___x_539_; uint8_t v___x_540_; 
v___x_539_ = lean_box(0);
v___x_540_ = lean_nat_dec_lt(v_bottom_531_, v_snd_535_);
if (v___x_540_ == 0)
{
lean_object* v___x_542_; 
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 0, v___x_539_);
v___x_542_ = v___x_537_;
goto v_reusejp_541_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v_snd_535_);
v___x_542_ = v_reuseFailAlloc_543_;
goto v_reusejp_541_;
}
v_reusejp_541_:
{
return v___x_542_;
}
}
else
{
lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_555_; uint8_t v___x_556_; 
v___x_544_ = lean_unsigned_to_nat(1u);
v___x_545_ = lean_nat_sub(v_snd_535_, v___x_544_);
lean_dec(v_snd_535_);
v___x_555_ = lean_array_get_size(v_stack_532_);
v___x_556_ = lean_nat_dec_lt(v___x_545_, v___x_555_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; lean_object* v___x_558_; 
lean_del_object(v___x_537_);
v___x_557_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg___closed__0));
v___x_558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_558_, 0, v___x_557_);
lean_ctor_set(v___x_558_, 1, v___x_545_);
return v___x_558_;
}
else
{
lean_object* v___x_559_; uint32_t v_ch_560_; lean_object* v_origLen_561_; uint8_t v_canClose_562_; uint32_t v_ch_563_; lean_object* v_origLen_564_; uint8_t v_canOpen_565_; uint8_t v___x_566_; 
v___x_559_ = lean_array_fget_borrowed(v_stack_532_, v___x_545_);
v_ch_560_ = lean_ctor_get_uint32(v___x_559_, sizeof(void*)*4);
v_origLen_561_ = lean_ctor_get(v___x_559_, 1);
v_canClose_562_ = lean_ctor_get_uint8(v___x_559_, sizeof(void*)*4 + 4);
v_ch_563_ = lean_ctor_get_uint32(v_seq_533_, sizeof(void*)*2);
v_origLen_564_ = lean_ctor_get(v_seq_533_, 1);
v_canOpen_565_ = lean_ctor_get_uint8(v_seq_533_, sizeof(void*)*2 + 4);
v___x_566_ = lean_uint32_dec_eq(v_ch_560_, v_ch_563_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; 
lean_del_object(v___x_537_);
v___x_567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_567_, 0, v___x_539_);
lean_ctor_set(v___x_567_, 1, v___x_545_);
v_a_534_ = v___x_567_;
goto _start;
}
else
{
lean_object* v___x_569_; 
v___x_569_ = lean_nat_add(v_origLen_561_, v_origLen_564_);
if (v_canClose_562_ == 0)
{
if (v_canOpen_565_ == 0)
{
lean_dec(v___x_569_);
lean_del_object(v___x_537_);
goto v___jp_551_;
}
else
{
goto v___jp_570_;
}
}
else
{
goto v___jp_570_;
}
v___jp_570_:
{
lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; uint8_t v___x_574_; 
v___x_571_ = lean_unsigned_to_nat(3u);
v___x_572_ = lean_nat_mod(v___x_569_, v___x_571_);
lean_dec(v___x_569_);
v___x_573_ = lean_unsigned_to_nat(0u);
v___x_574_ = lean_nat_dec_eq(v___x_572_, v___x_573_);
lean_dec(v___x_572_);
if (v___x_574_ == 0)
{
lean_del_object(v___x_537_);
goto v___jp_551_;
}
else
{
lean_object* v___x_575_; uint8_t v___x_576_; 
v___x_575_ = lean_nat_mod(v_origLen_561_, v___x_571_);
v___x_576_ = lean_nat_dec_eq(v___x_575_, v___x_573_);
lean_dec(v___x_575_);
if (v___x_576_ == 0)
{
goto v___jp_546_;
}
else
{
lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_577_ = lean_nat_mod(v_origLen_564_, v___x_571_);
v___x_578_ = lean_nat_dec_eq(v___x_577_, v___x_573_);
lean_dec(v___x_577_);
if (v___x_578_ == 0)
{
goto v___jp_546_;
}
else
{
lean_del_object(v___x_537_);
goto v___jp_551_;
}
}
}
}
}
}
v___jp_546_:
{
lean_object* v___x_548_; 
if (v_isShared_538_ == 0)
{
lean_ctor_set(v___x_537_, 1, v___x_545_);
lean_ctor_set(v___x_537_, 0, v___x_539_);
v___x_548_ = v___x_537_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v___x_539_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v___x_545_);
v___x_548_ = v_reuseFailAlloc_550_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
v_a_534_ = v___x_548_;
goto _start;
}
}
v___jp_551_:
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
lean_inc(v___x_545_);
v___x_552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_552_, 0, v___x_545_);
v___x_553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_553_, 0, v___x_552_);
v___x_554_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
lean_ctor_set(v___x_554_, 1, v___x_545_);
return v___x_554_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg___boxed(lean_object* v_bottom_581_, lean_object* v_stack_582_, lean_object* v_seq_583_, lean_object* v_a_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg(v_bottom_581_, v_stack_582_, v_seq_583_, v_a_584_);
lean_dec_ref(v_seq_583_);
lean_dec_ref(v_stack_582_);
lean_dec(v_bottom_581_);
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener___redArg(lean_object* v_stack_586_, lean_object* v_seq_587_, lean_object* v_bottom_588_){
_start:
{
lean_object* v_i_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v_fst_593_; 
v_i_589_ = lean_array_get_size(v_stack_586_);
v___x_590_ = lean_box(0);
v___x_591_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
lean_ctor_set(v___x_591_, 1, v_i_589_);
v___x_592_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg(v_bottom_588_, v_stack_586_, v_seq_587_, v___x_591_);
v_fst_593_ = lean_ctor_get(v___x_592_, 0);
lean_inc(v_fst_593_);
lean_dec_ref(v___x_592_);
if (!lean_is_scalar(v_fst_593_))
{
lean_object* v_val_594_; 
v_val_594_ = lean_ctor_get(v_fst_593_, 0);
lean_inc(v_val_594_);
lean_dec_ref_known(v_fst_593_, 1);
return v_val_594_;
}
else
{
return v___x_590_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener___redArg___boxed(lean_object* v_stack_595_, lean_object* v_seq_596_, lean_object* v_bottom_597_){
_start:
{
lean_object* v_res_598_; 
v_res_598_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener___redArg(v_stack_595_, v_seq_596_, v_bottom_597_);
lean_dec(v_bottom_597_);
lean_dec_ref(v_seq_596_);
lean_dec_ref(v_stack_595_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener(lean_object* v_s_599_, lean_object* v_stack_600_, lean_object* v_seq_601_, lean_object* v_bottom_602_){
_start:
{
lean_object* v___x_603_; 
v___x_603_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener___redArg(v_stack_600_, v_seq_601_, v_bottom_602_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener___boxed(lean_object* v_s_604_, lean_object* v_stack_605_, lean_object* v_seq_606_, lean_object* v_bottom_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener(v_s_604_, v_stack_605_, v_seq_606_, v_bottom_607_);
lean_dec(v_bottom_607_);
lean_dec_ref(v_seq_606_);
lean_dec_ref(v_stack_605_);
lean_dec_ref(v_s_604_);
return v_res_608_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0(lean_object* v_bottom_609_, lean_object* v_stack_610_, lean_object* v_seq_611_, lean_object* v_inst_612_, lean_object* v_a_613_){
_start:
{
lean_object* v___x_614_; 
v___x_614_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___redArg(v_bottom_609_, v_stack_610_, v_seq_611_, v_a_613_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0___boxed(lean_object* v_bottom_615_, lean_object* v_stack_616_, lean_object* v_seq_617_, lean_object* v_inst_618_, lean_object* v_a_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener_spec__0(v_bottom_615_, v_stack_616_, v_seq_617_, v_inst_618_, v_a_619_);
lean_dec_ref(v_seq_617_);
lean_dec_ref(v_stack_616_);
lean_dec(v_bottom_615_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0___redArg(lean_object* v_val_621_, lean_object* v___y_622_){
_start:
{
lean_object* v_delimiters_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; uint8_t v___x_627_; 
v_delimiters_623_ = lean_ctor_get(v___y_622_, 0);
v___x_624_ = lean_unsigned_to_nat(1u);
v___x_625_ = lean_nat_add(v_val_621_, v___x_624_);
v___x_626_ = lean_array_get_size(v_delimiters_623_);
v___x_627_ = lean_nat_dec_lt(v___x_625_, v___x_626_);
lean_dec(v___x_625_);
if (v___x_627_ == 0)
{
lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_628_ = lean_box(0);
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
lean_ctor_set(v___x_629_, 1, v___y_622_);
return v___x_629_;
}
else
{
lean_object* v___x_630_; lean_object* v_snd_631_; 
v___x_630_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_abandonOpener___redArg(v___y_622_);
v_snd_631_ = lean_ctor_get(v___x_630_, 1);
lean_inc(v_snd_631_);
lean_dec_ref(v___x_630_);
v___y_622_ = v_snd_631_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0___redArg___boxed(lean_object* v_val_633_, lean_object* v___y_634_){
_start:
{
lean_object* v_res_635_; 
v_res_635_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0___redArg(v_val_633_, v___y_634_);
lean_dec(v_val_633_);
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1___redArg(lean_object* v_key_636_, lean_object* v_s_637_, lean_object* v_seq_638_, lean_object* v_a_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
lean_object* v_fst_642_; lean_object* v_snd_643_; lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_709_; 
v_fst_642_ = lean_ctor_get(v_a_639_, 0);
v_snd_643_ = lean_ctor_get(v_a_639_, 1);
v_isSharedCheck_709_ = !lean_is_exclusive(v_a_639_);
if (v_isSharedCheck_709_ == 0)
{
v___x_645_ = v_a_639_;
v_isShared_646_ = v_isSharedCheck_709_;
goto v_resetjp_644_;
}
else
{
lean_inc(v_snd_643_);
lean_inc(v_fst_642_);
lean_dec(v_a_639_);
v___x_645_ = lean_box(0);
v_isShared_646_ = v_isSharedCheck_709_;
goto v_resetjp_644_;
}
v_resetjp_644_:
{
lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_647_ = lean_unsigned_to_nat(0u);
v___x_648_ = lean_nat_dec_lt(v___x_647_, v_fst_642_);
if (v___x_648_ == 0)
{
lean_object* v___x_650_; 
if (v_isShared_646_ == 0)
{
v___x_650_ = v___x_645_;
goto v_reusejp_649_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_fst_642_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v_snd_643_);
v___x_650_ = v_reuseFailAlloc_652_;
goto v_reusejp_649_;
}
v_reusejp_649_:
{
lean_object* v___x_651_; 
v___x_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_651_, 0, v___x_650_);
lean_ctor_set(v___x_651_, 1, v___y_641_);
return v___x_651_;
}
}
else
{
lean_object* v_delimiters_653_; lean_object* v_output_654_; lean_object* v_mathOpeners_655_; lean_object* v_openersBottom_656_; lean_object* v___x_657_; lean_object* v___x_658_; 
v_delimiters_653_ = lean_ctor_get(v___y_641_, 0);
v_output_654_ = lean_ctor_get(v___y_641_, 1);
v_mathOpeners_655_ = lean_ctor_get(v___y_641_, 2);
v_openersBottom_656_ = lean_ctor_get(v___y_641_, 3);
v___x_657_ = lean_array_fget_borrowed(v_openersBottom_656_, v_key_636_);
v___x_658_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_findMatchingOpener___redArg(v_delimiters_653_, v_seq_638_, v___x_657_);
if (!lean_is_scalar(v___x_658_))
{
lean_object* v_val_676_; lean_object* v___x_677_; lean_object* v_snd_678_; lean_object* v_delimiters_679_; lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v_startPos_685_; lean_object* v_remaining_686_; lean_object* v___y_688_; lean_object* v___x_706_; uint8_t v___x_707_; 
lean_del_object(v___x_645_);
v_val_676_ = lean_ctor_get(v___x_658_, 0);
lean_inc(v_val_676_);
lean_dec_ref_known(v___x_658_, 1);
v___x_677_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0___redArg(v_val_676_, v___y_641_);
lean_dec(v_val_676_);
v_snd_678_ = lean_ctor_get(v___x_677_, 1);
lean_inc(v_snd_678_);
lean_dec_ref(v___x_677_);
v_delimiters_679_ = lean_ctor_get(v_snd_678_, 0);
v___x_680_ = lean_obj_once(&l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0, &l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0_once, _init_l_Lean_Markdown_instInhabitedOpenerFrame_default___closed__0);
v___x_681_ = lean_array_get_size(v_delimiters_679_);
v___x_682_ = lean_unsigned_to_nat(1u);
v___x_683_ = lean_nat_sub(v___x_681_, v___x_682_);
v___x_684_ = lean_array_get_borrowed(v___x_680_, v_delimiters_679_, v___x_683_);
lean_dec(v___x_683_);
v_startPos_685_ = lean_ctor_get(v___x_684_, 0);
v_remaining_686_ = lean_ctor_get(v___x_684_, 2);
v___x_706_ = lean_unsigned_to_nat(2u);
v___x_707_ = lean_nat_dec_le(v___x_706_, v_remaining_686_);
if (v___x_707_ == 0)
{
v___y_688_ = v___x_682_;
goto v___jp_687_;
}
else
{
uint8_t v___x_708_; 
v___x_708_ = lean_nat_dec_le(v___x_706_, v_fst_642_);
if (v___x_708_ == 0)
{
v___y_688_ = v___x_682_;
goto v___jp_687_;
}
else
{
v___y_688_ = v___x_706_;
goto v___jp_687_;
}
}
v___jp_687_:
{
lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v_snd_694_; lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_704_; 
v___x_689_ = lean_nat_sub(v_remaining_686_, v___y_688_);
lean_inc(v_startPos_685_);
v___x_690_ = l_String_Slice_Pos_nextn(v_s_637_, v_startPos_685_, v___x_689_);
lean_inc_n(v___y_688_, 2);
v___x_691_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice(v_s_637_, v___x_690_, v___y_688_);
lean_inc(v_snd_643_);
v___x_692_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice(v_s_637_, v_snd_643_, v___y_688_);
v___x_693_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg(v_s_637_, v___y_688_, v___x_691_, v___x_692_, v_snd_678_);
v_snd_694_ = lean_ctor_get(v___x_693_, 1);
v_isSharedCheck_704_ = !lean_is_exclusive(v___x_693_);
if (v_isSharedCheck_704_ == 0)
{
lean_object* v_unused_705_; 
v_unused_705_ = lean_ctor_get(v___x_693_, 0);
lean_dec(v_unused_705_);
v___x_696_ = v___x_693_;
v_isShared_697_ = v_isSharedCheck_704_;
goto v_resetjp_695_;
}
else
{
lean_inc(v_snd_694_);
lean_dec(v___x_693_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_704_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_701_; 
v___x_698_ = lean_nat_sub(v_fst_642_, v___y_688_);
lean_dec(v_fst_642_);
v___x_699_ = l_String_Slice_Pos_nextn(v_s_637_, v_snd_643_, v___y_688_);
if (v_isShared_697_ == 0)
{
lean_ctor_set(v___x_696_, 1, v___x_699_);
lean_ctor_set(v___x_696_, 0, v___x_698_);
v___x_701_ = v___x_696_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v___x_698_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v___x_699_);
v___x_701_ = v_reuseFailAlloc_703_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
v_a_639_ = v___x_701_;
v___y_641_ = v_snd_694_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_671_; 
lean_inc_ref(v_openersBottom_656_);
lean_inc_ref(v_mathOpeners_655_);
lean_inc_ref(v_output_654_);
lean_inc_ref(v_delimiters_653_);
v_isSharedCheck_671_ = !lean_is_exclusive(v___y_641_);
if (v_isSharedCheck_671_ == 0)
{
lean_object* v_unused_672_; lean_object* v_unused_673_; lean_object* v_unused_674_; lean_object* v_unused_675_; 
v_unused_672_ = lean_ctor_get(v___y_641_, 3);
lean_dec(v_unused_672_);
v_unused_673_ = lean_ctor_get(v___y_641_, 2);
lean_dec(v_unused_673_);
v_unused_674_ = lean_ctor_get(v___y_641_, 1);
lean_dec(v_unused_674_);
v_unused_675_ = lean_ctor_get(v___y_641_, 0);
lean_dec(v_unused_675_);
v___x_660_ = v___y_641_;
v_isShared_661_ = v_isSharedCheck_671_;
goto v_resetjp_659_;
}
else
{
lean_dec(v___y_641_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_671_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_665_; 
v___x_662_ = lean_array_get_size(v_delimiters_653_);
v___x_663_ = lean_array_fset(v_openersBottom_656_, v_key_636_, v___x_662_);
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 3, v___x_663_);
v___x_665_ = v___x_660_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_delimiters_653_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v_output_654_);
lean_ctor_set(v_reuseFailAlloc_670_, 2, v_mathOpeners_655_);
lean_ctor_set(v_reuseFailAlloc_670_, 3, v___x_663_);
v___x_665_ = v_reuseFailAlloc_670_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
lean_object* v___x_667_; 
if (v_isShared_646_ == 0)
{
v___x_667_ = v___x_645_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_fst_642_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_snd_643_);
v___x_667_ = v_reuseFailAlloc_669_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
lean_object* v___x_668_; 
v___x_668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_668_, 0, v___x_667_);
lean_ctor_set(v___x_668_, 1, v___x_665_);
return v___x_668_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1___redArg___boxed(lean_object* v_key_710_, lean_object* v_s_711_, lean_object* v_seq_712_, lean_object* v_a_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1___redArg(v_key_710_, v_s_711_, v_seq_712_, v_a_713_, v___y_714_, v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec_ref(v_seq_712_);
lean_dec_ref(v_s_711_);
lean_dec(v_key_710_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence(lean_object* v_s_717_, lean_object* v_seq_718_, lean_object* v_a_719_, lean_object* v_a_720_){
_start:
{
lean_object* v_startPos_721_; uint32_t v_ch_722_; lean_object* v_origLen_723_; uint8_t v_canOpen_724_; uint8_t v_canClose_725_; lean_object* v_seqRem_727_; lean_object* v_seqStart_728_; lean_object* v___y_729_; 
v_startPos_721_ = lean_ctor_get(v_seq_718_, 0);
v_ch_722_ = lean_ctor_get_uint32(v_seq_718_, sizeof(void*)*2);
v_origLen_723_ = lean_ctor_get(v_seq_718_, 1);
lean_inc(v_origLen_723_);
v_canOpen_724_ = lean_ctor_get_uint8(v_seq_718_, sizeof(void*)*2 + 4);
v_canClose_725_ = lean_ctor_get_uint8(v_seq_718_, sizeof(void*)*2 + 5);
if (v_canClose_725_ == 0)
{
lean_inc(v_startPos_721_);
lean_dec_ref(v_seq_718_);
lean_inc(v_origLen_723_);
v_seqRem_727_ = v_origLen_723_;
v_seqStart_728_ = v_startPos_721_;
v___y_729_ = v_a_720_;
goto v___jp_726_;
}
else
{
lean_object* v_key_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v_fst_741_; lean_object* v_snd_742_; lean_object* v_fst_743_; lean_object* v_snd_744_; 
v_key_738_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_bottomKey___redArg(v_seq_718_);
lean_inc(v_startPos_721_);
lean_inc(v_origLen_723_);
v___x_739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_739_, 0, v_origLen_723_);
lean_ctor_set(v___x_739_, 1, v_startPos_721_);
v___x_740_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1___redArg(v_key_738_, v_s_717_, v_seq_718_, v___x_739_, v_a_719_, v_a_720_);
lean_dec_ref(v_seq_718_);
lean_dec(v_key_738_);
v_fst_741_ = lean_ctor_get(v___x_740_, 0);
lean_inc(v_fst_741_);
v_snd_742_ = lean_ctor_get(v___x_740_, 1);
lean_inc(v_snd_742_);
lean_dec_ref(v___x_740_);
v_fst_743_ = lean_ctor_get(v_fst_741_, 0);
lean_inc(v_fst_743_);
v_snd_744_ = lean_ctor_get(v_fst_741_, 1);
lean_inc(v_snd_744_);
lean_dec(v_fst_741_);
v_seqRem_727_ = v_fst_743_;
v_seqStart_728_ = v_snd_744_;
v___y_729_ = v_snd_742_;
goto v___jp_726_;
}
v___jp_726_:
{
lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_730_ = lean_unsigned_to_nat(0u);
v___x_731_ = lean_nat_dec_lt(v___x_730_, v_seqRem_727_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; lean_object* v___x_733_; 
lean_dec(v_seqStart_728_);
lean_dec(v_seqRem_727_);
lean_dec(v_origLen_723_);
v___x_732_ = lean_box(0);
v___x_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_733_, 0, v___x_732_);
lean_ctor_set(v___x_733_, 1, v___y_729_);
return v___x_733_;
}
else
{
if (v_canOpen_724_ == 0)
{
lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
lean_dec(v_origLen_723_);
v___x_734_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice(v_s_717_, v_seqStart_728_, v_seqRem_727_);
v___x_735_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_735_, 0, v___x_734_);
v___x_736_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit___redArg(v___x_735_, v___y_729_);
return v___x_736_;
}
else
{
lean_object* v___x_737_; 
v___x_737_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_openDelimiter___redArg(v_s_717_, v_ch_722_, v_seqStart_728_, v_origLen_723_, v_seqRem_727_, v_canClose_725_, v___y_729_);
return v___x_737_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence___boxed(lean_object* v_s_745_, lean_object* v_seq_746_, lean_object* v_a_747_, lean_object* v_a_748_){
_start:
{
lean_object* v_res_749_; 
v_res_749_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence(v_s_745_, v_seq_746_, v_a_747_, v_a_748_);
lean_dec_ref(v_a_747_);
lean_dec_ref(v_s_745_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0(lean_object* v_val_750_, lean_object* v_s_751_, lean_object* v_inst_752_, lean_object* v_a_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0___redArg(v_val_750_, v___y_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0___boxed(lean_object* v_val_757_, lean_object* v_s_758_, lean_object* v_inst_759_, lean_object* v_a_760_, lean_object* v___y_761_, lean_object* v___y_762_){
_start:
{
lean_object* v_res_763_; 
v_res_763_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__0(v_val_757_, v_s_758_, v_inst_759_, v_a_760_, v___y_761_, v___y_762_);
lean_dec_ref(v___y_761_);
lean_dec_ref(v_s_758_);
lean_dec(v_val_757_);
return v_res_763_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1(lean_object* v_key_764_, lean_object* v_s_765_, lean_object* v_seq_766_, lean_object* v_inst_767_, lean_object* v_a_768_, lean_object* v___y_769_, lean_object* v___y_770_){
_start:
{
lean_object* v___x_771_; 
v___x_771_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1___redArg(v_key_764_, v_s_765_, v_seq_766_, v_a_768_, v___y_769_, v___y_770_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1___boxed(lean_object* v_key_772_, lean_object* v_s_773_, lean_object* v_seq_774_, lean_object* v_inst_775_, lean_object* v_a_776_, lean_object* v___y_777_, lean_object* v___y_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence_spec__1(v_key_772_, v_s_773_, v_seq_774_, v_inst_775_, v_a_776_, v___y_777_, v___y_778_);
lean_dec_ref(v___y_777_);
lean_dec_ref(v_seq_774_);
lean_dec_ref(v_s_773_);
lean_dec(v_key_772_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__1(lean_object* v_snd_780_, lean_object* v_as_781_, size_t v_i_782_, size_t v_stop_783_, lean_object* v_b_784_){
_start:
{
lean_object* v___y_786_; uint8_t v___x_790_; 
v___x_790_ = lean_usize_dec_eq(v_i_782_, v_stop_783_);
if (v___x_790_ == 0)
{
lean_object* v___x_791_; lean_object* v_outIdx_792_; uint8_t v___x_793_; 
v___x_791_ = lean_array_uget_borrowed(v_as_781_, v_i_782_);
v_outIdx_792_ = lean_ctor_get(v___x_791_, 3);
v___x_793_ = lean_nat_dec_lt(v_outIdx_792_, v_snd_780_);
if (v___x_793_ == 0)
{
v___y_786_ = v_b_784_;
goto v___jp_785_;
}
else
{
lean_object* v___x_794_; 
lean_inc(v___x_791_);
v___x_794_ = lean_array_push(v_b_784_, v___x_791_);
v___y_786_ = v___x_794_;
goto v___jp_785_;
}
}
else
{
return v_b_784_;
}
v___jp_785_:
{
size_t v___x_787_; size_t v___x_788_; 
v___x_787_ = ((size_t)1ULL);
v___x_788_ = lean_usize_add(v_i_782_, v___x_787_);
v_i_782_ = v___x_788_;
v_b_784_ = v___y_786_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__1___boxed(lean_object* v_snd_795_, lean_object* v_as_796_, lean_object* v_i_797_, lean_object* v_stop_798_, lean_object* v_b_799_){
_start:
{
size_t v_i_boxed_800_; size_t v_stop_boxed_801_; lean_object* v_res_802_; 
v_i_boxed_800_ = lean_unbox_usize(v_i_797_);
lean_dec(v_i_797_);
v_stop_boxed_801_ = lean_unbox_usize(v_stop_798_);
lean_dec(v_stop_798_);
v_res_802_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__1(v_snd_795_, v_as_796_, v_i_boxed_800_, v_stop_boxed_801_, v_b_799_);
lean_dec_ref(v_as_796_);
lean_dec(v_snd_795_);
return v_res_802_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__0(lean_object* v___y_803_, size_t v_sz_804_, size_t v_i_805_, lean_object* v_bs_806_){
_start:
{
uint8_t v___x_807_; 
v___x_807_ = lean_usize_dec_lt(v_i_805_, v_sz_804_);
if (v___x_807_ == 0)
{
return v_bs_806_;
}
else
{
lean_object* v_v_808_; lean_object* v___x_809_; lean_object* v_bs_x27_810_; lean_object* v___y_812_; lean_object* v___x_817_; uint8_t v___x_818_; 
v_v_808_ = lean_array_uget(v_bs_806_, v_i_805_);
v___x_809_ = lean_unsigned_to_nat(0u);
v_bs_x27_810_ = lean_array_uset(v_bs_806_, v_i_805_, v___x_809_);
v___x_817_ = lean_array_get_size(v___y_803_);
v___x_818_ = lean_nat_dec_le(v_v_808_, v___x_817_);
if (v___x_818_ == 0)
{
lean_dec(v_v_808_);
v___y_812_ = v___x_817_;
goto v___jp_811_;
}
else
{
v___y_812_ = v_v_808_;
goto v___jp_811_;
}
v___jp_811_:
{
size_t v___x_813_; size_t v___x_814_; lean_object* v___x_815_; 
v___x_813_ = ((size_t)1ULL);
v___x_814_ = lean_usize_add(v_i_805_, v___x_813_);
v___x_815_ = lean_array_uset(v_bs_x27_810_, v_i_805_, v___y_812_);
v_i_805_ = v___x_814_;
v_bs_806_ = v___x_815_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__0___boxed(lean_object* v___y_819_, lean_object* v_sz_820_, lean_object* v_i_821_, lean_object* v_bs_822_){
_start:
{
size_t v_sz_boxed_823_; size_t v_i_boxed_824_; lean_object* v_res_825_; 
v_sz_boxed_823_ = lean_unbox_usize(v_sz_820_);
lean_dec(v_sz_820_);
v_i_boxed_824_ = lean_unbox_usize(v_i_821_);
lean_dec(v_i_821_);
v_res_825_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__0(v___y_819_, v_sz_boxed_823_, v_i_boxed_824_, v_bs_822_);
lean_dec_ref(v___y_819_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence(lean_object* v_s_826_, lean_object* v_seq_827_, lean_object* v_a_828_, lean_object* v_a_829_){
_start:
{
lean_object* v_startPos_830_; lean_object* v_origLen_831_; uint8_t v_canOpen_832_; uint8_t v_canClose_833_; lean_object* v___x_834_; lean_object* v___y_836_; 
v_startPos_830_ = lean_ctor_get(v_seq_827_, 0);
lean_inc_n(v_startPos_830_, 2);
v_origLen_831_ = lean_ctor_get(v_seq_827_, 1);
lean_inc_n(v_origLen_831_, 2);
v_canOpen_832_ = lean_ctor_get_uint8(v_seq_827_, sizeof(void*)*2 + 4);
v_canClose_833_ = lean_ctor_get_uint8(v_seq_827_, sizeof(void*)*2 + 5);
lean_dec_ref(v_seq_827_);
v___x_834_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice(v_s_826_, v_startPos_830_, v_origLen_831_);
if (v_canClose_833_ == 0)
{
lean_inc_ref(v_a_829_);
v___y_836_ = v_a_829_;
goto v___jp_835_;
}
else
{
lean_object* v_delimiters_858_; lean_object* v_output_859_; lean_object* v_mathOpeners_860_; lean_object* v_openersBottom_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; uint8_t v___x_865_; 
v_delimiters_858_ = lean_ctor_get(v_a_829_, 0);
v_output_859_ = lean_ctor_get(v_a_829_, 1);
v_mathOpeners_860_ = lean_ctor_get(v_a_829_, 2);
v_openersBottom_861_ = lean_ctor_get(v_a_829_, 3);
v___x_862_ = lean_array_get_size(v_mathOpeners_860_);
v___x_863_ = lean_unsigned_to_nat(1u);
v___x_864_ = lean_nat_sub(v___x_862_, v___x_863_);
v___x_865_ = lean_nat_dec_lt(v___x_864_, v___x_862_);
if (v___x_865_ == 0)
{
lean_dec(v___x_864_);
lean_inc_ref(v_a_829_);
v___y_836_ = v_a_829_;
goto v___jp_835_;
}
else
{
lean_object* v___x_866_; lean_object* v_snd_867_; lean_object* v_fst_868_; lean_object* v_fst_869_; lean_object* v_snd_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_912_; 
v___x_866_ = lean_array_fget_borrowed(v_mathOpeners_860_, v___x_864_);
lean_dec(v___x_864_);
v_snd_867_ = lean_ctor_get(v___x_866_, 1);
lean_inc(v_snd_867_);
v_fst_868_ = lean_ctor_get(v___x_866_, 0);
v_fst_869_ = lean_ctor_get(v_snd_867_, 0);
v_snd_870_ = lean_ctor_get(v_snd_867_, 1);
v_isSharedCheck_912_ = !lean_is_exclusive(v_snd_867_);
if (v_isSharedCheck_912_ == 0)
{
v___x_872_ = v_snd_867_;
v_isShared_873_ = v_isSharedCheck_912_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_snd_870_);
lean_inc(v_fst_869_);
lean_dec(v_snd_867_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_912_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
uint8_t v___x_874_; 
v___x_874_ = lean_nat_dec_eq(v_fst_869_, v_origLen_831_);
if (v___x_874_ == 0)
{
lean_del_object(v___x_872_);
lean_dec(v_snd_870_);
lean_dec(v_fst_869_);
lean_inc_ref(v_a_829_);
v___y_836_ = v_a_829_;
goto v___jp_835_;
}
else
{
lean_object* v___x_876_; uint8_t v_isShared_877_; uint8_t v_isSharedCheck_907_; 
lean_inc(v_fst_868_);
lean_inc_ref(v_openersBottom_861_);
lean_inc_ref(v_output_859_);
lean_inc_ref(v_delimiters_858_);
v_isSharedCheck_907_ = !lean_is_exclusive(v_a_829_);
if (v_isSharedCheck_907_ == 0)
{
lean_object* v_unused_908_; lean_object* v_unused_909_; lean_object* v_unused_910_; lean_object* v_unused_911_; 
v_unused_908_ = lean_ctor_get(v_a_829_, 3);
lean_dec(v_unused_908_);
v_unused_909_ = lean_ctor_get(v_a_829_, 2);
lean_dec(v_unused_909_);
v_unused_910_ = lean_ctor_get(v_a_829_, 1);
lean_dec(v_unused_910_);
v_unused_911_ = lean_ctor_get(v_a_829_, 0);
lean_dec(v_unused_911_);
v___x_876_ = v_a_829_;
v_isShared_877_ = v_isSharedCheck_907_;
goto v_resetjp_875_;
}
else
{
lean_dec(v_a_829_);
v___x_876_ = lean_box(0);
v_isShared_877_ = v_isSharedCheck_907_;
goto v_resetjp_875_;
}
v_resetjp_875_:
{
lean_object* v_src_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; uint8_t v___x_883_; lean_object* v___x_884_; lean_object* v___y_886_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; uint8_t v___x_903_; 
v_src_878_ = lean_ctor_get(v_a_828_, 1);
lean_inc(v_fst_869_);
lean_inc(v_fst_868_);
v___x_879_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_delimiterSubslice(v_s_826_, v_fst_868_, v_fst_869_);
v___x_880_ = l_String_Slice_Pos_nextn(v_s_826_, v_fst_868_, v_fst_869_);
v___x_881_ = l_Lean_Markdown_InlineSource_linesBetween(v_s_826_, v_src_878_, v___x_880_, v_startPos_830_);
v___x_882_ = lean_unsigned_to_nat(2u);
v___x_883_ = lean_nat_dec_eq(v_origLen_831_, v___x_882_);
lean_dec(v_origLen_831_);
v___x_884_ = lean_alloc_ctor(8, 3, 1);
lean_ctor_set(v___x_884_, 0, v___x_879_);
lean_ctor_set(v___x_884_, 1, v___x_881_);
lean_ctor_set(v___x_884_, 2, v___x_834_);
lean_ctor_set_uint8(v___x_884_, sizeof(void*)*3, v___x_883_);
v___x_900_ = lean_unsigned_to_nat(0u);
v___x_901_ = lean_array_get_size(v_delimiters_858_);
v___x_902_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___redArg___closed__0));
v___x_903_ = lean_nat_dec_lt(v___x_900_, v___x_901_);
if (v___x_903_ == 0)
{
lean_dec_ref(v_delimiters_858_);
v___y_886_ = v___x_902_;
goto v___jp_885_;
}
else
{
size_t v___x_904_; size_t v___x_905_; lean_object* v___x_906_; 
v___x_904_ = ((size_t)0ULL);
v___x_905_ = lean_usize_of_nat(v___x_901_);
v___x_906_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__1(v_snd_870_, v_delimiters_858_, v___x_904_, v___x_905_, v___x_902_);
lean_dec_ref(v_delimiters_858_);
v___y_886_ = v___x_906_;
goto v___jp_885_;
}
v___jp_885_:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; size_t v_sz_890_; size_t v___x_891_; lean_object* v___x_892_; lean_object* v___x_894_; 
v___x_887_ = l_Array_shrink___redArg(v_output_859_, v_snd_870_);
lean_dec(v_snd_870_);
v___x_888_ = lean_array_push(v___x_887_, v___x_884_);
v___x_889_ = ((lean_object*)(l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_closeMatched___redArg___closed__0));
v_sz_890_ = lean_array_size(v_openersBottom_861_);
v___x_891_ = ((size_t)0ULL);
v___x_892_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence_spec__0(v___y_886_, v_sz_890_, v___x_891_, v_openersBottom_861_);
if (v_isShared_877_ == 0)
{
lean_ctor_set(v___x_876_, 3, v___x_892_);
lean_ctor_set(v___x_876_, 2, v___x_889_);
lean_ctor_set(v___x_876_, 1, v___x_888_);
lean_ctor_set(v___x_876_, 0, v___y_886_);
v___x_894_ = v___x_876_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v___y_886_);
lean_ctor_set(v_reuseFailAlloc_899_, 1, v___x_888_);
lean_ctor_set(v_reuseFailAlloc_899_, 2, v___x_889_);
lean_ctor_set(v_reuseFailAlloc_899_, 3, v___x_892_);
v___x_894_ = v_reuseFailAlloc_899_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
lean_object* v___x_895_; lean_object* v___x_897_; 
v___x_895_ = lean_box(0);
if (v_isShared_873_ == 0)
{
lean_ctor_set(v___x_872_, 1, v___x_894_);
lean_ctor_set(v___x_872_, 0, v___x_895_);
v___x_897_ = v___x_872_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v___x_895_);
lean_ctor_set(v_reuseFailAlloc_898_, 1, v___x_894_);
v___x_897_ = v_reuseFailAlloc_898_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
return v___x_897_;
}
}
}
}
}
}
}
}
v___jp_835_:
{
if (v_canOpen_832_ == 0)
{
lean_object* v___x_837_; lean_object* v___x_838_; 
lean_dec(v_origLen_831_);
lean_dec(v_startPos_830_);
lean_dec_ref(v_a_829_);
v___x_837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_837_, 0, v___x_834_);
v___x_838_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit___redArg(v___x_837_, v___y_836_);
return v___x_838_;
}
else
{
lean_object* v_delimiters_839_; lean_object* v_output_840_; lean_object* v_mathOpeners_841_; lean_object* v_openersBottom_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_857_; 
lean_dec_ref(v___y_836_);
v_delimiters_839_ = lean_ctor_get(v_a_829_, 0);
v_output_840_ = lean_ctor_get(v_a_829_, 1);
v_mathOpeners_841_ = lean_ctor_get(v_a_829_, 2);
v_openersBottom_842_ = lean_ctor_get(v_a_829_, 3);
v_isSharedCheck_857_ = !lean_is_exclusive(v_a_829_);
if (v_isSharedCheck_857_ == 0)
{
v___x_844_ = v_a_829_;
v_isShared_845_ = v_isSharedCheck_857_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_openersBottom_842_);
lean_inc(v_mathOpeners_841_);
lean_inc(v_output_840_);
lean_inc(v_delimiters_839_);
lean_dec(v_a_829_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_857_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_853_; 
v___x_846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_846_, 0, v___x_834_);
lean_inc_ref(v_output_840_);
v___x_847_ = lean_array_push(v_output_840_, v___x_846_);
v___x_848_ = lean_array_get_size(v_output_840_);
lean_dec_ref(v_output_840_);
v___x_849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_849_, 0, v_origLen_831_);
lean_ctor_set(v___x_849_, 1, v___x_848_);
v___x_850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_850_, 0, v_startPos_830_);
lean_ctor_set(v___x_850_, 1, v___x_849_);
v___x_851_ = lean_array_push(v_mathOpeners_841_, v___x_850_);
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 2, v___x_851_);
lean_ctor_set(v___x_844_, 1, v___x_847_);
v___x_853_ = v___x_844_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_delimiters_839_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v___x_847_);
lean_ctor_set(v_reuseFailAlloc_856_, 2, v___x_851_);
lean_ctor_set(v_reuseFailAlloc_856_, 3, v_openersBottom_842_);
v___x_853_ = v_reuseFailAlloc_856_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_854_ = lean_box(0);
v___x_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_855_, 0, v___x_854_);
lean_ctor_set(v___x_855_, 1, v___x_853_);
return v___x_855_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence___boxed(lean_object* v_s_913_, lean_object* v_seq_914_, lean_object* v_a_915_, lean_object* v_a_916_){
_start:
{
lean_object* v_res_917_; 
v_res_917_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence(v_s_913_, v_seq_914_, v_a_915_, v_a_916_);
lean_dec_ref(v_a_915_);
lean_dec_ref(v_s_913_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_processEmphasis_spec__0(lean_object* v_s_918_, lean_object* v_as_919_, size_t v_sz_920_, size_t v_i_921_, lean_object* v_b_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
lean_object* v_a_926_; lean_object* v_snd_927_; uint8_t v___x_931_; 
v___x_931_ = lean_usize_dec_lt(v_i_921_, v_sz_920_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; 
v___x_932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_932_, 0, v_b_922_);
lean_ctor_set(v___x_932_, 1, v___y_924_);
return v___x_932_;
}
else
{
lean_object* v___x_933_; lean_object* v_a_934_; 
v___x_933_ = lean_box(0);
v_a_934_ = lean_array_uget_borrowed(v_as_919_, v_i_921_);
if (lean_obj_tag(v_a_934_) == 0)
{
lean_object* v_i_935_; lean_object* v___x_936_; lean_object* v_snd_937_; 
v_i_935_ = lean_ctor_get(v_a_934_, 0);
lean_inc_ref(v_i_935_);
v___x_936_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_emit___redArg(v_i_935_, v___y_924_);
v_snd_937_ = lean_ctor_get(v___x_936_, 1);
lean_inc(v_snd_937_);
lean_dec_ref(v___x_936_);
v_a_926_ = v___x_933_;
v_snd_927_ = v_snd_937_;
goto v___jp_925_;
}
else
{
lean_object* v_seq_938_; uint32_t v_ch_939_; uint32_t v___x_940_; uint8_t v___x_941_; 
v_seq_938_ = lean_ctor_get(v_a_934_, 0);
v_ch_939_ = lean_ctor_get_uint32(v_seq_938_, sizeof(void*)*2);
v___x_940_ = 36;
v___x_941_ = lean_uint32_dec_eq(v_ch_939_, v___x_940_);
if (v___x_941_ == 0)
{
lean_object* v___x_942_; lean_object* v_snd_943_; 
lean_inc_ref(v_seq_938_);
v___x_942_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processDelimSequence(v_s_918_, v_seq_938_, v___y_923_, v___y_924_);
v_snd_943_ = lean_ctor_get(v___x_942_, 1);
lean_inc(v_snd_943_);
lean_dec_ref(v___x_942_);
v_a_926_ = v___x_933_;
v_snd_927_ = v_snd_943_;
goto v___jp_925_;
}
else
{
lean_object* v___x_944_; lean_object* v_snd_945_; 
lean_inc_ref(v_seq_938_);
v___x_944_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_processMathSequence(v_s_918_, v_seq_938_, v___y_923_, v___y_924_);
v_snd_945_ = lean_ctor_get(v___x_944_, 1);
lean_inc(v_snd_945_);
lean_dec_ref(v___x_944_);
v_a_926_ = v___x_933_;
v_snd_927_ = v_snd_945_;
goto v___jp_925_;
}
}
}
v___jp_925_:
{
size_t v___x_928_; size_t v___x_929_; 
v___x_928_ = ((size_t)1ULL);
v___x_929_ = lean_usize_add(v_i_921_, v___x_928_);
v_i_921_ = v___x_929_;
v_b_922_ = v_a_926_;
v___y_924_ = v_snd_927_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_processEmphasis_spec__0___boxed(lean_object* v_s_946_, lean_object* v_as_947_, lean_object* v_sz_948_, lean_object* v_i_949_, lean_object* v_b_950_, lean_object* v___y_951_, lean_object* v___y_952_){
_start:
{
size_t v_sz_boxed_953_; size_t v_i_boxed_954_; lean_object* v_res_955_; 
v_sz_boxed_953_ = lean_unbox_usize(v_sz_948_);
lean_dec(v_sz_948_);
v_i_boxed_954_ = lean_unbox_usize(v_i_949_);
lean_dec(v_i_949_);
v_res_955_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_processEmphasis_spec__0(v_s_946_, v_as_947_, v_sz_boxed_953_, v_i_boxed_954_, v_b_950_, v___y_951_, v___y_952_);
lean_dec_ref(v___y_951_);
lean_dec_ref(v_as_947_);
lean_dec_ref(v_s_946_);
return v_res_955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_processEmphasis(lean_object* v_s_956_, lean_object* v_ctx_957_, lean_object* v_toks_958_){
_start:
{
lean_object* v___x_959_; size_t v_sz_960_; size_t v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v_snd_964_; lean_object* v___x_965_; lean_object* v_fst_966_; 
v___x_959_ = lean_box(0);
v_sz_960_ = lean_array_size(v_toks_958_);
v___x_961_ = ((size_t)0ULL);
v___x_962_ = lean_obj_once(&l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___closed__0, &l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___closed__0_once, _init_l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_DelimiterMatchState_empty___closed__0);
v___x_963_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Markdown_processEmphasis_spec__0(v_s_956_, v_toks_958_, v_sz_960_, v___x_961_, v___x_959_, v_ctx_957_, v___x_962_);
v_snd_964_ = lean_ctor_get(v___x_963_, 1);
lean_inc(v_snd_964_);
lean_dec_ref(v___x_963_);
v___x_965_ = l___private_Lean_Data_Markdown_Parser_Emphasis_0__Lean_Markdown_finalizeEmphasis___redArg(v_s_956_, v_snd_964_);
v_fst_966_ = lean_ctor_get(v___x_965_, 0);
lean_inc(v_fst_966_);
lean_dec_ref(v___x_965_);
return v_fst_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_processEmphasis___boxed(lean_object* v_s_967_, lean_object* v_ctx_968_, lean_object* v_toks_969_){
_start:
{
lean_object* v_res_970_; 
v_res_970_ = l_Lean_Markdown_processEmphasis(v_s_967_, v_ctx_968_, v_toks_969_);
lean_dec_ref(v_toks_969_);
lean_dec_ref(v_ctx_968_);
lean_dec_ref(v_s_967_);
return v_res_970_;
}
}
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Inline(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_InlineCursor(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_Parser_Emphasis(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Inline(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_InlineCursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_Parser_Emphasis(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Inline(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_InlineCursor(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_Parser_Emphasis(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Inline(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_InlineCursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Parser_Emphasis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_Parser_Emphasis(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_Parser_Emphasis(builtin);
}
#ifdef __cplusplus
}
#endif
