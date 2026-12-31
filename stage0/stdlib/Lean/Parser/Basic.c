// Lean compiler output
// Module: Lean.Parser.Basic
// Imports: public import Lean.Parser.Types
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
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_String_instInhabitedSlice;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailInfo(lean_object*);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Parser_InputContext_atEnd(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
lean_object* l_Lean_Data_Trie_matchPrefix___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
extern uint32_t l_Lean_idBeginEscape;
uint8_t l_Lean_isLetterLike(uint32_t);
uint8_t l_Lean_isSubScriptAlnum(uint32_t);
lean_object* l_Lean_Parser_ParserState_next(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_next_x27___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_pushSyntax(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_setPos(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkUnexpectedError(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Parser_instBEqError_beq(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkErrorAt(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
extern uint32_t l_Lean_idEndEscape;
lean_object* l_Lean_Parser_ParserState_mkUnexpectedErrorAt(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkEOIError(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Lean_Syntax_mkLit(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_back(lean_object*);
lean_object* l_Lean_Parser_ParserState_popSyntax(lean_object*);
lean_object* l_Lean_Syntax_mkNameLit(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkError(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_size(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenError(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Parser_adaptCacheableContext(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Parser_instInhabitedParserFn___lam__0(lean_object*, lean_object*);
lean_object* l_Pi_instInhabited___redArg___lam__0(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Parser_withCacheFn(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_adaptCacheableContextFn(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_Parser_FirstTokens_seq(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxNodeKindSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_Parser_ParserState_stackSize(lean_object*);
lean_object* l_Lean_Parser_ParserState_mkNode(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_FirstTokens_merge(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t l_Lean_Syntax_isAntiquots(lean_object*);
lean_object* l_Lean_Parser_ParserState_restore(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Parser_Error_merge(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_toSubarray(lean_object*);
lean_object* l_Subarray_get___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_Lean_Parser_ParserState_shrinkStack(lean_object*, lean_object*);
extern lean_object* l_Lean_Parser_maxPrec;
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_shrink(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_push(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_flip(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Parser_SyntaxStack_isEmpty(lean_object*);
lean_object* l_Lean_Syntax_setTailInfo(lean_object*, lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Parser_FirstTokens_toOptional(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Parser_ParserState_mkTrailingNode(lean_object*, lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_string_utf8_at_end(lean_object*, lean_object*);
lean_object* l_Lean_Parser_SyntaxStack_extract(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_dbg_trace(lean_object*, lean_object*);
lean_object* l_Lean_Parser_Error_toString(lean_object*);
lean_object* l_addParenHeuristic(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_dbgTraceStateFn___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_dbgTraceStateFn___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_foldl___at___00List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0_spec__0___closed__0 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__0 = (const lean_object*)&l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__0_value;
static const lean_string_object l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__1 = (const lean_object*)&l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__1_value;
static const lean_string_object l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__2 = (const lean_object*)&l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0(lean_object*);
static const lean_string_object l_Lean_Parser_dbgTraceStateFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\n  pos: "};
static const lean_object* l_Lean_Parser_dbgTraceStateFn___closed__0 = (const lean_object*)&l_Lean_Parser_dbgTraceStateFn___closed__0_value;
static const lean_string_object l_Lean_Parser_dbgTraceStateFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\n  err: "};
static const lean_object* l_Lean_Parser_dbgTraceStateFn___closed__1 = (const lean_object*)&l_Lean_Parser_dbgTraceStateFn___closed__1_value;
static const lean_string_object l_Lean_Parser_dbgTraceStateFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\n  out: "};
static const lean_object* l_Lean_Parser_dbgTraceStateFn___closed__2 = (const lean_object*)&l_Lean_Parser_dbgTraceStateFn___closed__2_value;
static const lean_string_object l_Lean_Parser_dbgTraceStateFn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Lean_Parser_dbgTraceStateFn___closed__3 = (const lean_object*)&l_Lean_Parser_dbgTraceStateFn___closed__3_value;
static const lean_string_object l_Lean_Parser_dbgTraceStateFn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Lean_Parser_dbgTraceStateFn___closed__4 = (const lean_object*)&l_Lean_Parser_dbgTraceStateFn___closed__4_value;
static const lean_string_object l_Lean_Parser_dbgTraceStateFn___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "(some "};
static const lean_object* l_Lean_Parser_dbgTraceStateFn___closed__5 = (const lean_object*)&l_Lean_Parser_dbgTraceStateFn___closed__5_value;
static const lean_string_object l_Lean_Parser_dbgTraceStateFn___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Parser_dbgTraceStateFn___closed__6 = (const lean_object*)&l_Lean_Parser_dbgTraceStateFn___closed__6_value;
LEAN_EXPORT lean_object* l_Lean_Parser_dbgTraceStateFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_dbgTraceState(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_epsilonInfo___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_epsilonInfo___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_epsilonInfo___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_epsilonInfo___lam__1___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_epsilonInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_epsilonInfo___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_epsilonInfo___closed__0 = (const lean_object*)&l_Lean_Parser_epsilonInfo___closed__0_value;
static const lean_closure_object l_Lean_Parser_epsilonInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_epsilonInfo___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_epsilonInfo___closed__1 = (const lean_object*)&l_Lean_Parser_epsilonInfo___closed__1_value;
static const lean_ctor_object l_Lean_Parser_epsilonInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_epsilonInfo___closed__0_value),((lean_object*)&l_Lean_Parser_epsilonInfo___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Parser_epsilonInfo___closed__2 = (const lean_object*)&l_Lean_Parser_epsilonInfo___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_epsilonInfo = (const lean_object*)&l_Lean_Parser_epsilonInfo___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_checkStackTopFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkStackTopFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkStackTopFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkStackTop(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_andthenFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_andthenInfo___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_andthenInfo___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_andthenInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instAndThenParserFn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instAndThenParserFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instAndThenParserFn___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instAndThenParserFn___closed__0 = (const lean_object*)&l_Lean_Parser_instAndThenParserFn___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instAndThenParserFn = (const lean_object*)&l_Lean_Parser_instAndThenParserFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_andthen(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instAndThenParser___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instAndThenParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instAndThenParser___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instAndThenParser___closed__0 = (const lean_object*)&l_Lean_Parser_instAndThenParser___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instAndThenParser = (const lean_object*)&l_Lean_Parser_instAndThenParser___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_nodeFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_trailingNodeFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_nodeInfo___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_nodeInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_node(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_errorFn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_errorFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_errorFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_error(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_errorAtSavedPosFn(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_errorAtSavedPosFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Parser_errorAtSavedPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_epsilonInfo___closed__0_value),((lean_object*)&l_Lean_Parser_epsilonInfo___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Parser_errorAtSavedPos___closed__0 = (const lean_object*)&l_Lean_Parser_errorAtSavedPos___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_errorAtSavedPos(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_errorAtSavedPos___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "errorAtSavedPos"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(253, 209, 12, 134, 87, 184, 144, 74)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__3 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__3_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 200, .m_capacity = 200, .m_length = 199, .m_data = "Generate an error at the position saved with the `withPosition` combinator.\nIf `delta == true`, then it reports at saved position+1.\nThis useful to make sure a parser consumed at least one character."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__4 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___boxed(lean_object*);
static const lean_string_object l_Lean_Parser_checkPrecFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "unexpected token at this precedence level; consider parenthesizing the term"};
static const lean_object* l_Lean_Parser_checkPrecFn___closed__0 = (const lean_object*)&l_Lean_Parser_checkPrecFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_checkPrecFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkPrecFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkPrec(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrec(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrecFn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrecFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrecFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrec(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_incQuotDepth___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_incQuotDepth___closed__0;
LEAN_EXPORT lean_object* l_Lean_Parser_incQuotDepth(lean_object*);
static lean_once_cell_t l_Lean_Parser_decQuotDepth___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_decQuotDepth___closed__0;
LEAN_EXPORT lean_object* l_Lean_Parser_decQuotDepth(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_suppressInsideQuot___lam__0(lean_object*);
static const lean_closure_object l_Lean_Parser_suppressInsideQuot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_suppressInsideQuot___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_suppressInsideQuot___closed__0 = (const lean_object*)&l_Lean_Parser_suppressInsideQuot___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_suppressInsideQuot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_leadingNode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_trailingNodeAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_trailingNode(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mergeOrElseErrors(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_mergeOrElseErrors___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instBEqOrElseOnAntiquotBehavior___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instBEqOrElseOnAntiquotBehavior___closed__0 = (const lean_object*)&l_Lean_Parser_instBEqOrElseOnAntiquotBehavior___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instBEqOrElseOnAntiquotBehavior = (const lean_object*)&l_Lean_Parser_instBEqOrElseOnAntiquotBehavior___closed__0_value;
static const lean_string_object l_Lean_Parser_orelseFnCore___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "choice"};
static const lean_object* l_Lean_Parser_orelseFnCore___lam__0___closed__0 = (const lean_object*)&l_Lean_Parser_orelseFnCore___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Parser_orelseFnCore___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_orelseFnCore___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 66, 148, 42, 181, 100, 85, 166)}};
static const lean_object* l_Lean_Parser_orelseFnCore___lam__0___closed__1 = (const lean_object*)&l_Lean_Parser_orelseFnCore___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFnCore___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFnCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFnCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_orelseInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instOrElseParserFn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instOrElseParserFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instOrElseParserFn___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instOrElseParserFn___closed__0 = (const lean_object*)&l_Lean_Parser_instOrElseParserFn___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instOrElseParserFn = (const lean_object*)&l_Lean_Parser_instOrElseParserFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_orelse(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "orelse"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 70, 47, 117, 238, 126, 239, 49)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 321, .m_capacity = 321, .m_length = 320, .m_data = "Run `p`, falling back to `q` if `p` failed without consuming any input.\n\nNOTE: In order for the pretty printer to retrace an `orelse`, `p` must be a call to `node` or some other parser\nproducing a single node kind. Nested `orelse` calls are flattened for this, i.e. `(node k1 p1 <|> node k2 p2) <|> ...`\nis fine as well."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instOrElseParser___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instOrElseParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instOrElseParser___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instOrElseParser___closed__0 = (const lean_object*)&l_Lean_Parser_instOrElseParser___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instOrElseParser = (const lean_object*)&l_Lean_Parser_instOrElseParser___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_noFirstTokenInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_atomicFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_atomic(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "atomic"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 16, 254, 130, 153, 255, 99, 153)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 458, .m_capacity = 458, .m_length = 457, .m_data = "The `atomic(p)` parser parses `p`, returns the same result as `p` and fails iff `p` fails,\nbut if `p` fails after consuming some tokens `atomic(p)` will fail without consuming tokens.\nThis is important for the `p <|> q` combinator, because it is not backtracking, and will fail if\n`p` fails after consuming some tokens. To get backtracking behavior, use `atomic(p) <|> q` instead.\n\nThis parser has the same arity as `p` - it produces the same result as `p`."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqRecoveryContext_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqRecoveryContext_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instBEqRecoveryContext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instBEqRecoveryContext_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instBEqRecoveryContext___closed__0 = (const lean_object*)&l_Lean_Parser_instBEqRecoveryContext___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instBEqRecoveryContext = (const lean_object*)&l_Lean_Parser_instBEqRecoveryContext___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Parser_instDecidableEqRecoveryContext_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instDecidableEqRecoveryContext_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_instDecidableEqRecoveryContext(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instDecidableEqRecoveryContext___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__0 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__0_value;
static const lean_string_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "initialPos"};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__1 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__1_value)}};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__2 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__2_value)}};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__3 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__3_value;
static const lean_string_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__4 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__4_value)}};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__5 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__3_value),((lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__5_value)}};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__6 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7;
static const lean_string_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "{ byteIdx := "};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__8 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__8_value)}};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__9 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__9_value;
static const lean_string_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__10 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__10_value)}};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__11 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__11_value;
static const lean_string_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__12 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__12_value;
static const lean_ctor_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__12_value)}};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__13 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__13_value;
static const lean_string_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "initialSize"};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__14 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__14_value)}};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__15 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__15_value;
static lean_once_cell_t l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16;
static lean_once_cell_t l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17;
static lean_once_cell_t l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18;
static const lean_ctor_object l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__0_value)}};
static const lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__19 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__19_value;
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instReprRecoveryContext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instReprRecoveryContext_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instReprRecoveryContext___closed__0 = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instReprRecoveryContext = (const lean_object*)&l_Lean_Parser_instReprRecoveryContext___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_recoverFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_recover_x27___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_recover_x27(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "recover'"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 86, 208, 93, 10, 1, 153, 43)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 454, .m_capacity = 454, .m_length = 453, .m_data = "Recover from errors in `parser` using `handler` to consume input until a known-good state has appeared.\nIf `handler` fails itself, then no recovery is performed.\n\n`handler` is provided with information about the failing parser's effects , and it is run in the\nstate immediately after the failure.\n\nThe interactions between <|> and `recover'` are subtle, especially for syntactic\ncategories that admit user extension. Consider avoiding it in these cases."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_recover___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_recover___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_recover(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "recover"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 137, 49, 69, 62, 133, 213, 34)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 380, .m_capacity = 380, .m_length = 379, .m_data = "Recover from errors in `parser` using `handler` to consume input until a known-good state has appeared.\nIf `handler` fails itself, then no recovery is performed.\n\n`handler` is run in the state immediately after the failure.\n\nThe interactions between <|> and `recover` are subtle, especially for syntactic\ncategories that admit user extension. Consider avoiding it in these cases."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___boxed(lean_object*);
static const lean_string_object l_Lean_Parser_optionalFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Parser_optionalFn___closed__0 = (const lean_object*)&l_Lean_Parser_optionalFn___closed__0_value;
static const lean_ctor_object l_Lean_Parser_optionalFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_optionalFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Parser_optionalFn___closed__1 = (const lean_object*)&l_Lean_Parser_optionalFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_optionalFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_optionalInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_optionalNoAntiquot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_lookaheadFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_lookahead(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "lookahead"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 19, 60, 201, 90, 143, 111, 211)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 309, .m_capacity = 309, .m_length = 308, .m_data = "`lookahead(p)` runs `p` and fails if `p` does, but it produces no parse nodes and rewinds the\nposition to the original state on success. So for example `lookahead(\"=>\")` will ensure that the\nnext token is `\"=>\"`, without actually consuming this token.\n\nThis parser has arity 0 - it does not capture anything."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___boxed(lean_object*);
static const lean_string_object l_Lean_Parser_notFollowedByFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "unexpected "};
static const lean_object* l_Lean_Parser_notFollowedByFn___closed__0 = (const lean_object*)&l_Lean_Parser_notFollowedByFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedByFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedByFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedBy(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "notFollowedBy"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(26, 0, 133, 48, 146, 73, 208, 113)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 174, .m_capacity = 174, .m_length = 173, .m_data = "`notFollowedBy(p, \"foo\")` succeeds iff `p` fails;\nif `p` succeeds then it fails with the message `\"unexpected foo\"`.\n\nThis parser has arity 0 - it does not capture anything."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___boxed(lean_object*);
static const lean_string_object l_Lean_Parser_manyAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 78, .m_capacity = 78, .m_length = 77, .m_data = "invalid 'many' parser combinator application, parser did not consume anything"};
static const lean_object* l_Lean_Parser_manyAux___closed__0 = (const lean_object*)&l_Lean_Parser_manyAux___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_manyAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_manyFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_manyNoAntiquot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_many1Fn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_many1NoAntiquot(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_sepByFn(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_sepByFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Fn(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Fn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_sepByInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Info(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_sepByNoAntiquot(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_sepByNoAntiquot___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1NoAntiquot(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1NoAntiquot___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOfFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOfInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_many1Unbox___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_many1Unbox___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_many1Unbox___closed__0 = (const lean_object*)&l_Lean_Parser_many1Unbox___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_satisfyFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_satisfyFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_takeUntilFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_takeUntilFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_takeWhileFn___lam__0(lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhile1Fn(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "unterminated comment"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_finishCommentBlock(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_finishCommentBlock___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_whitespace___lam__0(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Parser_whitespace___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_whitespace___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_whitespace___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_whitespace___closed__0 = (const lean_object*)&l_Lean_Parser_whitespace___closed__0_value;
static const lean_closure_object l_Lean_Parser_whitespace___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_takeUntilFn___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Parser_whitespace___closed__0_value)} };
static const lean_object* l_Lean_Parser_whitespace___closed__1 = (const lean_object*)&l_Lean_Parser_whitespace___closed__1_value;
static const lean_string_object l_Lean_Parser_whitespace___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "isolated carriage returns are not allowed"};
static const lean_object* l_Lean_Parser_whitespace___closed__2 = (const lean_object*)&l_Lean_Parser_whitespace___closed__2_value;
static const lean_string_object l_Lean_Parser_whitespace___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "tabs are not allowed; please configure your editor to expand them"};
static const lean_object* l_Lean_Parser_whitespace___closed__3 = (const lean_object*)&l_Lean_Parser_whitespace___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Parser_whitespace(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_mkEmptySubstringAt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_mkEmptySubstringAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_rawFn(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_rawFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_chFn___lam__0(uint32_t, uint32_t);
LEAN_EXPORT lean_object* l_Lean_Parser_chFn___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_chFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Parser_chFn___closed__0 = (const lean_object*)&l_Lean_Parser_chFn___closed__0_value;
static const lean_string_object l_Lean_Parser_chFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Parser_chFn___closed__1 = (const lean_object*)&l_Lean_Parser_chFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_chFn(uint32_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_chFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_rawCh(uint32_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_rawCh___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_hexDigitFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "invalid hexadecimal numeral"};
static const lean_object* l_Lean_Parser_hexDigitFn___closed__0 = (const lean_object*)&l_Lean_Parser_hexDigitFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_hexDigitFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_hexDigitFn___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_stringGapFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "expecting newline in string gap"};
static const lean_object* l_Lean_Parser_stringGapFn___closed__0 = (const lean_object*)&l_Lean_Parser_stringGapFn___closed__0_value;
static const lean_string_object l_Lean_Parser_stringGapFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "unexpected additional newline in string gap"};
static const lean_object* l_Lean_Parser_stringGapFn___closed__1 = (const lean_object*)&l_Lean_Parser_stringGapFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_stringGapFn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_stringGapFn___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_quotedCharCoreFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "invalid escape sequence"};
static const lean_object* l_Lean_Parser_quotedCharCoreFn___closed__0 = (const lean_object*)&l_Lean_Parser_quotedCharCoreFn___closed__0_value;
static lean_once_cell_t l_Lean_Parser_quotedCharCoreFn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_quotedCharCoreFn___closed__1;
static lean_once_cell_t l_Lean_Parser_quotedCharCoreFn___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_quotedCharCoreFn___closed__2;
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharCoreFn(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharCoreFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_isQuotableCharDefault(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Parser_isQuotableCharDefault___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_quotedCharFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_isQuotableCharDefault___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_quotedCharFn___closed__0 = (const lean_object*)&l_Lean_Parser_quotedCharFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_quotedStringFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkNodeToken(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkNodeToken___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_charLitFnAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "missing end of character literal"};
static const lean_object* l_Lean_Parser_charLitFnAux___closed__0 = (const lean_object*)&l_Lean_Parser_charLitFnAux___closed__0_value;
static const lean_string_object l_Lean_Parser_charLitFnAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "char"};
static const lean_object* l_Lean_Parser_charLitFnAux___closed__1 = (const lean_object*)&l_Lean_Parser_charLitFnAux___closed__1_value;
static const lean_ctor_object l_Lean_Parser_charLitFnAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_charLitFnAux___closed__1_value),LEAN_SCALAR_PTR_LITERAL(43, 243, 213, 66, 253, 140, 152, 232)}};
static const lean_object* l_Lean_Parser_charLitFnAux___closed__2 = (const lean_object*)&l_Lean_Parser_charLitFnAux___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_charLitFnAux(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_strLitFnAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Parser_strLitFnAux___closed__0 = (const lean_object*)&l_Lean_Parser_strLitFnAux___closed__0_value;
static const lean_ctor_object l_Lean_Parser_strLitFnAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_strLitFnAux___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Parser_strLitFnAux___closed__1 = (const lean_object*)&l_Lean_Parser_strLitFnAux___closed__1_value;
static const lean_string_object l_Lean_Parser_strLitFnAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "unterminated string literal"};
static const lean_object* l_Lean_Parser_strLitFnAux___closed__2 = (const lean_object*)&l_Lean_Parser_strLitFnAux___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFnAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFnAux(lean_object*, uint8_t, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_byteStrLitFnAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "non-ASCII character in byte string literal, use `\\x` escapes"};
static const lean_object* l_Lean_Parser_byteStrLitFnAux___closed__0 = (const lean_object*)&l_Lean_Parser_byteStrLitFnAux___closed__0_value;
static const lean_string_object l_Lean_Parser_byteStrLitFnAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "invalid escape sequence in byte string literal"};
static const lean_object* l_Lean_Parser_byteStrLitFnAux___closed__1 = (const lean_object*)&l_Lean_Parser_byteStrLitFnAux___closed__1_value;
static const lean_string_object l_Lean_Parser_byteStrLitFnAux___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "byteStr"};
static const lean_object* l_Lean_Parser_byteStrLitFnAux___closed__2 = (const lean_object*)&l_Lean_Parser_byteStrLitFnAux___closed__2_value;
static const lean_ctor_object l_Lean_Parser_byteStrLitFnAux___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_byteStrLitFnAux___closed__2_value),LEAN_SCALAR_PTR_LITERAL(170, 72, 254, 84, 252, 92, 86, 27)}};
static const lean_object* l_Lean_Parser_byteStrLitFnAux___closed__3 = (const lean_object*)&l_Lean_Parser_byteStrLitFnAux___closed__3_value;
static const lean_string_object l_Lean_Parser_byteStrLitFnAux___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "unterminated byte string literal"};
static const lean_object* l_Lean_Parser_byteStrLitFnAux___closed__4 = (const lean_object*)&l_Lean_Parser_byteStrLitFnAux___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Parser_byteStrLitFnAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_isRawStrLitStart(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_isRawStrLitStart___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "unterminated raw string literal"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_initState(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_rawStrLitFnAux(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_takeDigitsFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "unexpected character"};
static const lean_object* l_Lean_Parser_takeDigitsFn___closed__0 = (const lean_object*)&l_Lean_Parser_takeDigitsFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_takeDigitsFn(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_takeDigitsFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "missing exponent digits in scientific literal"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "decimal number"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 78, .m_capacity = 78, .m_length = 77, .m_data = "unexpected identifier after decimal point; consider parenthesizing the number"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__3 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "scientific"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__0_value),LEAN_SCALAR_PTR_LITERAL(219, 104, 254, 176, 65, 57, 101, 179)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_decimalNumberFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Parser_decimalNumberFn___closed__0 = (const lean_object*)&l_Lean_Parser_decimalNumberFn___closed__0_value;
static const lean_ctor_object l_Lean_Parser_decimalNumberFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_decimalNumberFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Parser_decimalNumberFn___closed__1 = (const lean_object*)&l_Lean_Parser_decimalNumberFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_decimalNumberFn(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_decimalNumberFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_binNumberFn___lam__0(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_binNumberFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_binNumberFn___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_binNumberFn___closed__0 = (const lean_object*)&l_Lean_Parser_binNumberFn___closed__0_value;
static const lean_string_object l_Lean_Parser_binNumberFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "binary number"};
static const lean_object* l_Lean_Parser_binNumberFn___closed__1 = (const lean_object*)&l_Lean_Parser_binNumberFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_octalNumberFn___lam__0(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_octalNumberFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_octalNumberFn___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_octalNumberFn___closed__0 = (const lean_object*)&l_Lean_Parser_octalNumberFn___closed__0_value;
static const lean_string_object l_Lean_Parser_octalNumberFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "octal number"};
static const lean_object* l_Lean_Parser_octalNumberFn___closed__1 = (const lean_object*)&l_Lean_Parser_octalNumberFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_hexNumberFn___lam__0(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Parser_hexNumberFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_hexNumberFn___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_hexNumberFn___closed__0 = (const lean_object*)&l_Lean_Parser_hexNumberFn___closed__0_value;
static const lean_string_object l_Lean_Parser_hexNumberFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "hexadecimal number"};
static const lean_object* l_Lean_Parser_hexNumberFn___closed__1 = (const lean_object*)&l_Lean_Parser_hexNumberFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_numberFnAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "numeral"};
static const lean_object* l_Lean_Parser_numberFnAux___closed__0 = (const lean_object*)&l_Lean_Parser_numberFnAux___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_numberFnAux(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_numberFnAux___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_isIdCont(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_isIdCont___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isToken(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isToken___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_mkTokenAndFixPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "token"};
static const lean_object* l_Lean_Parser_mkTokenAndFixPos___closed__0 = (const lean_object*)&l_Lean_Parser_mkTokenAndFixPos___closed__0_value;
static const lean_string_object l_Lean_Parser_mkTokenAndFixPos___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "forbidden token"};
static const lean_object* l_Lean_Parser_mkTokenAndFixPos___closed__1 = (const lean_object*)&l_Lean_Parser_mkTokenAndFixPos___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_mkTokenAndFixPos(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkTokenAndFixPos___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkIdResult(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkIdResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1___boxed(lean_object*);
static const lean_closure_object l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__0_value;
static const lean_closure_object l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "unterminated identifier escape"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_identFnAux(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_identFnAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape(uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape___boxed(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "invalid Name literal"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_tokenFnAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_updateTokenCache(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_tokenFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_peekTokenAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_peekToken(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_rawIdentFn(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_rawIdentFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_satisfySymbolFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_symbolFnAux___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFnAux___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFnAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_symbolInfo___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_symbolInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_symbolNoAntiquot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolFnAux(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolFn(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_nonReservedSymbolInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Parser_nonReservedSymbolInfo___closed__0 = (const lean_object*)&l_Lean_Parser_nonReservedSymbolInfo___closed__0_value;
static const lean_ctor_object l_Lean_Parser_nonReservedSymbolInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_nonReservedSymbolInfo___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Parser_nonReservedSymbolInfo___closed__1 = (const lean_object*)&l_Lean_Parser_nonReservedSymbolInfo___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolInfo(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolInfo___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolNoAntiquot(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolNoAntiquot___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_strAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_strAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailWs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailWs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBefore(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "checkWsBefore"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 180, 243, 53, 77, 82, 55, 205)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 215, .m_capacity = 215, .m_length = 214, .m_data = "The `ws` parser requires that there is some whitespace at this location.\nFor example, the parser `\"foo\" ws \"+\"` parses `foo +` or `foo/- -/+` but not `foo+`.\n\nThis parser has arity 0 - it does not capture anything."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_checkTailLinebreak_spec__0(lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1___boxed(lean_object*);
static const lean_string_object l_Lean_Parser_checkTailLinebreak___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Lean_Parser_checkTailLinebreak___closed__0 = (const lean_object*)&l_Lean_Parser_checkTailLinebreak___closed__0_value;
static const lean_string_object l_Lean_Parser_checkTailLinebreak___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Lean_Parser_checkTailLinebreak___closed__1 = (const lean_object*)&l_Lean_Parser_checkTailLinebreak___closed__1_value;
static const lean_string_object l_Lean_Parser_checkTailLinebreak___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Lean_Parser_checkTailLinebreak___closed__2 = (const lean_object*)&l_Lean_Parser_checkTailLinebreak___closed__2_value;
static lean_once_cell_t l_Lean_Parser_checkTailLinebreak___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_checkTailLinebreak___closed__3;
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailLinebreak(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailLinebreak___boxed(lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBefore(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "checkLinebreakBefore"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(106, 136, 117, 184, 203, 101, 193, 45)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 187, .m_capacity = 187, .m_length = 186, .m_data = "The `linebreak` parser requires that there is at least one line break at this location.\n(The line break may be inside a comment.)\n\nThis parser has arity 0 - it does not capture anything."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailNoWs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailNoWs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBefore(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "checkNoWsBefore"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 175, 148, 38, 136, 238, 167, 124)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 412, .m_capacity = 412, .m_length = 411, .m_data = "The `noWs` parser requires that there is *no* whitespace between the preceding and following\nparsers. For example, the parser `\"foo\" noWs \"+\"` parses `foo+` but not `foo +`.\n\nThis is almost the same as `\"foo+\"`, but using this parser will make `foo+` a token, which may cause\nproblems for the use of `\"foo\"` and `\"+\"` as separate tokens in other parsers.\n\nThis parser has arity 0 - it does not capture anything."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_unicodeSymbolFnAux___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFnAux___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFnAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolInfo___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolInfo(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_unicodeSymbolFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "', '"};
static const lean_object* l_Lean_Parser_unicodeSymbolFn___closed__0 = (const lean_object*)&l_Lean_Parser_unicodeSymbolFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_mkAtomicInfo(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_expectTokenFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_expectTokenFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_numLitFn(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_numLitNoAntiquot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_numLitNoAntiquot___closed__0;
static lean_once_cell_t l_Lean_Parser_numLitNoAntiquot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_numLitNoAntiquot___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_numLitNoAntiquot;
static const lean_string_object l_Lean_Parser_hexnumFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "hexnum"};
static const lean_object* l_Lean_Parser_hexnumFn___closed__0 = (const lean_object*)&l_Lean_Parser_hexnumFn___closed__0_value;
static const lean_ctor_object l_Lean_Parser_hexnumFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_hexnumFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 252, 51, 178, 203, 245, 189, 159)}};
static const lean_object* l_Lean_Parser_hexnumFn___closed__1 = (const lean_object*)&l_Lean_Parser_hexnumFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_hexnumFn(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_hexnumNoAntiquot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_hexnumNoAntiquot___closed__0;
static lean_once_cell_t l_Lean_Parser_hexnumNoAntiquot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_hexnumNoAntiquot___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_hexnumNoAntiquot;
static const lean_string_object l_Lean_Parser_scientificLitFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "scientific number"};
static const lean_object* l_Lean_Parser_scientificLitFn___closed__0 = (const lean_object*)&l_Lean_Parser_scientificLitFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_scientificLitFn(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_scientificLitNoAntiquot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_scientificLitNoAntiquot___closed__0;
static lean_once_cell_t l_Lean_Parser_scientificLitNoAntiquot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_scientificLitNoAntiquot___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_scientificLitNoAntiquot;
static const lean_string_object l_Lean_Parser_strLitFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "string literal"};
static const lean_object* l_Lean_Parser_strLitFn___closed__0 = (const lean_object*)&l_Lean_Parser_strLitFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFn(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_strLitNoAntiquot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_strLitNoAntiquot___closed__0;
static lean_once_cell_t l_Lean_Parser_strLitNoAntiquot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_strLitNoAntiquot___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_strLitNoAntiquot;
static const lean_string_object l_Lean_Parser_charLitFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "character literal"};
static const lean_object* l_Lean_Parser_charLitFn___closed__0 = (const lean_object*)&l_Lean_Parser_charLitFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_charLitFn(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_charLitNoAntiquot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_charLitNoAntiquot___closed__0;
static lean_once_cell_t l_Lean_Parser_charLitNoAntiquot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_charLitNoAntiquot___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_charLitNoAntiquot;
static const lean_string_object l_Lean_Parser_byteStrLitFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "byte string literal"};
static const lean_object* l_Lean_Parser_byteStrLitFn___closed__0 = (const lean_object*)&l_Lean_Parser_byteStrLitFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_byteStrLitFn(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_byteStrLitNoAntiquot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_byteStrLitNoAntiquot___closed__0;
static lean_once_cell_t l_Lean_Parser_byteStrLitNoAntiquot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_byteStrLitNoAntiquot___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_byteStrLitNoAntiquot;
static const lean_string_object l_Lean_Parser_nameLitFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_Parser_nameLitFn___closed__0 = (const lean_object*)&l_Lean_Parser_nameLitFn___closed__0_value;
static const lean_ctor_object l_Lean_Parser_nameLitFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_nameLitFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l_Lean_Parser_nameLitFn___closed__1 = (const lean_object*)&l_Lean_Parser_nameLitFn___closed__1_value;
static const lean_string_object l_Lean_Parser_nameLitFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Name literal"};
static const lean_object* l_Lean_Parser_nameLitFn___closed__2 = (const lean_object*)&l_Lean_Parser_nameLitFn___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_nameLitFn(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_nameLitNoAntiquot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_nameLitNoAntiquot___closed__0;
static lean_once_cell_t l_Lean_Parser_nameLitNoAntiquot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_nameLitNoAntiquot___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_nameLitNoAntiquot;
static const lean_ctor_object l_Lean_Parser_identFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_nonReservedSymbolInfo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Parser_identFn___closed__0 = (const lean_object*)&l_Lean_Parser_identFn___closed__0_value;
static const lean_string_object l_Lean_Parser_identFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "identifier"};
static const lean_object* l_Lean_Parser_identFn___closed__1 = (const lean_object*)&l_Lean_Parser_identFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_identFn(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_identNoAntiquot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_identNoAntiquot___closed__0;
static lean_once_cell_t l_Lean_Parser_identNoAntiquot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_identNoAntiquot___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_identNoAntiquot;
static const lean_closure_object l_Lean_Parser_rawIdentNoAntiquot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_rawIdentFn___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Parser_rawIdentNoAntiquot___closed__0 = (const lean_object*)&l_Lean_Parser_rawIdentNoAntiquot___closed__0_value;
static const lean_ctor_object l_Lean_Parser_rawIdentNoAntiquot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_errorAtSavedPos___closed__0_value),((lean_object*)&l_Lean_Parser_rawIdentNoAntiquot___closed__0_value)}};
static const lean_object* l_Lean_Parser_rawIdentNoAntiquot___closed__1 = (const lean_object*)&l_Lean_Parser_rawIdentNoAntiquot___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_rawIdentNoAntiquot = (const lean_object*)&l_Lean_Parser_rawIdentNoAntiquot___closed__1_value;
static const lean_ctor_object l_Lean_Parser_identEqFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_identFn___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Parser_identEqFn___closed__0 = (const lean_object*)&l_Lean_Parser_identEqFn___closed__0_value;
static const lean_string_object l_Lean_Parser_identEqFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "identifier '"};
static const lean_object* l_Lean_Parser_identEqFn___closed__1 = (const lean_object*)&l_Lean_Parser_identEqFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_identEqFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_identEq(lean_object*);
static const lean_string_object l_Lean_Parser_hygieneInfoFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l_Lean_Parser_hygieneInfoFn___closed__0 = (const lean_object*)&l_Lean_Parser_hygieneInfoFn___closed__0_value;
static const lean_ctor_object l_Lean_Parser_hygieneInfoFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_hygieneInfoFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l_Lean_Parser_hygieneInfoFn___closed__1 = (const lean_object*)&l_Lean_Parser_hygieneInfoFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_hygieneInfoFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_hygieneInfoFn___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_hygieneInfoNoAntiquot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_hygieneInfoNoAntiquot___closed__0;
static lean_once_cell_t l_Lean_Parser_hygieneInfoNoAntiquot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_hygieneInfoNoAntiquot___closed__1;
LEAN_EXPORT lean_object* l_Lean_Parser_hygieneInfoNoAntiquot;
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepTop(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepTop___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepNewError(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepNewError___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepPrevError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepPrevError___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mergeErrors(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mergeErrors___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepLatest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepLatest___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_replaceLongest(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_replaceLongest___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_invalidLongestMatchParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "longestMatch parsers must generate exactly one Syntax node"};
static const lean_object* l_Lean_Parser_invalidLongestMatchParser___closed__0 = (const lean_object*)&l_Lean_Parser_invalidLongestMatchParser___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_invalidLongestMatchParser(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_runLongestMatchParser(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchMkResult(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchMkResult___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFnAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFnAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_longestMatchFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "longestMatch: empty list"};
static const lean_object* l_Lean_Parser_longestMatchFn___closed__0 = (const lean_object*)&l_Lean_Parser_longestMatchFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFn(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_anyOfFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "anyOf: empty list"};
static const lean_object* l_Lean_Parser_anyOfFn___closed__0 = (const lean_object*)&l_Lean_Parser_anyOfFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_anyOfFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkColEqFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkColEq(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "checkColEq"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(123, 79, 136, 97, 27, 86, 56, 4)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 298, .m_capacity = 298, .m_length = 297, .m_data = "The `colEq` parser ensures that the next token starts at exactly the column of the saved\nposition (see `withPosition`). This can be used to do whitespace sensitive syntax like\na `by` block or `do` block, where all the lines have to line up.\n\nThis parser has arity 0 - it does not capture anything."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGeFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGe(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "checkColGe"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(133, 21, 222, 233, 68, 88, 239, 150)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 473, .m_capacity = 473, .m_length = 472, .m_data = "The `colGe` parser requires that the next token starts from at least the column of the saved\nposition (see `withPosition`), but allows it to be more indented.\nThis can be used for whitespace sensitive syntax to ensure that a block does not go outside a\ncertain indentation scope. For example it is used in the lean grammar for `else if`, to ensure\nthat the `else` is not less indented than the `if` it matches with.\n\nThis parser has arity 0 - it does not capture anything."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGtFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGt(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "checkColGt"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 27, 6, 116, 51, 223, 220, 245)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 571, .m_capacity = 571, .m_length = 570, .m_data = "The `colGt` parser requires that the next token starts a strictly greater column than the saved\nposition (see `withPosition`). This can be used for whitespace sensitive syntax for the arguments\nto a tactic, to ensure that the following tactic is not interpreted as an argument.\n```\nexample (x : False) : False := by\n  revert x\n  exact id\n```\nHere, the `revert` tactic is followed by a list of `colGt ident`, because otherwise it would\ninterpret `exact` as an identifier and try to revert a variable named `exact`.\n\nThis parser has arity 0 - it does not capture anything."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLineEqFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkLineEq(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "checkLineEq"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(238, 130, 255, 142, 22, 38, 200, 197)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 366, .m_capacity = 366, .m_length = 365, .m_data = "The `lineEq` parser requires that the current token is on the same line as the saved position\n(see `withPosition`). This can be used to ensure that composite tokens are not \"broken up\" across\ndifferent lines. For example, `else if` is parsed using `lineEq` to ensure that the two tokens\nare on the same line.\n\nThis parser has arity 0 - it does not capture anything."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "withPosition"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(106, 188, 255, 221, 143, 31, 128, 82)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 760, .m_capacity = 760, .m_length = 759, .m_data = "`withPosition(p)` runs `p` while setting the \"saved position\" to the current position.\nThis has no effect on its own, but various other parsers access this position to achieve some\ncomposite effect:\n\n* `colGt`, `colGe`, `colEq` compare the column of the saved position to the current position,\n  used to implement Python-style indentation sensitive blocks\n* `lineEq` ensures that the current position is still on the same line as the saved position,\n  used to implement composite tokens\n\nThe saved position is only available in the read-only state, which is why this is a scoping parser:\nafter the `withPosition(..)` block the saved position will be restored to its original value.\n\nThis parser has the same arity as `p` - it just forwards the results of `p`."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withoutPosition___lam__0(lean_object*);
static const lean_closure_object l_Lean_Parser_withoutPosition___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_withoutPosition___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_withoutPosition___closed__0 = (const lean_object*)&l_Lean_Parser_withoutPosition___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_withoutPosition(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "withoutPosition"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 222, 221, 61, 47, 46, 252, 242)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 330, .m_capacity = 330, .m_length = 329, .m_data = "`withoutPosition(p)` runs `p` without the saved position, meaning that position-checking\nparsers like `colGt` will have no effect. This is usually used by bracketing constructs like\n`(...)` so that the user can locally override whitespace sensitivity.\n\nThis parser has the same arity as `p` - it just forwards the results of `p`."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withForbidden___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withForbidden(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "withForbidden"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(96, 169, 160, 142, 191, 14, 119, 146)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 496, .m_capacity = 496, .m_length = 495, .m_data = "`withForbidden tk p` runs `p` with `tk` as a \"forbidden token\". This means that if the token\nappears anywhere in `p` (unless it is nested in `withoutForbidden`), parsing will immediately\nstop there, making `tk` effectively a lowest-precedence operator. This is used for parsers like\n`for x in arr do ...`: `arr` is parsed as `withForbidden \"do\" term` because otherwise `arr do ...`\nwould be treated as an application.\n\nThis parser has the same arity as `p` - it just forwards the results of `p`."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_withForbiddens___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__0 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__0_value;
static const lean_string_object l_Lean_Parser_withForbiddens___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__1 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__1_value;
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__2_value_aux_1),((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__2_value_aux_2),((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__2 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__2_value;
static const lean_array_object l_Lean_Parser_withForbiddens___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__3 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__3_value;
static const lean_string_object l_Lean_Parser_withForbiddens___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__4 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__4_value;
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__5_value_aux_1),((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__5_value_aux_2),((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__5 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__5_value;
static const lean_string_object l_Lean_Parser_withForbiddens___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decide"};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__6 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__6_value;
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__7_value_aux_1),((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__7_value_aux_2),((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(53, 158, 1, 232, 101, 200, 191, 197)}};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__7 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__7_value;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__8;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__9;
static const lean_string_object l_Lean_Parser_withForbiddens___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__10 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__10_value;
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__11_value_aux_1),((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__11_value_aux_2),((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__11 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__11_value;
static const lean_ctor_object l_Lean_Parser_withForbiddens___auto__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Lean_Parser_optionalFn___closed__1_value),((lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__3_value)}};
static const lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__12 = (const lean_object*)&l_Lean_Parser_withForbiddens___auto__1___closed__12_value;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__13;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__14;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__15;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__16;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__17;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__18;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__19;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__20;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__21;
static lean_once_cell_t l_Lean_Parser_withForbiddens___auto__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_withForbiddens___auto__1___closed__22;
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens___auto__1;
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "withForbiddens"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 28, 48, 51, 203, 186, 28, 196)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 288, .m_capacity = 288, .m_length = 287, .m_data = "`withForbiddens(tks, p)` runs `p` with every token in `tks` treated as forbidden, i.e. the\ncombined effect of nesting `withForbidden` for each token (see `withForbidden`). The tokens in\n`tks` must be distinct.\n\nThis parser has the same arity as `p` - it just forwards the results of `p`."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___boxed(lean_object*);
static const lean_array_object l_Lean_Parser_withoutForbidden___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Parser_withoutForbidden___lam__0___closed__0 = (const lean_object*)&l_Lean_Parser_withoutForbidden___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_withoutForbidden___lam__0(lean_object*);
static const lean_closure_object l_Lean_Parser_withoutForbidden___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_withoutForbidden___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_withoutForbidden___closed__0 = (const lean_object*)&l_Lean_Parser_withoutForbidden___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_withoutForbidden(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "withoutForbidden"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(232, 23, 219, 174, 6, 42, 106, 219)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 301, .m_capacity = 301, .m_length = 300, .m_data = "`withoutForbidden(p)` runs `p` disabling the \"forbidden token\" (see `withForbidden`), if any.\nThis is usually used by bracketing constructs like `(...)` because there is no parsing ambiguity\ninside these nested constructs.\n\nThis parser has the same arity as `p` - it just forwards the results of `p`."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___boxed(lean_object*);
static const lean_string_object l_Lean_Parser_eoiFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "expected end of file"};
static const lean_object* l_Lean_Parser_eoiFn___closed__0 = (const lean_object*)&l_Lean_Parser_eoiFn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_eoiFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_eoiFn___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_eoi___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_eoi___closed__0;
LEAN_EXPORT lean_object* l_Lean_Parser_eoi;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_insert___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_insert(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited___redArg();
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection___redArg();
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Parser_instInhabitedPrattParsingTables___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Parser_instInhabitedPrattParsingTables___closed__0 = (const lean_object*)&l_Lean_Parser_instInhabitedPrattParsingTables___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instInhabitedPrattParsingTables = (const lean_object*)&l_Lean_Parser_instInhabitedPrattParsingTables___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Parser_instInhabitedLeadingIdentBehavior_default;
LEAN_EXPORT uint8_t l_Lean_Parser_instInhabitedLeadingIdentBehavior;
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqLeadingIdentBehavior_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqLeadingIdentBehavior_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instBEqLeadingIdentBehavior___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instBEqLeadingIdentBehavior_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instBEqLeadingIdentBehavior___closed__0 = (const lean_object*)&l_Lean_Parser_instBEqLeadingIdentBehavior___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instBEqLeadingIdentBehavior = (const lean_object*)&l_Lean_Parser_instBEqLeadingIdentBehavior___closed__0_value;
static const lean_string_object l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Parser.LeadingIdentBehavior.default"};
static const lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__0 = (const lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__0_value;
static const lean_ctor_object l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__0_value)}};
static const lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__1 = (const lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__1_value;
static const lean_string_object l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Parser.LeadingIdentBehavior.symbol"};
static const lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__2 = (const lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__2_value;
static const lean_ctor_object l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__2_value)}};
static const lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__3 = (const lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__3_value;
static const lean_string_object l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.Parser.LeadingIdentBehavior.both"};
static const lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__4 = (const lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__4_value;
static const lean_ctor_object l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__4_value)}};
static const lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__5 = (const lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__5_value;
static lean_once_cell_t l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6;
LEAN_EXPORT lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_instReprLeadingIdentBehavior___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_instReprLeadingIdentBehavior_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instReprLeadingIdentBehavior___closed__0 = (const lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instReprLeadingIdentBehavior = (const lean_object*)&l_Lean_Parser_instReprLeadingIdentBehavior___closed__0_value;
static lean_once_cell_t l_Lean_Parser_instInhabitedParserCategory_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_instInhabitedParserCategory_default___closed__0;
static lean_once_cell_t l_Lean_Parser_instInhabitedParserCategory_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_instInhabitedParserCategory_default___closed__1;
static lean_once_cell_t l_Lean_Parser_instInhabitedParserCategory_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_instInhabitedParserCategory_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserCategory_default;
LEAN_EXPORT lean_object* l_Lean_Parser_instInhabitedParserCategory;
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_indexed(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFnRef;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "categoryParserFnExtension"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(116, 13, 93, 89, 143, 213, 101, 64)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFnExtension;
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_categoryParserFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_categoryParserFn___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_categoryParserFn___closed__0 = (const lean_object*)&l_Lean_Parser_categoryParserFn___closed__0_value;
static const lean_closure_object l_Lean_Parser_categoryParserFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Pi_instInhabited___redArg___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Parser_categoryParserFn___closed__0_value)} };
static const lean_object* l_Lean_Parser_categoryParserFn___closed__1 = (const lean_object*)&l_Lean_Parser_categoryParserFn___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParser___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParser(lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_termParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Lean_Parser_termParser___closed__0 = (const lean_object*)&l_Lean_Parser_termParser___closed__0_value;
static const lean_ctor_object l_Lean_Parser_termParser___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_termParser___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Lean_Parser_termParser___closed__1 = (const lean_object*)&l_Lean_Parser_termParser___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Parser_termParser(lean_object*);
static const lean_string_object l_Lean_Parser_checkNoImmediateColon___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "unexpected ':'"};
static const lean_object* l_Lean_Parser_checkNoImmediateColon___lam__0___closed__0 = (const lean_object*)&l_Lean_Parser_checkNoImmediateColon___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoImmediateColon___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoImmediateColon___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_checkNoImmediateColon___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_checkNoImmediateColon___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_checkNoImmediateColon___closed__0 = (const lean_object*)&l_Lean_Parser_checkNoImmediateColon___closed__0_value;
static const lean_ctor_object l_Lean_Parser_checkNoImmediateColon___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_errorAtSavedPos___closed__0_value),((lean_object*)&l_Lean_Parser_checkNoImmediateColon___closed__0_value)}};
static const lean_object* l_Lean_Parser_checkNoImmediateColon___closed__1 = (const lean_object*)&l_Lean_Parser_checkNoImmediateColon___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_checkNoImmediateColon = (const lean_object*)&l_Lean_Parser_checkNoImmediateColon___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "checkNoImmediateColon"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(106, 36, 224, 107, 75, 228, 108, 120)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "Fail if previous token is immediately followed by ':'."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_setExpectedFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_setExpected(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_pushNone___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_pushNone___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_pushNone___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_pushNone___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_pushNone___closed__0 = (const lean_object*)&l_Lean_Parser_pushNone___closed__0_value;
static const lean_ctor_object l_Lean_Parser_pushNone___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_errorAtSavedPos___closed__0_value),((lean_object*)&l_Lean_Parser_pushNone___closed__0_value)}};
static const lean_object* l_Lean_Parser_pushNone___closed__1 = (const lean_object*)&l_Lean_Parser_pushNone___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_pushNone = (const lean_object*)&l_Lean_Parser_pushNone___closed__1_value;
static const lean_string_object l_Lean_Parser_antiquotNestedExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "antiquotNestedExpr"};
static const lean_object* l_Lean_Parser_antiquotNestedExpr___closed__0 = (const lean_object*)&l_Lean_Parser_antiquotNestedExpr___closed__0_value;
static const lean_ctor_object l_Lean_Parser_antiquotNestedExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_antiquotNestedExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(4, 217, 111, 200, 191, 162, 168, 125)}};
static const lean_object* l_Lean_Parser_antiquotNestedExpr___closed__1 = (const lean_object*)&l_Lean_Parser_antiquotNestedExpr___closed__1_value;
static const lean_string_object l_Lean_Parser_antiquotNestedExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Parser_antiquotNestedExpr___closed__2 = (const lean_object*)&l_Lean_Parser_antiquotNestedExpr___closed__2_value;
static lean_once_cell_t l_Lean_Parser_antiquotNestedExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_antiquotNestedExpr___closed__3;
static lean_once_cell_t l_Lean_Parser_antiquotNestedExpr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_antiquotNestedExpr___closed__4;
static lean_once_cell_t l_Lean_Parser_antiquotNestedExpr___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_antiquotNestedExpr___closed__5;
static lean_once_cell_t l_Lean_Parser_antiquotNestedExpr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_antiquotNestedExpr___closed__6;
static lean_once_cell_t l_Lean_Parser_antiquotNestedExpr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_antiquotNestedExpr___closed__7;
static lean_once_cell_t l_Lean_Parser_antiquotNestedExpr___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_antiquotNestedExpr___closed__8;
static lean_once_cell_t l_Lean_Parser_antiquotNestedExpr___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_antiquotNestedExpr___closed__9;
LEAN_EXPORT lean_object* l_Lean_Parser_antiquotNestedExpr;
static const lean_string_object l_Lean_Parser_antiquotExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Parser_antiquotExpr___closed__0 = (const lean_object*)&l_Lean_Parser_antiquotExpr___closed__0_value;
static lean_once_cell_t l_Lean_Parser_antiquotExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_antiquotExpr___closed__1;
static lean_once_cell_t l_Lean_Parser_antiquotExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_antiquotExpr___closed__2;
static lean_once_cell_t l_Lean_Parser_antiquotExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_antiquotExpr___closed__3;
LEAN_EXPORT lean_object* l_Lean_Parser_antiquotExpr;
static const lean_string_object l_Lean_Parser_tokenAntiquotFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "no space before"};
static const lean_object* l_Lean_Parser_tokenAntiquotFn___closed__0 = (const lean_object*)&l_Lean_Parser_tokenAntiquotFn___closed__0_value;
static lean_once_cell_t l_Lean_Parser_tokenAntiquotFn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_tokenAntiquotFn___closed__1;
static const lean_string_object l_Lean_Parser_tokenAntiquotFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "%"};
static const lean_object* l_Lean_Parser_tokenAntiquotFn___closed__2 = (const lean_object*)&l_Lean_Parser_tokenAntiquotFn___closed__2_value;
static lean_once_cell_t l_Lean_Parser_tokenAntiquotFn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_tokenAntiquotFn___closed__3;
static const lean_string_object l_Lean_Parser_tokenAntiquotFn___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "$"};
static const lean_object* l_Lean_Parser_tokenAntiquotFn___closed__4 = (const lean_object*)&l_Lean_Parser_tokenAntiquotFn___closed__4_value;
static lean_once_cell_t l_Lean_Parser_tokenAntiquotFn___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_tokenAntiquotFn___closed__5;
static lean_once_cell_t l_Lean_Parser_tokenAntiquotFn___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_tokenAntiquotFn___closed__6;
static lean_once_cell_t l_Lean_Parser_tokenAntiquotFn___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_tokenAntiquotFn___closed__7;
static lean_once_cell_t l_Lean_Parser_tokenAntiquotFn___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_tokenAntiquotFn___closed__8;
static lean_once_cell_t l_Lean_Parser_tokenAntiquotFn___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_tokenAntiquotFn___closed__9;
static const lean_string_object l_Lean_Parser_tokenAntiquotFn___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "token_antiquot"};
static const lean_object* l_Lean_Parser_tokenAntiquotFn___closed__10 = (const lean_object*)&l_Lean_Parser_tokenAntiquotFn___closed__10_value;
static const lean_ctor_object l_Lean_Parser_tokenAntiquotFn___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_tokenAntiquotFn___closed__10_value),LEAN_SCALAR_PTR_LITERAL(33, 159, 231, 44, 235, 156, 55, 135)}};
static const lean_object* l_Lean_Parser_tokenAntiquotFn___closed__11 = (const lean_object*)&l_Lean_Parser_tokenAntiquotFn___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Parser_tokenAntiquotFn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_tokenWithAntiquot___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_tokenWithAntiquot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_symbol(lean_object*);
static const lean_closure_object l_Lean_Parser_instCoeStringParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_symbol, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_instCoeStringParser___closed__0 = (const lean_object*)&l_Lean_Parser_instCoeStringParser___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_instCoeStringParser = (const lean_object*)&l_Lean_Parser_instCoeStringParser___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbol(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbol___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_mkAntiquot___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkAntiquot___closed__0;
static lean_once_cell_t l_Lean_Parser_mkAntiquot___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkAntiquot___closed__1;
static lean_once_cell_t l_Lean_Parser_mkAntiquot___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkAntiquot___closed__2;
static lean_once_cell_t l_Lean_Parser_mkAntiquot___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkAntiquot___closed__3;
static lean_once_cell_t l_Lean_Parser_mkAntiquot___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkAntiquot___closed__4;
static const lean_string_object l_Lean_Parser_mkAntiquot___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "no space before spliced term"};
static const lean_object* l_Lean_Parser_mkAntiquot___closed__5 = (const lean_object*)&l_Lean_Parser_mkAntiquot___closed__5_value;
static lean_once_cell_t l_Lean_Parser_mkAntiquot___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkAntiquot___closed__6;
static const lean_string_object l_Lean_Parser_mkAntiquot___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "antiquot"};
static const lean_object* l_Lean_Parser_mkAntiquot___closed__7 = (const lean_object*)&l_Lean_Parser_mkAntiquot___closed__7_value;
static const lean_ctor_object l_Lean_Parser_mkAntiquot___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkAntiquot___closed__7_value),LEAN_SCALAR_PTR_LITERAL(209, 141, 12, 45, 178, 67, 53, 106)}};
static const lean_object* l_Lean_Parser_mkAntiquot___closed__8 = (const lean_object*)&l_Lean_Parser_mkAntiquot___closed__8_value;
static const lean_string_object l_Lean_Parser_mkAntiquot___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "antiquotName"};
static const lean_object* l_Lean_Parser_mkAntiquot___closed__9 = (const lean_object*)&l_Lean_Parser_mkAntiquot___closed__9_value;
static const lean_ctor_object l_Lean_Parser_mkAntiquot___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkAntiquot___closed__9_value),LEAN_SCALAR_PTR_LITERAL(67, 48, 35, 197, 163, 216, 250, 79)}};
static const lean_object* l_Lean_Parser_mkAntiquot___closed__10 = (const lean_object*)&l_Lean_Parser_mkAntiquot___closed__10_value;
static const lean_string_object l_Lean_Parser_mkAntiquot___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "no space before ':"};
static const lean_object* l_Lean_Parser_mkAntiquot___closed__11 = (const lean_object*)&l_Lean_Parser_mkAntiquot___closed__11_value;
static const lean_string_object l_Lean_Parser_mkAntiquot___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_Parser_mkAntiquot___closed__12 = (const lean_object*)&l_Lean_Parser_mkAntiquot___closed__12_value;
static lean_once_cell_t l_Lean_Parser_mkAntiquot___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkAntiquot___closed__13;
static lean_once_cell_t l_Lean_Parser_mkAntiquot___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkAntiquot___closed__14;
static const lean_string_object l_Lean_Parser_mkAntiquot___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "pseudo"};
static const lean_object* l_Lean_Parser_mkAntiquot___closed__15 = (const lean_object*)&l_Lean_Parser_mkAntiquot___closed__15_value;
static const lean_ctor_object l_Lean_Parser_mkAntiquot___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkAntiquot___closed__15_value),LEAN_SCALAR_PTR_LITERAL(246, 255, 48, 87, 29, 98, 48, 237)}};
static const lean_object* l_Lean_Parser_mkAntiquot___closed__16 = (const lean_object*)&l_Lean_Parser_mkAntiquot___closed__16_value;
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquot(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquot___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "mkAntiquot"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(105, 252, 121, 56, 15, 15, 211, 216)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 256, .m_capacity = 256, .m_length = 255, .m_data = "Define parser for `$e` (if `anonymous == true`) and `$e:name`.\n`kind` is embedded in the antiquotation's kind, and checked at syntax `match` unless `isPseudoKind` is true.\nAntiquotations can be escaped as in `$$e`, which produces the syntax tree for `$e`."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotFn(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquot(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "withAntiquot"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 88, 47, 17, 27, 77, 70, 127)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Optimized version of `mkAntiquot ... <|> p`."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotAcceptLhs(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "withAntiquotAcceptLhs"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 82, 64, 68, 27, 164, 181, 212)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 283, .m_capacity = 283, .m_length = 282, .m_data = "Like `withAntiquot`, but uses `OrElseOnAntiquotBehavior.acceptLhs` instead of `.takeLongest`.\nThis means that when the antiquotation parser `antiquotP` succeeds, `p` is not tried.\nThis is useful when `p` has side effects on the parser stack that would not be undone by\nbacktracking."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withoutInfo(lean_object*);
static const lean_string_object l_Lean_Parser_mkAntiquotSplice___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "antiquot_scope"};
static const lean_object* l_Lean_Parser_mkAntiquotSplice___closed__0 = (const lean_object*)&l_Lean_Parser_mkAntiquotSplice___closed__0_value;
static const lean_ctor_object l_Lean_Parser_mkAntiquotSplice___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_mkAntiquotSplice___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 75, 125, 66, 98, 92, 21, 108)}};
static const lean_object* l_Lean_Parser_mkAntiquotSplice___closed__1 = (const lean_object*)&l_Lean_Parser_mkAntiquotSplice___closed__1_value;
static lean_once_cell_t l_Lean_Parser_mkAntiquotSplice___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkAntiquotSplice___closed__2;
static lean_once_cell_t l_Lean_Parser_mkAntiquotSplice___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_mkAntiquotSplice___closed__3;
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquotSplice(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "mkAntiquotSplice"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(14, 175, 234, 39, 152, 246, 57, 50)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Parse `$[p]suffix`, e.g. `$[p],*`."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "antiquot_suffix_splice"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 22, 214, 220, 194, 127, 23, 217)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSuffixSplice___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSuffixSplice(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "withAntiquotSuffixSplice"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 216, 213, 160, 91, 190, 161, 104)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__1 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__1_value;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "Parse `suffix` after an antiquotation, e.g. `$x,*`, and put both into a new node."};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__2 = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSpliceAndSuffix(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_nodeWithAntiquot(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_nodeWithAntiquot___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_sepByElemParser___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sepBy"};
static const lean_object* l_Lean_Parser_sepByElemParser___closed__0 = (const lean_object*)&l_Lean_Parser_sepByElemParser___closed__0_value;
static const lean_ctor_object l_Lean_Parser_sepByElemParser___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_sepByElemParser___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 56, 254, 223, 11, 70, 55, 147)}};
static const lean_object* l_Lean_Parser_sepByElemParser___closed__1 = (const lean_object*)&l_Lean_Parser_sepByElemParser___closed__1_value;
static const lean_string_object l_Lean_Parser_sepByElemParser___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l_Lean_Parser_sepByElemParser___closed__2 = (const lean_object*)&l_Lean_Parser_sepByElemParser___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_sepByElemParser(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParserAux(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParserAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParser(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_trailingLoopStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_trailingLoop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_prattParser(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_prattParser___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Parser_fieldIdxFn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "field index"};
static const lean_object* l_Lean_Parser_fieldIdxFn___closed__0 = (const lean_object*)&l_Lean_Parser_fieldIdxFn___closed__0_value;
static const lean_string_object l_Lean_Parser_fieldIdxFn___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fieldIdx"};
static const lean_object* l_Lean_Parser_fieldIdxFn___closed__1 = (const lean_object*)&l_Lean_Parser_fieldIdxFn___closed__1_value;
static const lean_ctor_object l_Lean_Parser_fieldIdxFn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Parser_fieldIdxFn___closed__1_value),LEAN_SCALAR_PTR_LITERAL(243, 141, 165, 29, 238, 211, 61, 163)}};
static const lean_object* l_Lean_Parser_fieldIdxFn___closed__2 = (const lean_object*)&l_Lean_Parser_fieldIdxFn___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Parser_fieldIdxFn(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Parser_fieldIdx___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_fieldIdx___closed__0;
static lean_once_cell_t l_Lean_Parser_fieldIdx___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_fieldIdx___closed__1;
static lean_once_cell_t l_Lean_Parser_fieldIdx___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_fieldIdx___closed__2;
static lean_once_cell_t l_Lean_Parser_fieldIdx___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Parser_fieldIdx___closed__3;
LEAN_EXPORT lean_object* l_Lean_Parser_fieldIdx;
LEAN_EXPORT lean_object* l_Lean_Parser_skip___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_skip___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Parser_skip___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Parser_skip___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Parser_skip___closed__0 = (const lean_object*)&l_Lean_Parser_skip___closed__0_value;
static const lean_ctor_object l_Lean_Parser_skip___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Parser_epsilonInfo___closed__2_value),((lean_object*)&l_Lean_Parser_skip___closed__0_value)}};
static const lean_object* l_Lean_Parser_skip___closed__1 = (const lean_object*)&l_Lean_Parser_skip___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Parser_skip = (const lean_object*)&l_Lean_Parser_skip___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_dbgTraceStateFn___lam__0(lean_object* v_s_x27_1_, lean_object* v_x_2_){
_start:
{
lean_inc_ref(v_s_x27_1_);
return v_s_x27_1_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_dbgTraceStateFn___lam__0___boxed(lean_object* v_s_x27_3_, lean_object* v_x_4_){
_start:
{
lean_object* v_res_5_; 
v_res_5_ = l_Lean_Parser_dbgTraceStateFn___lam__0(v_s_x27_3_, v_x_4_);
lean_dec_ref(v_s_x27_3_);
return v_res_5_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0_spec__0(lean_object* v_x_7_, lean_object* v_x_8_){
_start:
{
if (!lean_is_scalar(v_x_8_))
{
lean_object* v_head_9_; lean_object* v_tail_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v_head_9_ = lean_ctor_get(v_x_8_, 0);
lean_inc(v_head_9_);
v_tail_10_ = lean_ctor_get(v_x_8_, 1);
lean_inc(v_tail_10_);
lean_dec_ref_known(v_x_8_, 2);
v___x_11_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0_spec__0___closed__0));
v___x_12_ = lean_string_append(v_x_7_, v___x_11_);
v___x_13_ = lean_box(0);
v___x_14_ = 0;
v___x_15_ = l_Lean_Syntax_formatStx(v_head_9_, v___x_13_, v___x_14_);
v___x_16_ = l_Std_Format_defWidth;
v___x_17_ = lean_unsigned_to_nat(0u);
v___x_18_ = l_Std_Format_pretty(v___x_15_, v___x_16_, v___x_17_, v___x_17_);
v___x_19_ = lean_string_append(v___x_12_, v___x_18_);
lean_dec_ref(v___x_18_);
v_x_7_ = v___x_19_;
v_x_8_ = v_tail_10_;
goto _start;
}
else
{
return v_x_7_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0(lean_object* v_x_24_){
_start:
{
if (!lean_is_scalar(v_x_24_))
{
lean_object* v_tail_26_; 
v_tail_26_ = lean_ctor_get(v_x_24_, 1);
if (!lean_is_scalar(v_tail_26_))
{
lean_object* v_head_38_; lean_object* v___x_39_; lean_object* v___x_40_; uint8_t v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; uint32_t v___x_48_; lean_object* v___x_49_; 
lean_inc_ref(v_tail_26_);
v_head_38_ = lean_ctor_get(v_x_24_, 0);
lean_inc(v_head_38_);
lean_dec_ref_known(v_x_24_, 2);
v___x_39_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__1));
v___x_40_ = lean_box(0);
v___x_41_ = 0;
v___x_42_ = l_Lean_Syntax_formatStx(v_head_38_, v___x_40_, v___x_41_);
v___x_43_ = l_Std_Format_defWidth;
v___x_44_ = lean_unsigned_to_nat(0u);
v___x_45_ = l_Std_Format_pretty(v___x_42_, v___x_43_, v___x_44_, v___x_44_);
v___x_46_ = lean_string_append(v___x_39_, v___x_45_);
lean_dec_ref(v___x_45_);
v___x_47_ = l_List_foldl___at___00List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0_spec__0(v___x_46_, v_tail_26_);
v___x_48_ = 93;
v___x_49_ = lean_string_push(v___x_47_, v___x_48_);
return v___x_49_;
}
else
{
lean_object* v_head_27_; lean_object* v___x_28_; lean_object* v___x_29_; uint8_t v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
v_head_27_ = lean_ctor_get(v_x_24_, 0);
lean_inc(v_head_27_);
lean_dec_ref_known(v_x_24_, 2);
v___x_28_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__1));
v___x_29_ = lean_box(0);
v___x_30_ = 0;
v___x_31_ = l_Lean_Syntax_formatStx(v_head_27_, v___x_29_, v___x_30_);
v___x_32_ = l_Std_Format_defWidth;
v___x_33_ = lean_unsigned_to_nat(0u);
v___x_34_ = l_Std_Format_pretty(v___x_31_, v___x_32_, v___x_33_, v___x_33_);
v___x_35_ = lean_string_append(v___x_28_, v___x_34_);
lean_dec_ref(v___x_34_);
v___x_36_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__2));
v___x_37_ = lean_string_append(v___x_35_, v___x_36_);
return v___x_37_;
}
}
else
{
lean_object* v___x_25_; 
v___x_25_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__0));
return v___x_25_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_dbgTraceStateFn(lean_object* v_label_57_, lean_object* v_p_58_, lean_object* v_c_59_, lean_object* v_s_60_){
_start:
{
lean_object* v_stxStack_61_; lean_object* v_s_x27_62_; lean_object* v_stxStack_63_; lean_object* v_pos_64_; lean_object* v_errorMsg_65_; lean_object* v_sz_66_; lean_object* v___f_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___y_75_; 
v_stxStack_61_ = lean_ctor_get(v_s_60_, 0);
lean_inc_ref(v_stxStack_61_);
v_s_x27_62_ = lean_apply_2(v_p_58_, v_c_59_, v_s_60_);
v_stxStack_63_ = lean_ctor_get(v_s_x27_62_, 0);
lean_inc_ref(v_stxStack_63_);
v_pos_64_ = lean_ctor_get(v_s_x27_62_, 2);
lean_inc(v_pos_64_);
v_errorMsg_65_ = lean_ctor_get(v_s_x27_62_, 4);
lean_inc(v_errorMsg_65_);
v_sz_66_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_61_);
lean_dec_ref(v_stxStack_61_);
v___f_67_ = lean_alloc_closure((void*)(l_Lean_Parser_dbgTraceStateFn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_67_, 0, v_s_x27_62_);
v___x_68_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__0));
v___x_69_ = lean_string_append(v_label_57_, v___x_68_);
v___x_70_ = l_Nat_reprFast(v_pos_64_);
lean_dec(v_pos_64_);
v___x_71_ = lean_string_append(v___x_69_, v___x_70_);
lean_dec_ref(v___x_70_);
v___x_72_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__1));
v___x_73_ = lean_string_append(v___x_71_, v___x_72_);
if (!lean_is_scalar(v_errorMsg_65_))
{
lean_object* v_val_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v_val_88_ = lean_ctor_get(v_errorMsg_65_, 0);
lean_inc(v_val_88_);
lean_dec_ref_known(v_errorMsg_65_, 1);
v___x_89_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__5));
v___x_90_ = l_Lean_Parser_Error_toString(v_val_88_);
v___x_91_ = l_addParenHeuristic(v___x_90_);
v___x_92_ = lean_string_append(v___x_89_, v___x_91_);
lean_dec_ref(v___x_91_);
v___x_93_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__6));
v___x_94_ = lean_string_append(v___x_92_, v___x_93_);
v___y_75_ = v___x_94_;
goto v___jp_74_;
}
else
{
lean_object* v___x_87_; 
v___x_87_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__4));
v___y_75_ = v___x_87_;
goto v___jp_74_;
}
v___jp_74_:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_76_ = lean_string_append(v___x_73_, v___y_75_);
lean_dec_ref(v___y_75_);
v___x_77_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__2));
v___x_78_ = lean_string_append(v___x_76_, v___x_77_);
v___x_79_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_63_);
v___x_80_ = l_Lean_Parser_SyntaxStack_extract(v_stxStack_63_, v_sz_66_, v___x_79_);
lean_dec(v___x_79_);
lean_dec(v_sz_66_);
lean_dec_ref(v_stxStack_63_);
v___x_81_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__3));
v___x_82_ = lean_array_to_list(v___x_80_);
v___x_83_ = l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0(v___x_82_);
v___x_84_ = lean_string_append(v___x_81_, v___x_83_);
lean_dec_ref(v___x_83_);
v___x_85_ = lean_string_append(v___x_78_, v___x_84_);
lean_dec_ref(v___x_84_);
v___x_86_ = lean_dbg_trace(v___x_85_, v___f_67_);
return v___x_86_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_dbgTraceState(lean_object* v_label_95_, lean_object* v_p_96_){
_start:
{
lean_object* v_info_97_; lean_object* v_fn_98_; lean_object* v___x_100_; uint8_t v_isShared_101_; uint8_t v_isSharedCheck_106_; 
v_info_97_ = lean_ctor_get(v_p_96_, 0);
v_fn_98_ = lean_ctor_get(v_p_96_, 1);
v_isSharedCheck_106_ = !lean_is_exclusive(v_p_96_);
if (v_isSharedCheck_106_ == 0)
{
v___x_100_ = v_p_96_;
v_isShared_101_ = v_isSharedCheck_106_;
goto v_resetjp_99_;
}
else
{
lean_inc(v_fn_98_);
lean_inc(v_info_97_);
lean_dec(v_p_96_);
v___x_100_ = lean_box(0);
v_isShared_101_ = v_isSharedCheck_106_;
goto v_resetjp_99_;
}
v_resetjp_99_:
{
lean_object* v___x_102_; lean_object* v___x_104_; 
v___x_102_ = lean_alloc_closure((void*)(l_Lean_Parser_dbgTraceStateFn), 4, 2);
lean_closure_set(v___x_102_, 0, v_label_95_);
lean_closure_set(v___x_102_, 1, v_fn_98_);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 1, v___x_102_);
v___x_104_ = v___x_100_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v_info_97_);
lean_ctor_set(v_reuseFailAlloc_105_, 1, v___x_102_);
v___x_104_ = v_reuseFailAlloc_105_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
return v___x_104_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_epsilonInfo___lam__0(lean_object* v___y_107_){
_start:
{
lean_inc(v___y_107_);
return v___y_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_epsilonInfo___lam__0___boxed(lean_object* v___y_108_){
_start:
{
lean_object* v_res_109_; 
v_res_109_ = l_Lean_Parser_epsilonInfo___lam__0(v___y_108_);
lean_dec(v___y_108_);
return v_res_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_epsilonInfo___lam__1(lean_object* v___y_110_){
_start:
{
lean_inc_ref(v___y_110_);
return v___y_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_epsilonInfo___lam__1___boxed(lean_object* v___y_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l_Lean_Parser_epsilonInfo___lam__1(v___y_111_);
lean_dec_ref(v___y_111_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkStackTopFn___redArg(lean_object* v_p_120_, lean_object* v_msg_121_, lean_object* v_s_122_){
_start:
{
lean_object* v_stxStack_123_; lean_object* v___x_124_; lean_object* v___x_125_; uint8_t v___x_126_; 
v_stxStack_123_ = lean_ctor_get(v_s_122_, 0);
v___x_124_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_123_);
v___x_125_ = lean_apply_1(v_p_120_, v___x_124_);
v___x_126_ = lean_unbox(v___x_125_);
if (v___x_126_ == 0)
{
uint8_t v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_127_ = 1;
v___x_128_ = lean_box(0);
v___x_129_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_122_, v_msg_121_, v___x_128_, v___x_127_);
return v___x_129_;
}
else
{
lean_dec_ref(v_msg_121_);
return v_s_122_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkStackTopFn(lean_object* v_p_130_, lean_object* v_msg_131_, lean_object* v_x_132_, lean_object* v_s_133_){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = l_Lean_Parser_checkStackTopFn___redArg(v_p_130_, v_msg_131_, v_s_133_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkStackTopFn___boxed(lean_object* v_p_135_, lean_object* v_msg_136_, lean_object* v_x_137_, lean_object* v_s_138_){
_start:
{
lean_object* v_res_139_; 
v_res_139_ = l_Lean_Parser_checkStackTopFn(v_p_135_, v_msg_136_, v_x_137_, v_s_138_);
lean_dec_ref(v_x_137_);
return v_res_139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkStackTop(lean_object* v_p_140_, lean_object* v_msg_141_){
_start:
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_142_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_143_ = lean_alloc_closure((void*)(l_Lean_Parser_checkStackTopFn___boxed), 4, 2);
lean_closure_set(v___x_143_, 0, v_p_140_);
lean_closure_set(v___x_143_, 1, v_msg_141_);
v___x_144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_142_);
lean_ctor_set(v___x_144_, 1, v___x_143_);
return v___x_144_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(lean_object* v_x_145_, lean_object* v_x_146_){
_start:
{
if (!lean_is_scalar(v_x_145_))
{
if (!lean_is_scalar(v_x_146_))
{
lean_object* v_val_150_; lean_object* v_val_151_; uint8_t v___x_152_; 
v_val_150_ = lean_ctor_get(v_x_145_, 0);
v_val_151_ = lean_ctor_get(v_x_146_, 0);
v___x_152_ = l_Lean_Parser_instBEqError_beq(v_val_150_, v_val_151_);
return v___x_152_;
}
else
{
uint8_t v___x_149_; 
v___x_149_ = 0;
return v___x_149_;
}
}
else
{
if (!lean_is_scalar(v_x_146_))
{
uint8_t v___x_148_; 
v___x_148_ = 0;
return v___x_148_;
}
else
{
uint8_t v___x_147_; 
v___x_147_ = 1;
return v___x_147_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0___boxed(lean_object* v_x_153_, lean_object* v_x_154_){
_start:
{
uint8_t v_res_155_; lean_object* v_r_156_; 
v_res_155_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_x_153_, v_x_154_);
lean_dec(v_x_154_);
lean_dec(v_x_153_);
v_r_156_ = lean_box(v_res_155_);
return v_r_156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_andthenFn(lean_object* v_p_157_, lean_object* v_q_158_, lean_object* v_c_159_, lean_object* v_s_160_){
_start:
{
lean_object* v_s_161_; lean_object* v_errorMsg_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
lean_inc_ref(v_c_159_);
v_s_161_ = lean_apply_2(v_p_157_, v_c_159_, v_s_160_);
v_errorMsg_162_ = lean_ctor_get(v_s_161_, 4);
lean_inc(v_errorMsg_162_);
v___x_163_ = lean_box(0);
v___x_164_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_162_, v___x_163_);
lean_dec(v_errorMsg_162_);
if (v___x_164_ == 0)
{
lean_dec_ref(v_c_159_);
lean_dec_ref(v_q_158_);
return v_s_161_;
}
else
{
lean_object* v___x_165_; 
v___x_165_ = lean_apply_2(v_q_158_, v_c_159_, v_s_161_);
return v___x_165_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_andthenInfo___lam__0(lean_object* v_collectKinds_166_, lean_object* v_collectKinds_167_, lean_object* v___y_168_){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; 
v___x_169_ = lean_apply_1(v_collectKinds_166_, v___y_168_);
v___x_170_ = lean_apply_1(v_collectKinds_167_, v___x_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_andthenInfo___lam__1(lean_object* v_collectTokens_171_, lean_object* v_collectTokens_172_, lean_object* v___y_173_){
_start:
{
lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_174_ = lean_apply_1(v_collectTokens_171_, v___y_173_);
v___x_175_ = lean_apply_1(v_collectTokens_172_, v___x_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_andthenInfo(lean_object* v_p_176_, lean_object* v_q_177_){
_start:
{
lean_object* v_collectTokens_178_; lean_object* v_collectKinds_179_; lean_object* v_firstTokens_180_; lean_object* v_collectTokens_181_; lean_object* v_collectKinds_182_; lean_object* v_firstTokens_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_193_; 
v_collectTokens_178_ = lean_ctor_get(v_p_176_, 0);
lean_inc_ref(v_collectTokens_178_);
v_collectKinds_179_ = lean_ctor_get(v_p_176_, 1);
lean_inc_ref(v_collectKinds_179_);
v_firstTokens_180_ = lean_ctor_get(v_p_176_, 2);
lean_inc(v_firstTokens_180_);
lean_dec_ref(v_p_176_);
v_collectTokens_181_ = lean_ctor_get(v_q_177_, 0);
v_collectKinds_182_ = lean_ctor_get(v_q_177_, 1);
v_firstTokens_183_ = lean_ctor_get(v_q_177_, 2);
v_isSharedCheck_193_ = !lean_is_exclusive(v_q_177_);
if (v_isSharedCheck_193_ == 0)
{
v___x_185_ = v_q_177_;
v_isShared_186_ = v_isSharedCheck_193_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_firstTokens_183_);
lean_inc(v_collectKinds_182_);
lean_inc(v_collectTokens_181_);
lean_dec(v_q_177_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_193_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___f_187_; lean_object* v___f_188_; lean_object* v___x_189_; lean_object* v___x_191_; 
v___f_187_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__0), 3, 2);
lean_closure_set(v___f_187_, 0, v_collectKinds_182_);
lean_closure_set(v___f_187_, 1, v_collectKinds_179_);
v___f_188_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__1), 3, 2);
lean_closure_set(v___f_188_, 0, v_collectTokens_181_);
lean_closure_set(v___f_188_, 1, v_collectTokens_178_);
v___x_189_ = l_Lean_Parser_FirstTokens_seq(v_firstTokens_180_, v_firstTokens_183_);
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 2, v___x_189_);
lean_ctor_set(v___x_185_, 1, v___f_187_);
lean_ctor_set(v___x_185_, 0, v___f_188_);
v___x_191_ = v___x_185_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v___f_188_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v___f_187_);
lean_ctor_set(v_reuseFailAlloc_192_, 2, v___x_189_);
v___x_191_ = v_reuseFailAlloc_192_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
return v___x_191_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instAndThenParserFn___lam__0(lean_object* v_p1_194_, lean_object* v_p2_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_198_ = lean_box(0);
v___x_199_ = lean_apply_1(v_p2_195_, v___x_198_);
v___x_200_ = l_Lean_Parser_andthenFn(v_p1_194_, v___x_199_, v___y_196_, v___y_197_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_andthen(lean_object* v_p_203_, lean_object* v_q_204_){
_start:
{
lean_object* v_info_205_; lean_object* v_fn_206_; lean_object* v_info_207_; lean_object* v_fn_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_217_; 
v_info_205_ = lean_ctor_get(v_p_203_, 0);
lean_inc_ref(v_info_205_);
v_fn_206_ = lean_ctor_get(v_p_203_, 1);
lean_inc_ref(v_fn_206_);
lean_dec_ref(v_p_203_);
v_info_207_ = lean_ctor_get(v_q_204_, 0);
v_fn_208_ = lean_ctor_get(v_q_204_, 1);
v_isSharedCheck_217_ = !lean_is_exclusive(v_q_204_);
if (v_isSharedCheck_217_ == 0)
{
v___x_210_ = v_q_204_;
v_isShared_211_ = v_isSharedCheck_217_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_fn_208_);
lean_inc(v_info_207_);
lean_dec(v_q_204_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_217_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_215_; 
v___x_212_ = l_Lean_Parser_andthenInfo(v_info_205_, v_info_207_);
v___x_213_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_213_, 0, v_fn_206_);
lean_closure_set(v___x_213_, 1, v_fn_208_);
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 1, v___x_213_);
lean_ctor_set(v___x_210_, 0, v___x_212_);
v___x_215_ = v___x_210_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___x_212_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v___x_213_);
v___x_215_ = v_reuseFailAlloc_216_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
return v___x_215_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instAndThenParser___lam__0(lean_object* v_a_218_, lean_object* v_b_219_){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; 
v___x_220_ = lean_box(0);
v___x_221_ = lean_apply_1(v_b_219_, v___x_220_);
v___x_222_ = l_Lean_Parser_andthen(v_a_218_, v___x_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nodeFn(lean_object* v_n_225_, lean_object* v_p_226_, lean_object* v_c_227_, lean_object* v_s_228_){
_start:
{
lean_object* v_iniSz_229_; lean_object* v_s_230_; lean_object* v___x_231_; 
v_iniSz_229_ = l_Lean_Parser_ParserState_stackSize(v_s_228_);
v_s_230_ = lean_apply_2(v_p_226_, v_c_227_, v_s_228_);
v___x_231_ = l_Lean_Parser_ParserState_mkNode(v_s_230_, v_n_225_, v_iniSz_229_);
lean_dec(v_iniSz_229_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingNodeFn(lean_object* v_n_232_, lean_object* v_p_233_, lean_object* v_c_234_, lean_object* v_s_235_){
_start:
{
lean_object* v_iniSz_236_; lean_object* v_s_237_; lean_object* v___x_238_; 
v_iniSz_236_ = l_Lean_Parser_ParserState_stackSize(v_s_235_);
v_s_237_ = lean_apply_2(v_p_233_, v_c_234_, v_s_235_);
v___x_238_ = l_Lean_Parser_ParserState_mkTrailingNode(v_s_237_, v_n_232_, v_iniSz_236_);
lean_dec(v_iniSz_236_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nodeInfo___lam__0(lean_object* v_collectKinds_239_, lean_object* v_n_240_, lean_object* v_s_241_){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_242_ = lean_apply_1(v_collectKinds_239_, v_s_241_);
v___x_243_ = l_Lean_Parser_SyntaxNodeKindSet_insert(v___x_242_, v_n_240_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nodeInfo(lean_object* v_n_244_, lean_object* v_p_245_){
_start:
{
lean_object* v_collectTokens_246_; lean_object* v_collectKinds_247_; lean_object* v_firstTokens_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_256_; 
v_collectTokens_246_ = lean_ctor_get(v_p_245_, 0);
v_collectKinds_247_ = lean_ctor_get(v_p_245_, 1);
v_firstTokens_248_ = lean_ctor_get(v_p_245_, 2);
v_isSharedCheck_256_ = !lean_is_exclusive(v_p_245_);
if (v_isSharedCheck_256_ == 0)
{
v___x_250_ = v_p_245_;
v_isShared_251_ = v_isSharedCheck_256_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_firstTokens_248_);
lean_inc(v_collectKinds_247_);
lean_inc(v_collectTokens_246_);
lean_dec(v_p_245_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_256_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v___f_252_; lean_object* v___x_254_; 
v___f_252_ = lean_alloc_closure((void*)(l_Lean_Parser_nodeInfo___lam__0), 3, 2);
lean_closure_set(v___f_252_, 0, v_collectKinds_247_);
lean_closure_set(v___f_252_, 1, v_n_244_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 1, v___f_252_);
v___x_254_ = v___x_250_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_collectTokens_246_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v___f_252_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_firstTokens_248_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_node(lean_object* v_n_257_, lean_object* v_p_258_){
_start:
{
lean_object* v_info_259_; lean_object* v_fn_260_; lean_object* v___x_262_; uint8_t v_isShared_263_; uint8_t v_isSharedCheck_269_; 
v_info_259_ = lean_ctor_get(v_p_258_, 0);
v_fn_260_ = lean_ctor_get(v_p_258_, 1);
v_isSharedCheck_269_ = !lean_is_exclusive(v_p_258_);
if (v_isSharedCheck_269_ == 0)
{
v___x_262_ = v_p_258_;
v_isShared_263_ = v_isSharedCheck_269_;
goto v_resetjp_261_;
}
else
{
lean_inc(v_fn_260_);
lean_inc(v_info_259_);
lean_dec(v_p_258_);
v___x_262_ = lean_box(0);
v_isShared_263_ = v_isSharedCheck_269_;
goto v_resetjp_261_;
}
v_resetjp_261_:
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_267_; 
lean_inc(v_n_257_);
v___x_264_ = l_Lean_Parser_nodeInfo(v_n_257_, v_info_259_);
v___x_265_ = lean_alloc_closure((void*)(l_Lean_Parser_nodeFn), 4, 2);
lean_closure_set(v___x_265_, 0, v_n_257_);
lean_closure_set(v___x_265_, 1, v_fn_260_);
if (v_isShared_263_ == 0)
{
lean_ctor_set(v___x_262_, 1, v___x_265_);
lean_ctor_set(v___x_262_, 0, v___x_264_);
v___x_267_ = v___x_262_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v___x_264_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v___x_265_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_errorFn___redArg(lean_object* v_msg_270_, lean_object* v_s_271_){
_start:
{
lean_object* v___x_272_; uint8_t v___x_273_; lean_object* v___x_274_; 
v___x_272_ = lean_box(0);
v___x_273_ = 1;
v___x_274_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_271_, v_msg_270_, v___x_272_, v___x_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_errorFn(lean_object* v_msg_275_, lean_object* v_x_276_, lean_object* v_s_277_){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = l_Lean_Parser_errorFn___redArg(v_msg_275_, v_s_277_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_errorFn___boxed(lean_object* v_msg_279_, lean_object* v_x_280_, lean_object* v_s_281_){
_start:
{
lean_object* v_res_282_; 
v_res_282_ = l_Lean_Parser_errorFn(v_msg_279_, v_x_280_, v_s_281_);
lean_dec_ref(v_x_280_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_error(lean_object* v_msg_283_){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_284_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_285_ = lean_alloc_closure((void*)(l_Lean_Parser_errorFn___boxed), 3, 1);
lean_closure_set(v___x_285_, 0, v_msg_283_);
v___x_286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_286_, 0, v___x_284_);
lean_ctor_set(v___x_286_, 1, v___x_285_);
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_errorAtSavedPosFn(lean_object* v_msg_287_, uint8_t v_delta_288_, lean_object* v_c_289_, lean_object* v_s_290_){
_start:
{
lean_object* v_toCacheableParserContext_291_; lean_object* v_savedPos_x3f_292_; 
v_toCacheableParserContext_291_ = lean_ctor_get(v_c_289_, 2);
v_savedPos_x3f_292_ = lean_ctor_get(v_toCacheableParserContext_291_, 2);
lean_inc(v_savedPos_x3f_292_);
if (!lean_is_scalar(v_savedPos_x3f_292_))
{
if (v_delta_288_ == 0)
{
lean_object* v_val_293_; lean_object* v___x_294_; 
lean_dec_ref(v_c_289_);
v_val_293_ = lean_ctor_get(v_savedPos_x3f_292_, 0);
lean_inc(v_val_293_);
lean_dec_ref_known(v_savedPos_x3f_292_, 1);
v___x_294_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_290_, v_msg_287_, v_val_293_);
return v___x_294_;
}
else
{
lean_object* v_toInputContext_295_; lean_object* v_val_296_; lean_object* v_inputString_297_; lean_object* v___x_298_; lean_object* v___x_299_; 
v_toInputContext_295_ = lean_ctor_get(v_c_289_, 0);
lean_inc_ref(v_toInputContext_295_);
lean_dec_ref(v_c_289_);
v_val_296_ = lean_ctor_get(v_savedPos_x3f_292_, 0);
lean_inc(v_val_296_);
lean_dec_ref_known(v_savedPos_x3f_292_, 1);
v_inputString_297_ = lean_ctor_get(v_toInputContext_295_, 0);
lean_inc_ref(v_inputString_297_);
lean_dec_ref(v_toInputContext_295_);
v___x_298_ = lean_string_utf8_next(v_inputString_297_, v_val_296_);
lean_dec(v_val_296_);
lean_dec_ref(v_inputString_297_);
v___x_299_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_290_, v_msg_287_, v___x_298_);
return v___x_299_;
}
}
else
{
lean_dec_ref(v_c_289_);
lean_dec_ref(v_msg_287_);
return v_s_290_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_errorAtSavedPosFn___boxed(lean_object* v_msg_300_, lean_object* v_delta_301_, lean_object* v_c_302_, lean_object* v_s_303_){
_start:
{
uint8_t v_delta_boxed_304_; lean_object* v_res_305_; 
v_delta_boxed_304_ = lean_unbox(v_delta_301_);
v_res_305_ = l_Lean_Parser_errorAtSavedPosFn(v_msg_300_, v_delta_boxed_304_, v_c_302_, v_s_303_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_errorAtSavedPos(lean_object* v_msg_310_, uint8_t v_delta_311_){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_312_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_313_ = lean_box(v_delta_311_);
v___x_314_ = lean_alloc_closure((void*)(l_Lean_Parser_errorAtSavedPosFn___boxed), 4, 2);
lean_closure_set(v___x_314_, 0, v_msg_310_);
lean_closure_set(v___x_314_, 1, v___x_313_);
v___x_315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_315_, 0, v___x_312_);
lean_ctor_set(v___x_315_, 1, v___x_314_);
return v___x_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_errorAtSavedPos___boxed(lean_object* v_msg_316_, lean_object* v_delta_317_){
_start:
{
uint8_t v_delta_boxed_318_; lean_object* v_res_319_; 
v_delta_boxed_318_ = lean_unbox(v_delta_317_);
v_res_319_ = l_Lean_Parser_errorAtSavedPos(v_msg_316_, v_delta_boxed_318_);
return v_res_319_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1(){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_329_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__3));
v___x_330_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__4));
return l_Lean_addBuiltinDocString(v___x_329_, v___x_330_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___boxed(lean_object* v_a_333_){
_start:
{
lean_object* v_res_334_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1();
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkPrecFn(lean_object* v_prec_336_, lean_object* v_c_337_, lean_object* v_s_338_){
_start:
{
lean_object* v_toCacheableParserContext_339_; lean_object* v_prec_340_; uint8_t v___x_341_; 
v_toCacheableParserContext_339_ = lean_ctor_get(v_c_337_, 2);
v_prec_340_ = lean_ctor_get(v_toCacheableParserContext_339_, 0);
v___x_341_ = lean_nat_dec_le(v_prec_340_, v_prec_336_);
if (v___x_341_ == 0)
{
lean_object* v___x_342_; lean_object* v___x_343_; uint8_t v___x_344_; lean_object* v___x_345_; 
v___x_342_ = ((lean_object*)(l_Lean_Parser_checkPrecFn___closed__0));
v___x_343_ = lean_box(0);
v___x_344_ = 1;
v___x_345_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_338_, v___x_342_, v___x_343_, v___x_344_);
return v___x_345_;
}
else
{
return v_s_338_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkPrecFn___boxed(lean_object* v_prec_346_, lean_object* v_c_347_, lean_object* v_s_348_){
_start:
{
lean_object* v_res_349_; 
v_res_349_ = l_Lean_Parser_checkPrecFn(v_prec_346_, v_c_347_, v_s_348_);
lean_dec_ref(v_c_347_);
lean_dec(v_prec_346_);
return v_res_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkPrec(lean_object* v_prec_350_){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_351_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_352_ = lean_alloc_closure((void*)(l_Lean_Parser_checkPrecFn___boxed), 3, 1);
lean_closure_set(v___x_352_, 0, v_prec_350_);
v___x_353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_353_, 0, v___x_351_);
lean_ctor_set(v___x_353_, 1, v___x_352_);
return v___x_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn___redArg(lean_object* v_prec_354_, lean_object* v_s_355_){
_start:
{
lean_object* v_lhsPrec_356_; uint8_t v___x_357_; 
v_lhsPrec_356_ = lean_ctor_get(v_s_355_, 1);
v___x_357_ = lean_nat_dec_le(v_prec_354_, v_lhsPrec_356_);
if (v___x_357_ == 0)
{
lean_object* v___x_358_; lean_object* v___x_359_; uint8_t v___x_360_; lean_object* v___x_361_; 
v___x_358_ = ((lean_object*)(l_Lean_Parser_checkPrecFn___closed__0));
v___x_359_ = lean_box(0);
v___x_360_ = 1;
v___x_361_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_355_, v___x_358_, v___x_359_, v___x_360_);
return v___x_361_;
}
else
{
return v_s_355_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn___redArg___boxed(lean_object* v_prec_362_, lean_object* v_s_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_Lean_Parser_checkLhsPrecFn___redArg(v_prec_362_, v_s_363_);
lean_dec(v_prec_362_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn(lean_object* v_prec_365_, lean_object* v_x_366_, lean_object* v_s_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = l_Lean_Parser_checkLhsPrecFn___redArg(v_prec_365_, v_s_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn___boxed(lean_object* v_prec_369_, lean_object* v_x_370_, lean_object* v_s_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_Parser_checkLhsPrecFn(v_prec_369_, v_x_370_, v_s_371_);
lean_dec_ref(v_x_370_);
lean_dec(v_prec_369_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrec(lean_object* v_prec_373_){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_374_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_375_ = lean_alloc_closure((void*)(l_Lean_Parser_checkLhsPrecFn___boxed), 3, 1);
lean_closure_set(v___x_375_, 0, v_prec_373_);
v___x_376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_376_, 0, v___x_374_);
lean_ctor_set(v___x_376_, 1, v___x_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrecFn___redArg(lean_object* v_prec_377_, lean_object* v_s_378_){
_start:
{
lean_object* v_stxStack_379_; lean_object* v_pos_380_; lean_object* v_cache_381_; lean_object* v_errorMsg_382_; lean_object* v_recoveredErrors_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
v_stxStack_379_ = lean_ctor_get(v_s_378_, 0);
v_pos_380_ = lean_ctor_get(v_s_378_, 2);
v_cache_381_ = lean_ctor_get(v_s_378_, 3);
v_errorMsg_382_ = lean_ctor_get(v_s_378_, 4);
v_recoveredErrors_383_ = lean_ctor_get(v_s_378_, 5);
v___x_384_ = lean_box(0);
v___x_385_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_382_, v___x_384_);
if (v___x_385_ == 0)
{
lean_dec(v_prec_377_);
return v_s_378_;
}
else
{
lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_392_; 
lean_inc_ref(v_recoveredErrors_383_);
lean_inc(v_errorMsg_382_);
lean_inc_ref(v_cache_381_);
lean_inc(v_pos_380_);
lean_inc_ref(v_stxStack_379_);
v_isSharedCheck_392_ = !lean_is_exclusive(v_s_378_);
if (v_isSharedCheck_392_ == 0)
{
lean_object* v_unused_393_; lean_object* v_unused_394_; lean_object* v_unused_395_; lean_object* v_unused_396_; lean_object* v_unused_397_; lean_object* v_unused_398_; 
v_unused_393_ = lean_ctor_get(v_s_378_, 5);
lean_dec(v_unused_393_);
v_unused_394_ = lean_ctor_get(v_s_378_, 4);
lean_dec(v_unused_394_);
v_unused_395_ = lean_ctor_get(v_s_378_, 3);
lean_dec(v_unused_395_);
v_unused_396_ = lean_ctor_get(v_s_378_, 2);
lean_dec(v_unused_396_);
v_unused_397_ = lean_ctor_get(v_s_378_, 1);
lean_dec(v_unused_397_);
v_unused_398_ = lean_ctor_get(v_s_378_, 0);
lean_dec(v_unused_398_);
v___x_387_ = v_s_378_;
v_isShared_388_ = v_isSharedCheck_392_;
goto v_resetjp_386_;
}
else
{
lean_dec(v_s_378_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_392_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_390_; 
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 1, v_prec_377_);
v___x_390_ = v___x_387_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v_stxStack_379_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v_prec_377_);
lean_ctor_set(v_reuseFailAlloc_391_, 2, v_pos_380_);
lean_ctor_set(v_reuseFailAlloc_391_, 3, v_cache_381_);
lean_ctor_set(v_reuseFailAlloc_391_, 4, v_errorMsg_382_);
lean_ctor_set(v_reuseFailAlloc_391_, 5, v_recoveredErrors_383_);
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
}
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrecFn(lean_object* v_prec_399_, lean_object* v_x_400_, lean_object* v_s_401_){
_start:
{
lean_object* v___x_402_; 
v___x_402_ = l_Lean_Parser_setLhsPrecFn___redArg(v_prec_399_, v_s_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrecFn___boxed(lean_object* v_prec_403_, lean_object* v_x_404_, lean_object* v_s_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_Lean_Parser_setLhsPrecFn(v_prec_403_, v_x_404_, v_s_405_);
lean_dec_ref(v_x_404_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrec(lean_object* v_prec_407_){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_408_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_409_ = lean_alloc_closure((void*)(l_Lean_Parser_setLhsPrecFn___boxed), 3, 1);
lean_closure_set(v___x_409_, 0, v_prec_407_);
v___x_410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_410_, 0, v___x_408_);
lean_ctor_set(v___x_410_, 1, v___x_409_);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth_spec__0(lean_object* v_a_411_){
_start:
{
lean_object* v___x_412_; 
v___x_412_ = lean_nat_to_int(v_a_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0(lean_object* v_i_413_, lean_object* v_c_414_){
_start:
{
lean_object* v_prec_415_; lean_object* v_quotDepth_416_; uint8_t v_suppressInsideQuot_417_; lean_object* v_savedPos_x3f_418_; lean_object* v_forbiddenTks_419_; lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_429_; 
v_prec_415_ = lean_ctor_get(v_c_414_, 0);
v_quotDepth_416_ = lean_ctor_get(v_c_414_, 1);
v_suppressInsideQuot_417_ = lean_ctor_get_uint8(v_c_414_, sizeof(void*)*4);
v_savedPos_x3f_418_ = lean_ctor_get(v_c_414_, 2);
v_forbiddenTks_419_ = lean_ctor_get(v_c_414_, 3);
v_isSharedCheck_429_ = !lean_is_exclusive(v_c_414_);
if (v_isSharedCheck_429_ == 0)
{
v___x_421_ = v_c_414_;
v_isShared_422_ = v_isSharedCheck_429_;
goto v_resetjp_420_;
}
else
{
lean_inc(v_forbiddenTks_419_);
lean_inc(v_savedPos_x3f_418_);
lean_inc(v_quotDepth_416_);
lean_inc(v_prec_415_);
lean_dec(v_c_414_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_429_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_427_; 
v___x_423_ = lean_nat_to_int(v_quotDepth_416_);
v___x_424_ = lean_int_add(v___x_423_, v_i_413_);
lean_dec(v___x_423_);
v___x_425_ = l_Int_toNat(v___x_424_);
lean_dec(v___x_424_);
if (v_isShared_422_ == 0)
{
lean_ctor_set(v___x_421_, 1, v___x_425_);
v___x_427_ = v___x_421_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v_prec_415_);
lean_ctor_set(v_reuseFailAlloc_428_, 1, v___x_425_);
lean_ctor_set(v_reuseFailAlloc_428_, 2, v_savedPos_x3f_418_);
lean_ctor_set(v_reuseFailAlloc_428_, 3, v_forbiddenTks_419_);
lean_ctor_set_uint8(v_reuseFailAlloc_428_, sizeof(void*)*4, v_suppressInsideQuot_417_);
v___x_427_ = v_reuseFailAlloc_428_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
return v___x_427_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0___boxed(lean_object* v_i_430_, lean_object* v_c_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0(v_i_430_, v_c_431_);
lean_dec(v_i_430_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth(lean_object* v_i_433_, lean_object* v_p_434_){
_start:
{
lean_object* v___f_435_; lean_object* v___x_436_; 
v___f_435_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0___boxed), 2, 1);
lean_closure_set(v___f_435_, 0, v_i_433_);
v___x_436_ = l_Lean_Parser_adaptCacheableContext(v___f_435_, v_p_434_);
return v___x_436_;
}
}
static lean_object* _init_l_Lean_Parser_incQuotDepth___closed__0(void){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_437_ = lean_unsigned_to_nat(1u);
v___x_438_ = lean_nat_to_int(v___x_437_);
return v___x_438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_incQuotDepth(lean_object* v_p_439_){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_440_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___x_441_ = l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth(v___x_440_, v_p_439_);
return v___x_441_;
}
}
static lean_object* _init_l_Lean_Parser_decQuotDepth___closed__0(void){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_442_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___x_443_ = lean_int_neg(v___x_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_decQuotDepth(lean_object* v_p_444_){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = lean_obj_once(&l_Lean_Parser_decQuotDepth___closed__0, &l_Lean_Parser_decQuotDepth___closed__0_once, _init_l_Lean_Parser_decQuotDepth___closed__0);
v___x_446_ = l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth(v___x_445_, v_p_444_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_suppressInsideQuot___lam__0(lean_object* v_c_447_){
_start:
{
lean_object* v_prec_448_; lean_object* v_quotDepth_449_; lean_object* v_savedPos_x3f_450_; lean_object* v_forbiddenTks_451_; lean_object* v___x_452_; uint8_t v___x_453_; 
v_prec_448_ = lean_ctor_get(v_c_447_, 0);
v_quotDepth_449_ = lean_ctor_get(v_c_447_, 1);
v_savedPos_x3f_450_ = lean_ctor_get(v_c_447_, 2);
v_forbiddenTks_451_ = lean_ctor_get(v_c_447_, 3);
v___x_452_ = lean_unsigned_to_nat(0u);
v___x_453_ = lean_nat_dec_eq(v_quotDepth_449_, v___x_452_);
if (v___x_453_ == 0)
{
return v_c_447_;
}
else
{
lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_460_; 
lean_inc_ref(v_forbiddenTks_451_);
lean_inc(v_savedPos_x3f_450_);
lean_inc(v_quotDepth_449_);
lean_inc(v_prec_448_);
v_isSharedCheck_460_ = !lean_is_exclusive(v_c_447_);
if (v_isSharedCheck_460_ == 0)
{
lean_object* v_unused_461_; lean_object* v_unused_462_; lean_object* v_unused_463_; lean_object* v_unused_464_; 
v_unused_461_ = lean_ctor_get(v_c_447_, 3);
lean_dec(v_unused_461_);
v_unused_462_ = lean_ctor_get(v_c_447_, 2);
lean_dec(v_unused_462_);
v_unused_463_ = lean_ctor_get(v_c_447_, 1);
lean_dec(v_unused_463_);
v_unused_464_ = lean_ctor_get(v_c_447_, 0);
lean_dec(v_unused_464_);
v___x_455_ = v_c_447_;
v_isShared_456_ = v_isSharedCheck_460_;
goto v_resetjp_454_;
}
else
{
lean_dec(v_c_447_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_460_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v___x_458_; 
if (v_isShared_456_ == 0)
{
v___x_458_ = v___x_455_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_459_; 
v_reuseFailAlloc_459_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_459_, 0, v_prec_448_);
lean_ctor_set(v_reuseFailAlloc_459_, 1, v_quotDepth_449_);
lean_ctor_set(v_reuseFailAlloc_459_, 2, v_savedPos_x3f_450_);
lean_ctor_set(v_reuseFailAlloc_459_, 3, v_forbiddenTks_451_);
v___x_458_ = v_reuseFailAlloc_459_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
lean_ctor_set_uint8(v___x_458_, sizeof(void*)*4, v___x_453_);
return v___x_458_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_suppressInsideQuot(lean_object* v_a_466_){
_start:
{
lean_object* v___f_467_; lean_object* v___x_468_; 
v___f_467_ = ((lean_object*)(l_Lean_Parser_suppressInsideQuot___closed__0));
v___x_468_ = l_Lean_Parser_adaptCacheableContext(v___f_467_, v_a_466_);
return v___x_468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingNode(lean_object* v_n_469_, lean_object* v_prec_470_, lean_object* v_p_471_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
lean_inc(v_prec_470_);
v___x_472_ = l_Lean_Parser_checkPrec(v_prec_470_);
v___x_473_ = l_Lean_Parser_node(v_n_469_, v_p_471_);
v___x_474_ = l_Lean_Parser_setLhsPrec(v_prec_470_);
v___x_475_ = l_Lean_Parser_andthen(v___x_473_, v___x_474_);
v___x_476_ = l_Lean_Parser_andthen(v___x_472_, v___x_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingNodeAux(lean_object* v_n_477_, lean_object* v_p_478_){
_start:
{
lean_object* v_info_479_; lean_object* v_fn_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_489_; 
v_info_479_ = lean_ctor_get(v_p_478_, 0);
v_fn_480_ = lean_ctor_get(v_p_478_, 1);
v_isSharedCheck_489_ = !lean_is_exclusive(v_p_478_);
if (v_isSharedCheck_489_ == 0)
{
v___x_482_ = v_p_478_;
v_isShared_483_ = v_isSharedCheck_489_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_fn_480_);
lean_inc(v_info_479_);
lean_dec(v_p_478_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_489_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_487_; 
lean_inc(v_n_477_);
v___x_484_ = l_Lean_Parser_nodeInfo(v_n_477_, v_info_479_);
v___x_485_ = lean_alloc_closure((void*)(l_Lean_Parser_trailingNodeFn), 4, 2);
lean_closure_set(v___x_485_, 0, v_n_477_);
lean_closure_set(v___x_485_, 1, v_fn_480_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 1, v___x_485_);
lean_ctor_set(v___x_482_, 0, v___x_484_);
v___x_487_ = v___x_482_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v___x_484_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v___x_485_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingNode(lean_object* v_n_490_, lean_object* v_prec_491_, lean_object* v_lhsPrec_492_, lean_object* v_p_493_){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
lean_inc(v_prec_491_);
v___x_494_ = l_Lean_Parser_checkPrec(v_prec_491_);
v___x_495_ = l_Lean_Parser_checkLhsPrec(v_lhsPrec_492_);
v___x_496_ = l_Lean_Parser_trailingNodeAux(v_n_490_, v_p_493_);
v___x_497_ = l_Lean_Parser_setLhsPrec(v_prec_491_);
v___x_498_ = l_Lean_Parser_andthen(v___x_496_, v___x_497_);
v___x_499_ = l_Lean_Parser_andthen(v___x_495_, v___x_498_);
v___x_500_ = l_Lean_Parser_andthen(v___x_494_, v___x_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mergeOrElseErrors(lean_object* v_s_501_, lean_object* v_error1_502_, lean_object* v_iniPos_503_, uint8_t v_mergeErrors_504_){
_start:
{
lean_object* v_stxStack_505_; lean_object* v_lhsPrec_506_; lean_object* v_pos_507_; lean_object* v_cache_508_; lean_object* v_errorMsg_509_; lean_object* v_recoveredErrors_510_; lean_object* v___y_512_; 
v_stxStack_505_ = lean_ctor_get(v_s_501_, 0);
v_lhsPrec_506_ = lean_ctor_get(v_s_501_, 1);
v_pos_507_ = lean_ctor_get(v_s_501_, 2);
v_cache_508_ = lean_ctor_get(v_s_501_, 3);
v_errorMsg_509_ = lean_ctor_get(v_s_501_, 4);
v_recoveredErrors_510_ = lean_ctor_get(v_s_501_, 5);
if (lean_obj_tag(v_errorMsg_509_) == 1)
{
lean_object* v_val_515_; uint8_t v_decide_516_; 
v_val_515_ = lean_ctor_get(v_errorMsg_509_, 0);
v_decide_516_ = lean_nat_dec_eq(v_pos_507_, v_iniPos_503_);
if (v_decide_516_ == 0)
{
lean_dec_ref(v_error1_502_);
return v_s_501_;
}
else
{
lean_inc(v_val_515_);
lean_inc_ref(v_recoveredErrors_510_);
lean_inc_ref(v_cache_508_);
lean_inc(v_pos_507_);
lean_inc(v_lhsPrec_506_);
lean_inc_ref(v_stxStack_505_);
lean_dec_ref(v_s_501_);
if (v_mergeErrors_504_ == 0)
{
lean_dec_ref(v_error1_502_);
v___y_512_ = v_val_515_;
goto v___jp_511_;
}
else
{
lean_object* v___x_517_; 
v___x_517_ = l_Lean_Parser_Error_merge(v_error1_502_, v_val_515_);
v___y_512_ = v___x_517_;
goto v___jp_511_;
}
}
}
else
{
lean_dec_ref(v_error1_502_);
return v_s_501_;
}
v___jp_511_:
{
lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_513_, 0, v___y_512_);
v___x_514_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_514_, 0, v_stxStack_505_);
lean_ctor_set(v___x_514_, 1, v_lhsPrec_506_);
lean_ctor_set(v___x_514_, 2, v_pos_507_);
lean_ctor_set(v___x_514_, 3, v_cache_508_);
lean_ctor_set(v___x_514_, 4, v___x_513_);
lean_ctor_set(v___x_514_, 5, v_recoveredErrors_510_);
return v___x_514_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mergeOrElseErrors___boxed(lean_object* v_s_518_, lean_object* v_error1_519_, lean_object* v_iniPos_520_, lean_object* v_mergeErrors_521_){
_start:
{
uint8_t v_mergeErrors_boxed_522_; lean_object* v_res_523_; 
v_mergeErrors_boxed_522_ = lean_unbox(v_mergeErrors_521_);
v_res_523_ = l_Lean_Parser_mergeOrElseErrors(v_s_518_, v_error1_519_, v_iniPos_520_, v_mergeErrors_boxed_522_);
lean_dec(v_iniPos_520_);
return v_res_523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorIdx___impl(uint8_t v_x_524_){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = lean_box(v_x_524_);
v___x_526_ = lean_obj_tag_nat(v___x_525_);
lean_dec(v___x_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorIdx___impl___boxed(lean_object* v_x_527_){
_start:
{
uint8_t v_x_4__boxed_528_; lean_object* v_res_529_; 
v_x_4__boxed_528_ = lean_unbox(v_x_527_);
v_res_529_ = l_Lean_Parser_OrElseOnAntiquotBehavior_ctorIdx___impl(v_x_4__boxed_528_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg(lean_object* v_k_530_){
_start:
{
lean_inc(v_k_530_);
return v_k_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg___boxed(lean_object* v_k_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg(v_k_531_);
lean_dec(v_k_531_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim(lean_object* v_motive_533_, lean_object* v_ctorIdx_534_, uint8_t v_t_535_, lean_object* v_h_536_, lean_object* v_k_537_){
_start:
{
lean_inc(v_k_537_);
return v_k_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___boxed(lean_object* v_motive_538_, lean_object* v_ctorIdx_539_, lean_object* v_t_540_, lean_object* v_h_541_, lean_object* v_k_542_){
_start:
{
uint8_t v_t_boxed_543_; lean_object* v_res_544_; 
v_t_boxed_543_ = lean_unbox(v_t_540_);
v_res_544_ = l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim(v_motive_538_, v_ctorIdx_539_, v_t_boxed_543_, v_h_541_, v_k_542_);
lean_dec(v_k_542_);
lean_dec(v_ctorIdx_539_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg(lean_object* v_acceptLhs_545_){
_start:
{
lean_inc(v_acceptLhs_545_);
return v_acceptLhs_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg___boxed(lean_object* v_acceptLhs_546_){
_start:
{
lean_object* v_res_547_; 
v_res_547_ = l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg(v_acceptLhs_546_);
lean_dec(v_acceptLhs_546_);
return v_res_547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim(lean_object* v_motive_548_, uint8_t v_t_549_, lean_object* v_h_550_, lean_object* v_acceptLhs_551_){
_start:
{
lean_inc(v_acceptLhs_551_);
return v_acceptLhs_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___boxed(lean_object* v_motive_552_, lean_object* v_t_553_, lean_object* v_h_554_, lean_object* v_acceptLhs_555_){
_start:
{
uint8_t v_t_boxed_556_; lean_object* v_res_557_; 
v_t_boxed_556_ = lean_unbox(v_t_553_);
v_res_557_ = l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim(v_motive_552_, v_t_boxed_556_, v_h_554_, v_acceptLhs_555_);
lean_dec(v_acceptLhs_555_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg(lean_object* v_takeLongest_558_){
_start:
{
lean_inc(v_takeLongest_558_);
return v_takeLongest_558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg___boxed(lean_object* v_takeLongest_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg(v_takeLongest_559_);
lean_dec(v_takeLongest_559_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim(lean_object* v_motive_561_, uint8_t v_t_562_, lean_object* v_h_563_, lean_object* v_takeLongest_564_){
_start:
{
lean_inc(v_takeLongest_564_);
return v_takeLongest_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___boxed(lean_object* v_motive_565_, lean_object* v_t_566_, lean_object* v_h_567_, lean_object* v_takeLongest_568_){
_start:
{
uint8_t v_t_boxed_569_; lean_object* v_res_570_; 
v_t_boxed_569_ = lean_unbox(v_t_566_);
v_res_570_ = l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim(v_motive_565_, v_t_boxed_569_, v_h_567_, v_takeLongest_568_);
lean_dec(v_takeLongest_568_);
return v_res_570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg(lean_object* v_merge_571_){
_start:
{
lean_inc(v_merge_571_);
return v_merge_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg___boxed(lean_object* v_merge_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg(v_merge_572_);
lean_dec(v_merge_572_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim(lean_object* v_motive_574_, uint8_t v_t_575_, lean_object* v_h_576_, lean_object* v_merge_577_){
_start:
{
lean_inc(v_merge_577_);
return v_merge_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___boxed(lean_object* v_motive_578_, lean_object* v_t_579_, lean_object* v_h_580_, lean_object* v_merge_581_){
_start:
{
uint8_t v_t_boxed_582_; lean_object* v_res_583_; 
v_t_boxed_582_ = lean_unbox(v_t_579_);
v_res_583_ = l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim(v_motive_578_, v_t_boxed_582_, v_h_580_, v_merge_581_);
lean_dec(v_merge_581_);
return v_res_583_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(uint8_t v_x_584_, uint8_t v_y_585_){
_start:
{
lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; uint8_t v___x_590_; 
v___x_586_ = lean_box(v_x_584_);
v___x_587_ = lean_obj_tag_nat(v___x_586_);
lean_dec(v___x_586_);
v___x_588_ = lean_box(v_y_585_);
v___x_589_ = lean_obj_tag_nat(v___x_588_);
lean_dec(v___x_588_);
v___x_590_ = lean_nat_dec_eq(v___x_587_, v___x_589_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq___boxed(lean_object* v_x_591_, lean_object* v_y_592_){
_start:
{
uint8_t v_x_24__boxed_593_; uint8_t v_y_25__boxed_594_; uint8_t v_res_595_; lean_object* v_r_596_; 
v_x_24__boxed_593_ = lean_unbox(v_x_591_);
v_y_25__boxed_594_ = lean_unbox(v_y_592_);
v_res_595_ = l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(v_x_24__boxed_593_, v_y_25__boxed_594_);
v_r_596_ = lean_box(v_res_595_);
return v_r_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFnCore___lam__0(lean_object* v_stx_602_, lean_object* v_s_603_){
_start:
{
lean_object* v___x_604_; uint8_t v___x_605_; 
v___x_604_ = ((lean_object*)(l_Lean_Parser_orelseFnCore___lam__0___closed__1));
lean_inc(v_stx_602_);
v___x_605_ = l_Lean_Syntax_isOfKind(v_stx_602_, v___x_604_);
if (v___x_605_ == 0)
{
lean_object* v___x_606_; 
v___x_606_ = l_Lean_Parser_ParserState_pushSyntax(v_s_603_, v_stx_602_);
return v___x_606_;
}
else
{
lean_object* v_stxStack_607_; lean_object* v_lhsPrec_608_; lean_object* v_pos_609_; lean_object* v_cache_610_; lean_object* v_errorMsg_611_; lean_object* v_recoveredErrors_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_630_; 
v_stxStack_607_ = lean_ctor_get(v_s_603_, 0);
v_lhsPrec_608_ = lean_ctor_get(v_s_603_, 1);
v_pos_609_ = lean_ctor_get(v_s_603_, 2);
v_cache_610_ = lean_ctor_get(v_s_603_, 3);
v_errorMsg_611_ = lean_ctor_get(v_s_603_, 4);
v_recoveredErrors_612_ = lean_ctor_get(v_s_603_, 5);
v_isSharedCheck_630_ = !lean_is_exclusive(v_s_603_);
if (v_isSharedCheck_630_ == 0)
{
v___x_614_ = v_s_603_;
v_isShared_615_ = v_isSharedCheck_630_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_recoveredErrors_612_);
lean_inc(v_errorMsg_611_);
lean_inc(v_cache_610_);
lean_inc(v_pos_609_);
lean_inc(v_lhsPrec_608_);
lean_inc(v_stxStack_607_);
lean_dec(v_s_603_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_630_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v_raw_616_; lean_object* v_drop_617_; lean_object* v___x_619_; uint8_t v_isShared_620_; uint8_t v_isSharedCheck_629_; 
v_raw_616_ = lean_ctor_get(v_stxStack_607_, 0);
v_drop_617_ = lean_ctor_get(v_stxStack_607_, 1);
v_isSharedCheck_629_ = !lean_is_exclusive(v_stxStack_607_);
if (v_isSharedCheck_629_ == 0)
{
v___x_619_ = v_stxStack_607_;
v_isShared_620_ = v_isSharedCheck_629_;
goto v_resetjp_618_;
}
else
{
lean_inc(v_drop_617_);
lean_inc(v_raw_616_);
lean_dec(v_stxStack_607_);
v___x_619_ = lean_box(0);
v_isShared_620_ = v_isSharedCheck_629_;
goto v_resetjp_618_;
}
v_resetjp_618_:
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_624_; 
v___x_621_ = l_Lean_Syntax_getArgs(v_stx_602_);
lean_dec(v_stx_602_);
v___x_622_ = l_Array_append___redArg(v_raw_616_, v___x_621_);
lean_dec_ref(v___x_621_);
if (v_isShared_620_ == 0)
{
lean_ctor_set(v___x_619_, 0, v___x_622_);
v___x_624_ = v___x_619_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v___x_622_);
lean_ctor_set(v_reuseFailAlloc_628_, 1, v_drop_617_);
v___x_624_ = v_reuseFailAlloc_628_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
lean_object* v___x_626_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 0, v___x_624_);
v___x_626_ = v___x_614_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_627_, 1, v_lhsPrec_608_);
lean_ctor_set(v_reuseFailAlloc_627_, 2, v_pos_609_);
lean_ctor_set(v_reuseFailAlloc_627_, 3, v_cache_610_);
lean_ctor_set(v_reuseFailAlloc_627_, 4, v_errorMsg_611_);
lean_ctor_set(v_reuseFailAlloc_627_, 5, v_recoveredErrors_612_);
v___x_626_ = v_reuseFailAlloc_627_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
return v___x_626_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFnCore(lean_object* v_p_631_, lean_object* v_q_632_, uint8_t v_antiquotBehavior_633_, lean_object* v_c_634_, lean_object* v_s_635_){
_start:
{
lean_object* v_pos_636_; lean_object* v_iniSz_637_; lean_object* v_s_638_; lean_object* v_errorMsg_639_; 
v_pos_636_ = lean_ctor_get(v_s_635_, 2);
lean_inc(v_pos_636_);
v_iniSz_637_ = l_Lean_Parser_ParserState_stackSize(v_s_635_);
lean_inc_ref(v_c_634_);
v_s_638_ = lean_apply_2(v_p_631_, v_c_634_, v_s_635_);
v_errorMsg_639_ = lean_ctor_get(v_s_638_, 4);
lean_inc(v_errorMsg_639_);
if (!lean_is_scalar(v_errorMsg_639_))
{
lean_object* v_pos_674_; lean_object* v_val_675_; uint8_t v_decide_676_; 
v_pos_674_ = lean_ctor_get(v_s_638_, 2);
lean_inc(v_pos_674_);
v_val_675_ = lean_ctor_get(v_errorMsg_639_, 0);
lean_inc(v_val_675_);
lean_dec_ref_known(v_errorMsg_639_, 1);
v_decide_676_ = lean_nat_dec_eq(v_pos_674_, v_pos_636_);
lean_dec(v_pos_674_);
if (v_decide_676_ == 0)
{
lean_dec(v_val_675_);
lean_dec(v_iniSz_637_);
lean_dec(v_pos_636_);
lean_dec_ref(v_c_634_);
lean_dec_ref(v_q_632_);
return v_s_638_;
}
else
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
lean_inc(v_pos_636_);
v___x_677_ = l_Lean_Parser_ParserState_restore(v_s_638_, v_iniSz_637_, v_pos_636_);
lean_dec(v_iniSz_637_);
v___x_678_ = lean_apply_2(v_q_632_, v_c_634_, v___x_677_);
v___x_679_ = l_Lean_Parser_mergeOrElseErrors(v___x_678_, v_val_675_, v_pos_636_, v_decide_676_);
lean_dec(v_pos_636_);
return v___x_679_;
}
}
else
{
lean_object* v_stxStack_640_; lean_object* v_pos_641_; uint8_t v___x_642_; uint8_t v___x_643_; 
v_stxStack_640_ = lean_ctor_get(v_s_638_, 0);
lean_inc_ref(v_stxStack_640_);
v_pos_641_ = lean_ctor_get(v_s_638_, 2);
lean_inc(v_pos_641_);
v___x_642_ = 0;
v___x_643_ = l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(v_antiquotBehavior_633_, v___x_642_);
if (v___x_643_ == 0)
{
lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; uint8_t v___x_647_; 
v___x_644_ = l_Lean_Parser_ParserState_stackSize(v_s_638_);
v___x_645_ = lean_unsigned_to_nat(1u);
v___x_646_ = lean_nat_add(v_iniSz_637_, v___x_645_);
v___x_647_ = lean_nat_dec_eq(v___x_644_, v___x_646_);
lean_dec(v___x_644_);
if (v___x_647_ == 0)
{
lean_dec(v___x_646_);
lean_dec(v_pos_641_);
lean_dec_ref(v_stxStack_640_);
lean_dec(v_iniSz_637_);
lean_dec(v_pos_636_);
lean_dec_ref(v_c_634_);
lean_dec_ref(v_q_632_);
return v_s_638_;
}
else
{
lean_object* v_pBack_648_; uint8_t v___x_649_; 
v_pBack_648_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_640_);
lean_dec_ref(v_stxStack_640_);
lean_inc(v_pBack_648_);
v___x_649_ = l_Lean_Syntax_isAntiquots(v_pBack_648_);
if (v___x_649_ == 0)
{
lean_dec(v_pBack_648_);
lean_dec(v___x_646_);
lean_dec(v_pos_641_);
lean_dec(v_iniSz_637_);
lean_dec(v_pos_636_);
lean_dec_ref(v_c_634_);
lean_dec_ref(v_q_632_);
return v_s_638_;
}
else
{
lean_object* v_s_650_; lean_object* v_s_651_; lean_object* v_stxStack_655_; lean_object* v_pos_656_; lean_object* v_errorMsg_657_; uint8_t v___x_658_; 
v_s_650_ = l_Lean_Parser_ParserState_restore(v_s_638_, v_iniSz_637_, v_pos_636_);
v_s_651_ = lean_apply_2(v_q_632_, v_c_634_, v_s_650_);
v_stxStack_655_ = lean_ctor_get(v_s_651_, 0);
lean_inc_ref(v_stxStack_655_);
v_pos_656_ = lean_ctor_get(v_s_651_, 2);
lean_inc(v_pos_656_);
v_errorMsg_657_ = lean_ctor_get(v_s_651_, 4);
lean_inc(v_errorMsg_657_);
v___x_658_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_657_, v_errorMsg_639_);
lean_dec(v_errorMsg_657_);
if (v___x_658_ == 0)
{
lean_object* v___x_659_; lean_object* v___x_660_; 
lean_dec(v_pos_656_);
lean_dec_ref(v_stxStack_655_);
lean_dec(v___x_646_);
v___x_659_ = l_Lean_Parser_ParserState_restore(v_s_651_, v_iniSz_637_, v_pos_641_);
lean_dec(v_iniSz_637_);
v___x_660_ = l_Lean_Parser_ParserState_pushSyntax(v___x_659_, v_pBack_648_);
return v___x_660_;
}
else
{
uint8_t v___x_661_; 
v___x_661_ = lean_nat_dec_lt(v_pos_641_, v_pos_656_);
if (v___x_661_ == 0)
{
uint8_t v___x_662_; 
v___x_662_ = lean_nat_dec_lt(v_pos_656_, v_pos_641_);
lean_dec(v_pos_656_);
if (v___x_662_ == 0)
{
uint8_t v___x_663_; uint8_t v___x_664_; 
v___x_663_ = 2;
v___x_664_ = l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(v_antiquotBehavior_633_, v___x_663_);
if (v___x_664_ == 0)
{
lean_dec_ref(v_stxStack_655_);
lean_dec(v___x_646_);
goto v___jp_652_;
}
else
{
lean_object* v___x_665_; uint8_t v___x_666_; 
v___x_665_ = l_Lean_Parser_ParserState_stackSize(v_s_651_);
v___x_666_ = lean_nat_dec_eq(v___x_665_, v___x_646_);
lean_dec(v___x_646_);
lean_dec(v___x_665_);
if (v___x_666_ == 0)
{
lean_dec_ref(v_stxStack_655_);
goto v___jp_652_;
}
else
{
lean_object* v___x_667_; uint8_t v___x_668_; 
v___x_667_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_655_);
lean_dec_ref(v_stxStack_655_);
lean_inc(v___x_667_);
v___x_668_ = l_Lean_Syntax_isAntiquots(v___x_667_);
if (v___x_668_ == 0)
{
lean_dec(v___x_667_);
goto v___jp_652_;
}
else
{
lean_object* v_s_669_; lean_object* v_s_670_; lean_object* v_s_671_; lean_object* v___x_672_; lean_object* v___x_673_; 
lean_dec(v_pos_641_);
v_s_669_ = l_Lean_Parser_ParserState_popSyntax(v_s_651_);
v_s_670_ = l_Lean_Parser_orelseFnCore___lam__0(v_pBack_648_, v_s_669_);
v_s_671_ = l_Lean_Parser_orelseFnCore___lam__0(v___x_667_, v_s_670_);
v___x_672_ = ((lean_object*)(l_Lean_Parser_orelseFnCore___lam__0___closed__1));
v___x_673_ = l_Lean_Parser_ParserState_mkNode(v_s_671_, v___x_672_, v_iniSz_637_);
lean_dec(v_iniSz_637_);
return v___x_673_;
}
}
}
}
else
{
lean_dec_ref(v_stxStack_655_);
lean_dec(v___x_646_);
goto v___jp_652_;
}
}
else
{
lean_dec(v_pos_656_);
lean_dec_ref(v_stxStack_655_);
lean_dec(v_pBack_648_);
lean_dec(v___x_646_);
lean_dec(v_pos_641_);
lean_dec(v_iniSz_637_);
return v_s_651_;
}
}
v___jp_652_:
{
lean_object* v___x_653_; lean_object* v___x_654_; 
v___x_653_ = l_Lean_Parser_ParserState_restore(v_s_651_, v_iniSz_637_, v_pos_641_);
lean_dec(v_iniSz_637_);
v___x_654_ = l_Lean_Parser_ParserState_pushSyntax(v___x_653_, v_pBack_648_);
return v___x_654_;
}
}
}
}
else
{
lean_dec(v_pos_641_);
lean_dec_ref(v_stxStack_640_);
lean_dec(v_iniSz_637_);
lean_dec(v_pos_636_);
lean_dec_ref(v_c_634_);
lean_dec_ref(v_q_632_);
return v_s_638_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFnCore___boxed(lean_object* v_p_680_, lean_object* v_q_681_, lean_object* v_antiquotBehavior_682_, lean_object* v_c_683_, lean_object* v_s_684_){
_start:
{
uint8_t v_antiquotBehavior_boxed_685_; lean_object* v_res_686_; 
v_antiquotBehavior_boxed_685_ = lean_unbox(v_antiquotBehavior_682_);
v_res_686_ = l_Lean_Parser_orelseFnCore(v_p_680_, v_q_681_, v_antiquotBehavior_boxed_685_, v_c_683_, v_s_684_);
return v_res_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFn(lean_object* v_p_687_, lean_object* v_q_688_, lean_object* v_a_689_, lean_object* v_a_690_){
_start:
{
uint8_t v___x_691_; lean_object* v___x_692_; 
v___x_691_ = 2;
v___x_692_ = l_Lean_Parser_orelseFnCore(v_p_687_, v_q_688_, v___x_691_, v_a_689_, v_a_690_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseInfo(lean_object* v_p_693_, lean_object* v_q_694_){
_start:
{
lean_object* v_collectTokens_695_; lean_object* v_collectKinds_696_; lean_object* v_firstTokens_697_; lean_object* v_collectTokens_698_; lean_object* v_collectKinds_699_; lean_object* v_firstTokens_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_710_; 
v_collectTokens_695_ = lean_ctor_get(v_p_693_, 0);
lean_inc_ref(v_collectTokens_695_);
v_collectKinds_696_ = lean_ctor_get(v_p_693_, 1);
lean_inc_ref(v_collectKinds_696_);
v_firstTokens_697_ = lean_ctor_get(v_p_693_, 2);
lean_inc(v_firstTokens_697_);
lean_dec_ref(v_p_693_);
v_collectTokens_698_ = lean_ctor_get(v_q_694_, 0);
v_collectKinds_699_ = lean_ctor_get(v_q_694_, 1);
v_firstTokens_700_ = lean_ctor_get(v_q_694_, 2);
v_isSharedCheck_710_ = !lean_is_exclusive(v_q_694_);
if (v_isSharedCheck_710_ == 0)
{
v___x_702_ = v_q_694_;
v_isShared_703_ = v_isSharedCheck_710_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_firstTokens_700_);
lean_inc(v_collectKinds_699_);
lean_inc(v_collectTokens_698_);
lean_dec(v_q_694_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_710_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___f_704_; lean_object* v___f_705_; lean_object* v___x_706_; lean_object* v___x_708_; 
v___f_704_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__0), 3, 2);
lean_closure_set(v___f_704_, 0, v_collectKinds_699_);
lean_closure_set(v___f_704_, 1, v_collectKinds_696_);
v___f_705_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__1), 3, 2);
lean_closure_set(v___f_705_, 0, v_collectTokens_698_);
lean_closure_set(v___f_705_, 1, v_collectTokens_695_);
v___x_706_ = l_Lean_Parser_FirstTokens_merge(v_firstTokens_697_, v_firstTokens_700_);
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 2, v___x_706_);
lean_ctor_set(v___x_702_, 1, v___f_704_);
lean_ctor_set(v___x_702_, 0, v___f_705_);
v___x_708_ = v___x_702_;
goto v_reusejp_707_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v___f_705_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v___f_704_);
lean_ctor_set(v_reuseFailAlloc_709_, 2, v___x_706_);
v___x_708_ = v_reuseFailAlloc_709_;
goto v_reusejp_707_;
}
v_reusejp_707_:
{
return v___x_708_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instOrElseParserFn___lam__0(lean_object* v_p1_711_, lean_object* v_p2_712_, lean_object* v___y_713_, lean_object* v___y_714_){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; 
v___x_715_ = lean_box(0);
v___x_716_ = lean_apply_1(v_p2_712_, v___x_715_);
v___x_717_ = l_Lean_Parser_orelseFn(v_p1_711_, v___x_716_, v___y_713_, v___y_714_);
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelse(lean_object* v_p_720_, lean_object* v_q_721_){
_start:
{
lean_object* v_info_722_; lean_object* v_fn_723_; lean_object* v_info_724_; lean_object* v_fn_725_; lean_object* v___x_727_; uint8_t v_isShared_728_; uint8_t v_isSharedCheck_734_; 
v_info_722_ = lean_ctor_get(v_p_720_, 0);
lean_inc_ref(v_info_722_);
v_fn_723_ = lean_ctor_get(v_p_720_, 1);
lean_inc_ref(v_fn_723_);
lean_dec_ref(v_p_720_);
v_info_724_ = lean_ctor_get(v_q_721_, 0);
v_fn_725_ = lean_ctor_get(v_q_721_, 1);
v_isSharedCheck_734_ = !lean_is_exclusive(v_q_721_);
if (v_isSharedCheck_734_ == 0)
{
v___x_727_ = v_q_721_;
v_isShared_728_ = v_isSharedCheck_734_;
goto v_resetjp_726_;
}
else
{
lean_inc(v_fn_725_);
lean_inc(v_info_724_);
lean_dec(v_q_721_);
v___x_727_ = lean_box(0);
v_isShared_728_ = v_isSharedCheck_734_;
goto v_resetjp_726_;
}
v_resetjp_726_:
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_732_; 
v___x_729_ = l_Lean_Parser_orelseInfo(v_info_722_, v_info_724_);
v___x_730_ = lean_alloc_closure((void*)(l_Lean_Parser_orelseFn), 4, 2);
lean_closure_set(v___x_730_, 0, v_fn_723_);
lean_closure_set(v___x_730_, 1, v_fn_725_);
if (v_isShared_728_ == 0)
{
lean_ctor_set(v___x_727_, 1, v___x_730_);
lean_ctor_set(v___x_727_, 0, v___x_729_);
v___x_732_ = v___x_727_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v___x_729_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v___x_730_);
v___x_732_ = v_reuseFailAlloc_733_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
return v___x_732_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1(){
_start:
{
lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_742_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__1));
v___x_743_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_742_, v___x_743_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___boxed(lean_object* v_a_746_){
_start:
{
lean_object* v_res_747_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1();
v_res_747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_747_, 0, _res.v0);
}
return v_res_747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instOrElseParser___lam__0(lean_object* v_a_748_, lean_object* v_b_749_){
_start:
{
lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; 
v___x_750_ = lean_box(0);
v___x_751_ = lean_apply_1(v_b_749_, v___x_750_);
v___x_752_ = l_Lean_Parser_orelse(v_a_748_, v___x_751_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_noFirstTokenInfo(lean_object* v_info_755_){
_start:
{
lean_object* v_collectTokens_756_; lean_object* v_collectKinds_757_; lean_object* v___x_759_; uint8_t v_isShared_760_; uint8_t v_isSharedCheck_765_; 
v_collectTokens_756_ = lean_ctor_get(v_info_755_, 0);
v_collectKinds_757_ = lean_ctor_get(v_info_755_, 1);
v_isSharedCheck_765_ = !lean_is_exclusive(v_info_755_);
if (v_isSharedCheck_765_ == 0)
{
lean_object* v_unused_766_; 
v_unused_766_ = lean_ctor_get(v_info_755_, 2);
lean_dec(v_unused_766_);
v___x_759_ = v_info_755_;
v_isShared_760_ = v_isSharedCheck_765_;
goto v_resetjp_758_;
}
else
{
lean_inc(v_collectKinds_757_);
lean_inc(v_collectTokens_756_);
lean_dec(v_info_755_);
v___x_759_ = lean_box(0);
v_isShared_760_ = v_isSharedCheck_765_;
goto v_resetjp_758_;
}
v_resetjp_758_:
{
lean_object* v___x_761_; lean_object* v___x_763_; 
v___x_761_ = lean_box(1);
if (v_isShared_760_ == 0)
{
lean_ctor_set(v___x_759_, 2, v___x_761_);
v___x_763_ = v___x_759_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_collectTokens_756_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v_collectKinds_757_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v___x_761_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
return v___x_763_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_atomicFn(lean_object* v_p_767_, lean_object* v_c_768_, lean_object* v_s_769_){
_start:
{
lean_object* v_pos_770_; lean_object* v___x_771_; lean_object* v_errorMsg_772_; 
v_pos_770_ = lean_ctor_get(v_s_769_, 2);
lean_inc(v_pos_770_);
v___x_771_ = lean_apply_2(v_p_767_, v_c_768_, v_s_769_);
v_errorMsg_772_ = lean_ctor_get(v___x_771_, 4);
lean_inc(v_errorMsg_772_);
if (lean_obj_tag(v_errorMsg_772_) == 1)
{
lean_object* v_stxStack_773_; lean_object* v_lhsPrec_774_; lean_object* v_cache_775_; lean_object* v_recoveredErrors_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_783_; 
v_stxStack_773_ = lean_ctor_get(v___x_771_, 0);
v_lhsPrec_774_ = lean_ctor_get(v___x_771_, 1);
v_cache_775_ = lean_ctor_get(v___x_771_, 3);
v_recoveredErrors_776_ = lean_ctor_get(v___x_771_, 5);
v_isSharedCheck_783_ = !lean_is_exclusive(v___x_771_);
if (v_isSharedCheck_783_ == 0)
{
lean_object* v_unused_784_; lean_object* v_unused_785_; 
v_unused_784_ = lean_ctor_get(v___x_771_, 4);
lean_dec(v_unused_784_);
v_unused_785_ = lean_ctor_get(v___x_771_, 2);
lean_dec(v_unused_785_);
v___x_778_ = v___x_771_;
v_isShared_779_ = v_isSharedCheck_783_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_recoveredErrors_776_);
lean_inc(v_cache_775_);
lean_inc(v_lhsPrec_774_);
lean_inc(v_stxStack_773_);
lean_dec(v___x_771_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_783_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v___x_781_; 
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 2, v_pos_770_);
v___x_781_ = v___x_778_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v_stxStack_773_);
lean_ctor_set(v_reuseFailAlloc_782_, 1, v_lhsPrec_774_);
lean_ctor_set(v_reuseFailAlloc_782_, 2, v_pos_770_);
lean_ctor_set(v_reuseFailAlloc_782_, 3, v_cache_775_);
lean_ctor_set(v_reuseFailAlloc_782_, 4, v_errorMsg_772_);
lean_ctor_set(v_reuseFailAlloc_782_, 5, v_recoveredErrors_776_);
v___x_781_ = v_reuseFailAlloc_782_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
return v___x_781_;
}
}
}
else
{
lean_dec(v_errorMsg_772_);
lean_dec(v_pos_770_);
return v___x_771_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_atomic(lean_object* v_p_786_){
_start:
{
lean_object* v_info_787_; lean_object* v_fn_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_796_; 
v_info_787_ = lean_ctor_get(v_p_786_, 0);
v_fn_788_ = lean_ctor_get(v_p_786_, 1);
v_isSharedCheck_796_ = !lean_is_exclusive(v_p_786_);
if (v_isSharedCheck_796_ == 0)
{
v___x_790_ = v_p_786_;
v_isShared_791_ = v_isSharedCheck_796_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_fn_788_);
lean_inc(v_info_787_);
lean_dec(v_p_786_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_796_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_792_; lean_object* v___x_794_; 
v___x_792_ = lean_alloc_closure((void*)(l_Lean_Parser_atomicFn), 3, 1);
lean_closure_set(v___x_792_, 0, v_fn_788_);
if (v_isShared_791_ == 0)
{
lean_ctor_set(v___x_790_, 1, v___x_792_);
v___x_794_ = v___x_790_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v_info_787_);
lean_ctor_set(v_reuseFailAlloc_795_, 1, v___x_792_);
v___x_794_ = v_reuseFailAlloc_795_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
return v___x_794_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1(){
_start:
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__1));
v___x_805_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_804_, v___x_805_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___boxed(lean_object* v_a_808_){
_start:
{
lean_object* v_res_809_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1();
v_res_809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_809_, 0, _res.v0);
}
return v_res_809_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqRecoveryContext_beq(lean_object* v_x_810_, lean_object* v_x_811_){
_start:
{
lean_object* v_initialPos_812_; lean_object* v_initialSize_813_; lean_object* v_initialPos_814_; lean_object* v_initialSize_815_; uint8_t v_decide_816_; 
v_initialPos_812_ = lean_ctor_get(v_x_810_, 0);
v_initialSize_813_ = lean_ctor_get(v_x_810_, 1);
v_initialPos_814_ = lean_ctor_get(v_x_811_, 0);
v_initialSize_815_ = lean_ctor_get(v_x_811_, 1);
v_decide_816_ = lean_nat_dec_eq(v_initialPos_812_, v_initialPos_814_);
if (v_decide_816_ == 0)
{
return v_decide_816_;
}
else
{
uint8_t v___x_817_; 
v___x_817_ = lean_nat_dec_eq(v_initialSize_813_, v_initialSize_815_);
return v___x_817_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqRecoveryContext_beq___boxed(lean_object* v_x_818_, lean_object* v_x_819_){
_start:
{
uint8_t v_res_820_; lean_object* v_r_821_; 
v_res_820_ = l_Lean_Parser_instBEqRecoveryContext_beq(v_x_818_, v_x_819_);
lean_dec_ref(v_x_819_);
lean_dec_ref(v_x_818_);
v_r_821_ = lean_box(v_res_820_);
return v_r_821_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instDecidableEqRecoveryContext_decEq(lean_object* v_x_824_, lean_object* v_x_825_){
_start:
{
lean_object* v_initialPos_826_; lean_object* v_initialSize_827_; lean_object* v_initialPos_828_; lean_object* v_initialSize_829_; uint8_t v_decide_830_; 
v_initialPos_826_ = lean_ctor_get(v_x_824_, 0);
v_initialSize_827_ = lean_ctor_get(v_x_824_, 1);
v_initialPos_828_ = lean_ctor_get(v_x_825_, 0);
v_initialSize_829_ = lean_ctor_get(v_x_825_, 1);
v_decide_830_ = lean_nat_dec_eq(v_initialPos_826_, v_initialPos_828_);
if (v_decide_830_ == 0)
{
return v_decide_830_;
}
else
{
uint8_t v___x_831_; 
v___x_831_ = lean_nat_dec_eq(v_initialSize_827_, v_initialSize_829_);
return v___x_831_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instDecidableEqRecoveryContext_decEq___boxed(lean_object* v_x_832_, lean_object* v_x_833_){
_start:
{
uint8_t v_res_834_; lean_object* v_r_835_; 
v_res_834_ = l_Lean_Parser_instDecidableEqRecoveryContext_decEq(v_x_832_, v_x_833_);
lean_dec_ref(v_x_833_);
lean_dec_ref(v_x_832_);
v_r_835_ = lean_box(v_res_834_);
return v_r_835_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instDecidableEqRecoveryContext(lean_object* v_x_836_, lean_object* v_x_837_){
_start:
{
uint8_t v___x_838_; 
v___x_838_ = l_Lean_Parser_instDecidableEqRecoveryContext_decEq(v_x_836_, v_x_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instDecidableEqRecoveryContext___boxed(lean_object* v_x_839_, lean_object* v_x_840_){
_start:
{
uint8_t v_res_841_; lean_object* v_r_842_; 
v_res_841_ = l_Lean_Parser_instDecidableEqRecoveryContext(v_x_839_, v_x_840_);
lean_dec_ref(v_x_840_);
lean_dec_ref(v_x_839_);
v_r_842_ = lean_box(v_res_841_);
return v_r_842_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_856_ = lean_unsigned_to_nat(14u);
v___x_857_ = lean_nat_to_int(v___x_856_);
return v___x_857_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_870_; lean_object* v___x_871_; 
v___x_870_ = lean_unsigned_to_nat(15u);
v___x_871_ = lean_nat_to_int(v___x_870_);
return v___x_871_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_872_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__0));
v___x_873_ = lean_string_length(v___x_872_);
return v___x_873_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_874_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17);
v___x_875_ = lean_nat_to_int(v___x_874_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg(lean_object* v_x_878_){
_start:
{
lean_object* v_initialPos_879_; lean_object* v_initialSize_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_918_; 
v_initialPos_879_ = lean_ctor_get(v_x_878_, 0);
v_initialSize_880_ = lean_ctor_get(v_x_878_, 1);
v_isSharedCheck_918_ = !lean_is_exclusive(v_x_878_);
if (v_isSharedCheck_918_ == 0)
{
v___x_882_ = v_x_878_;
v_isShared_883_ = v_isSharedCheck_918_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_initialSize_880_);
lean_inc(v_initialPos_879_);
lean_dec(v_x_878_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_918_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_891_; 
v___x_884_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__5));
v___x_885_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__6));
v___x_886_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7);
v___x_887_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__9));
v___x_888_ = l_Nat_reprFast(v_initialPos_879_);
lean_dec(v_initialPos_879_);
v___x_889_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_889_, 0, v___x_888_);
if (v_isShared_883_ == 0)
{
lean_ctor_set_tag(v___x_882_, 5);
lean_ctor_set(v___x_882_, 1, v___x_889_);
lean_ctor_set(v___x_882_, 0, v___x_887_);
v___x_891_ = v___x_882_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v___x_887_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v___x_889_);
v___x_891_ = v_reuseFailAlloc_917_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; uint8_t v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_892_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__11));
v___x_893_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_893_, 0, v___x_891_);
lean_ctor_set(v___x_893_, 1, v___x_892_);
v___x_894_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_886_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
v___x_895_ = 0;
v___x_896_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_896_, 0, v___x_894_);
lean_ctor_set_uint8(v___x_896_, sizeof(void*)*1, v___x_895_);
v___x_897_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_885_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
v___x_898_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__13));
v___x_899_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_899_, 0, v___x_897_);
lean_ctor_set(v___x_899_, 1, v___x_898_);
v___x_900_ = lean_box(1);
v___x_901_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_901_, 0, v___x_899_);
lean_ctor_set(v___x_901_, 1, v___x_900_);
v___x_902_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__15));
v___x_903_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_903_, 0, v___x_901_);
lean_ctor_set(v___x_903_, 1, v___x_902_);
v___x_904_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_904_, 0, v___x_903_);
lean_ctor_set(v___x_904_, 1, v___x_884_);
v___x_905_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16);
v___x_906_ = l_Nat_reprFast(v_initialSize_880_);
lean_dec(v_initialSize_880_);
v___x_907_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_907_, 0, v___x_906_);
v___x_908_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_905_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
v___x_909_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_909_, 0, v___x_908_);
lean_ctor_set_uint8(v___x_909_, sizeof(void*)*1, v___x_895_);
v___x_910_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_904_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
v___x_911_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18);
v___x_912_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__19));
v___x_913_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_913_, 0, v___x_912_);
lean_ctor_set(v___x_913_, 1, v___x_910_);
v___x_914_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_913_);
lean_ctor_set(v___x_914_, 1, v___x_892_);
v___x_915_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_915_, 0, v___x_911_);
lean_ctor_set(v___x_915_, 1, v___x_914_);
v___x_916_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_916_, 0, v___x_915_);
lean_ctor_set_uint8(v___x_916_, sizeof(void*)*1, v___x_895_);
return v___x_916_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr(lean_object* v_x_919_, lean_object* v_prec_920_){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = l_Lean_Parser_instReprRecoveryContext_repr___redArg(v_x_919_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr___boxed(lean_object* v_x_922_, lean_object* v_prec_923_){
_start:
{
lean_object* v_res_924_; 
v_res_924_ = l_Lean_Parser_instReprRecoveryContext_repr(v_x_922_, v_prec_923_);
lean_dec(v_prec_923_);
return v_res_924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recoverFn(lean_object* v_p_927_, lean_object* v_recover_928_, lean_object* v_c_929_, lean_object* v_s_930_){
_start:
{
lean_object* v_stxStack_931_; lean_object* v_pos_932_; lean_object* v_s_933_; lean_object* v_errorMsg_934_; 
v_stxStack_931_ = lean_ctor_get(v_s_930_, 0);
lean_inc_ref(v_stxStack_931_);
v_pos_932_ = lean_ctor_get(v_s_930_, 2);
lean_inc(v_pos_932_);
lean_inc_ref(v_c_929_);
v_s_933_ = lean_apply_2(v_p_927_, v_c_929_, v_s_930_);
v_errorMsg_934_ = lean_ctor_get(v_s_933_, 4);
lean_inc(v_errorMsg_934_);
if (lean_obj_tag(v_errorMsg_934_) == 1)
{
lean_object* v_stxStack_935_; lean_object* v_lhsPrec_936_; lean_object* v_pos_937_; lean_object* v_cache_938_; lean_object* v_recoveredErrors_939_; lean_object* v_val_940_; lean_object* v_iniSz_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v_s_x27_945_; lean_object* v_stxStack_946_; lean_object* v_pos_947_; lean_object* v_errorMsg_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_959_; 
v_stxStack_935_ = lean_ctor_get(v_s_933_, 0);
lean_inc_ref(v_stxStack_935_);
v_lhsPrec_936_ = lean_ctor_get(v_s_933_, 1);
lean_inc_n(v_lhsPrec_936_, 2);
v_pos_937_ = lean_ctor_get(v_s_933_, 2);
lean_inc(v_pos_937_);
v_cache_938_ = lean_ctor_get(v_s_933_, 3);
lean_inc_ref_n(v_cache_938_, 2);
v_recoveredErrors_939_ = lean_ctor_get(v_s_933_, 5);
lean_inc_ref_n(v_recoveredErrors_939_, 2);
v_val_940_ = lean_ctor_get(v_errorMsg_934_, 0);
lean_inc(v_val_940_);
lean_dec_ref_known(v_errorMsg_934_, 1);
v_iniSz_941_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_931_);
lean_dec_ref(v_stxStack_931_);
v___x_942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_942_, 0, v_pos_932_);
lean_ctor_set(v___x_942_, 1, v_iniSz_941_);
v___x_943_ = lean_box(0);
v___x_944_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_944_, 0, v_stxStack_935_);
lean_ctor_set(v___x_944_, 1, v_lhsPrec_936_);
lean_ctor_set(v___x_944_, 2, v_pos_937_);
lean_ctor_set(v___x_944_, 3, v_cache_938_);
lean_ctor_set(v___x_944_, 4, v___x_943_);
lean_ctor_set(v___x_944_, 5, v_recoveredErrors_939_);
v_s_x27_945_ = lean_apply_3(v_recover_928_, v___x_942_, v_c_929_, v___x_944_);
v_stxStack_946_ = lean_ctor_get(v_s_x27_945_, 0);
v_pos_947_ = lean_ctor_get(v_s_x27_945_, 2);
v_errorMsg_948_ = lean_ctor_get(v_s_x27_945_, 4);
v_isSharedCheck_959_ = !lean_is_exclusive(v_s_x27_945_);
if (v_isSharedCheck_959_ == 0)
{
lean_object* v_unused_960_; lean_object* v_unused_961_; lean_object* v_unused_962_; 
v_unused_960_ = lean_ctor_get(v_s_x27_945_, 5);
lean_dec(v_unused_960_);
v_unused_961_ = lean_ctor_get(v_s_x27_945_, 3);
lean_dec(v_unused_961_);
v_unused_962_ = lean_ctor_get(v_s_x27_945_, 1);
lean_dec(v_unused_962_);
v___x_950_ = v_s_x27_945_;
v_isShared_951_ = v_isSharedCheck_959_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_errorMsg_948_);
lean_inc(v_pos_947_);
lean_inc(v_stxStack_946_);
lean_dec(v_s_x27_945_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_959_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
uint8_t v___x_952_; 
v___x_952_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_948_, v___x_943_);
lean_dec(v_errorMsg_948_);
if (v___x_952_ == 0)
{
lean_del_object(v___x_950_);
lean_dec(v_pos_947_);
lean_dec_ref(v_stxStack_946_);
lean_dec(v_val_940_);
lean_dec_ref(v_recoveredErrors_939_);
lean_dec_ref(v_cache_938_);
lean_dec(v_lhsPrec_936_);
return v_s_933_;
}
else
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_957_; 
lean_dec_ref(v_s_933_);
lean_inc_ref(v_stxStack_946_);
v___x_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_953_, 0, v_stxStack_946_);
lean_ctor_set(v___x_953_, 1, v_val_940_);
lean_inc(v_pos_947_);
v___x_954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_954_, 0, v_pos_947_);
lean_ctor_set(v___x_954_, 1, v___x_953_);
v___x_955_ = lean_array_push(v_recoveredErrors_939_, v___x_954_);
if (v_isShared_951_ == 0)
{
lean_ctor_set(v___x_950_, 5, v___x_955_);
lean_ctor_set(v___x_950_, 4, v___x_943_);
lean_ctor_set(v___x_950_, 3, v_cache_938_);
lean_ctor_set(v___x_950_, 1, v_lhsPrec_936_);
v___x_957_ = v___x_950_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_958_; 
v_reuseFailAlloc_958_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_958_, 0, v_stxStack_946_);
lean_ctor_set(v_reuseFailAlloc_958_, 1, v_lhsPrec_936_);
lean_ctor_set(v_reuseFailAlloc_958_, 2, v_pos_947_);
lean_ctor_set(v_reuseFailAlloc_958_, 3, v_cache_938_);
lean_ctor_set(v_reuseFailAlloc_958_, 4, v___x_943_);
lean_ctor_set(v_reuseFailAlloc_958_, 5, v___x_955_);
v___x_957_ = v_reuseFailAlloc_958_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
return v___x_957_;
}
}
}
}
else
{
lean_dec(v_errorMsg_934_);
lean_dec(v_pos_932_);
lean_dec_ref(v_stxStack_931_);
lean_dec_ref(v_c_929_);
lean_dec_ref(v_recover_928_);
return v_s_933_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover_x27___lam__0(lean_object* v_handler_963_, lean_object* v_s_964_, lean_object* v___y_965_, lean_object* v___y_966_){
_start:
{
lean_object* v___x_967_; lean_object* v_fn_968_; lean_object* v___x_969_; 
v___x_967_ = lean_apply_1(v_handler_963_, v_s_964_);
v_fn_968_ = lean_ctor_get(v___x_967_, 1);
lean_inc_ref(v_fn_968_);
lean_dec_ref(v___x_967_);
v___x_969_ = lean_apply_2(v_fn_968_, v___y_965_, v___y_966_);
return v___x_969_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover_x27(lean_object* v_parser_970_, lean_object* v_handler_971_){
_start:
{
lean_object* v_info_972_; lean_object* v_fn_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_982_; 
v_info_972_ = lean_ctor_get(v_parser_970_, 0);
v_fn_973_ = lean_ctor_get(v_parser_970_, 1);
v_isSharedCheck_982_ = !lean_is_exclusive(v_parser_970_);
if (v_isSharedCheck_982_ == 0)
{
v___x_975_ = v_parser_970_;
v_isShared_976_ = v_isSharedCheck_982_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_fn_973_);
lean_inc(v_info_972_);
lean_dec(v_parser_970_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_982_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___f_977_; lean_object* v___x_978_; lean_object* v___x_980_; 
v___f_977_ = lean_alloc_closure((void*)(l_Lean_Parser_recover_x27___lam__0), 4, 1);
lean_closure_set(v___f_977_, 0, v_handler_971_);
v___x_978_ = lean_alloc_closure((void*)(l_Lean_Parser_recoverFn), 4, 2);
lean_closure_set(v___x_978_, 0, v_fn_973_);
lean_closure_set(v___x_978_, 1, v___f_977_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 1, v___x_978_);
v___x_980_ = v___x_975_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v_info_972_);
lean_ctor_set(v_reuseFailAlloc_981_, 1, v___x_978_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1(){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_990_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__1));
v___x_991_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_990_, v___x_991_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___boxed(lean_object* v_a_994_){
_start:
{
lean_object* v_res_995_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1();
v_res_995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_995_, 0, _res.v0);
}
return v_res_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover___lam__0(lean_object* v_handler_996_, lean_object* v_x_997_){
_start:
{
lean_inc_ref(v_handler_996_);
return v_handler_996_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover___lam__0___boxed(lean_object* v_handler_998_, lean_object* v_x_999_){
_start:
{
lean_object* v_res_1000_; 
v_res_1000_ = l_Lean_Parser_recover___lam__0(v_handler_998_, v_x_999_);
lean_dec_ref(v_x_999_);
lean_dec_ref(v_handler_998_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover(lean_object* v_parser_1001_, lean_object* v_handler_1002_){
_start:
{
lean_object* v___f_1003_; lean_object* v___x_1004_; 
v___f_1003_ = lean_alloc_closure((void*)(l_Lean_Parser_recover___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1003_, 0, v_handler_1002_);
v___x_1004_ = l_Lean_Parser_recover_x27(v_parser_1001_, v___f_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1(){
_start:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; 
v___x_1012_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__1));
v___x_1013_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_1012_, v___x_1013_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___boxed(lean_object* v_a_1016_){
_start:
{
lean_object* v_res_1017_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1();
v_res_1017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1017_, 0, _res.v0);
}
return v_res_1017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_optionalFn(lean_object* v_p_1021_, lean_object* v_c_1022_, lean_object* v_s_1023_){
_start:
{
lean_object* v_pos_1024_; lean_object* v_iniSz_1025_; lean_object* v___y_1027_; lean_object* v_s_1030_; lean_object* v_pos_1031_; lean_object* v_errorMsg_1032_; lean_object* v___x_1033_; uint8_t v___x_1034_; 
v_pos_1024_ = lean_ctor_get(v_s_1023_, 2);
lean_inc(v_pos_1024_);
v_iniSz_1025_ = l_Lean_Parser_ParserState_stackSize(v_s_1023_);
v_s_1030_ = lean_apply_2(v_p_1021_, v_c_1022_, v_s_1023_);
v_pos_1031_ = lean_ctor_get(v_s_1030_, 2);
lean_inc(v_pos_1031_);
v_errorMsg_1032_ = lean_ctor_get(v_s_1030_, 4);
lean_inc(v_errorMsg_1032_);
v___x_1033_ = lean_box(0);
v___x_1034_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1032_, v___x_1033_);
lean_dec(v_errorMsg_1032_);
if (v___x_1034_ == 0)
{
uint8_t v_decide_1035_; 
v_decide_1035_ = lean_nat_dec_eq(v_pos_1031_, v_pos_1024_);
lean_dec(v_pos_1031_);
if (v_decide_1035_ == 0)
{
lean_dec(v_pos_1024_);
v___y_1027_ = v_s_1030_;
goto v___jp_1026_;
}
else
{
lean_object* v___x_1036_; 
v___x_1036_ = l_Lean_Parser_ParserState_restore(v_s_1030_, v_iniSz_1025_, v_pos_1024_);
v___y_1027_ = v___x_1036_;
goto v___jp_1026_;
}
}
else
{
lean_dec(v_pos_1031_);
lean_dec(v_pos_1024_);
v___y_1027_ = v_s_1030_;
goto v___jp_1026_;
}
v___jp_1026_:
{
lean_object* v___x_1028_; lean_object* v___x_1029_; 
v___x_1028_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1029_ = l_Lean_Parser_ParserState_mkNode(v___y_1027_, v___x_1028_, v_iniSz_1025_);
lean_dec(v_iniSz_1025_);
return v___x_1029_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_optionalInfo(lean_object* v_p_1037_){
_start:
{
lean_object* v_collectTokens_1038_; lean_object* v_collectKinds_1039_; lean_object* v_firstTokens_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1048_; 
v_collectTokens_1038_ = lean_ctor_get(v_p_1037_, 0);
v_collectKinds_1039_ = lean_ctor_get(v_p_1037_, 1);
v_firstTokens_1040_ = lean_ctor_get(v_p_1037_, 2);
v_isSharedCheck_1048_ = !lean_is_exclusive(v_p_1037_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1042_ = v_p_1037_;
v_isShared_1043_ = v_isSharedCheck_1048_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_firstTokens_1040_);
lean_inc(v_collectKinds_1039_);
lean_inc(v_collectTokens_1038_);
lean_dec(v_p_1037_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1048_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1044_; lean_object* v___x_1046_; 
v___x_1044_ = l_Lean_Parser_FirstTokens_toOptional(v_firstTokens_1040_);
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 2, v___x_1044_);
v___x_1046_ = v___x_1042_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v_collectTokens_1038_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v_collectKinds_1039_);
lean_ctor_set(v_reuseFailAlloc_1047_, 2, v___x_1044_);
v___x_1046_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
return v___x_1046_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_optionalNoAntiquot(lean_object* v_p_1049_){
_start:
{
lean_object* v_info_1050_; lean_object* v_fn_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1060_; 
v_info_1050_ = lean_ctor_get(v_p_1049_, 0);
v_fn_1051_ = lean_ctor_get(v_p_1049_, 1);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_p_1049_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1053_ = v_p_1049_;
v_isShared_1054_ = v_isSharedCheck_1060_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_fn_1051_);
lean_inc(v_info_1050_);
lean_dec(v_p_1049_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1060_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1058_; 
v___x_1055_ = l_Lean_Parser_optionalInfo(v_info_1050_);
v___x_1056_ = lean_alloc_closure((void*)(l_Lean_Parser_optionalFn), 3, 1);
lean_closure_set(v___x_1056_, 0, v_fn_1051_);
if (v_isShared_1054_ == 0)
{
lean_ctor_set(v___x_1053_, 1, v___x_1056_);
lean_ctor_set(v___x_1053_, 0, v___x_1055_);
v___x_1058_ = v___x_1053_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v___x_1055_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v___x_1056_);
v___x_1058_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
return v___x_1058_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_lookaheadFn(lean_object* v_p_1061_, lean_object* v_c_1062_, lean_object* v_s_1063_){
_start:
{
lean_object* v_pos_1064_; lean_object* v_iniSz_1065_; lean_object* v_s_1066_; lean_object* v_errorMsg_1067_; lean_object* v___x_1068_; uint8_t v___x_1069_; 
v_pos_1064_ = lean_ctor_get(v_s_1063_, 2);
lean_inc(v_pos_1064_);
v_iniSz_1065_ = l_Lean_Parser_ParserState_stackSize(v_s_1063_);
v_s_1066_ = lean_apply_2(v_p_1061_, v_c_1062_, v_s_1063_);
v_errorMsg_1067_ = lean_ctor_get(v_s_1066_, 4);
lean_inc(v_errorMsg_1067_);
v___x_1068_ = lean_box(0);
v___x_1069_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1067_, v___x_1068_);
lean_dec(v_errorMsg_1067_);
if (v___x_1069_ == 0)
{
lean_dec(v_iniSz_1065_);
lean_dec(v_pos_1064_);
return v_s_1066_;
}
else
{
lean_object* v___x_1070_; 
v___x_1070_ = l_Lean_Parser_ParserState_restore(v_s_1066_, v_iniSz_1065_, v_pos_1064_);
lean_dec(v_iniSz_1065_);
return v___x_1070_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_lookahead(lean_object* v_p_1071_){
_start:
{
lean_object* v_info_1072_; lean_object* v_fn_1073_; lean_object* v___x_1075_; uint8_t v_isShared_1076_; uint8_t v_isSharedCheck_1081_; 
v_info_1072_ = lean_ctor_get(v_p_1071_, 0);
v_fn_1073_ = lean_ctor_get(v_p_1071_, 1);
v_isSharedCheck_1081_ = !lean_is_exclusive(v_p_1071_);
if (v_isSharedCheck_1081_ == 0)
{
v___x_1075_ = v_p_1071_;
v_isShared_1076_ = v_isSharedCheck_1081_;
goto v_resetjp_1074_;
}
else
{
lean_inc(v_fn_1073_);
lean_inc(v_info_1072_);
lean_dec(v_p_1071_);
v___x_1075_ = lean_box(0);
v_isShared_1076_ = v_isSharedCheck_1081_;
goto v_resetjp_1074_;
}
v_resetjp_1074_:
{
lean_object* v___x_1077_; lean_object* v___x_1079_; 
v___x_1077_ = lean_alloc_closure((void*)(l_Lean_Parser_lookaheadFn), 3, 1);
lean_closure_set(v___x_1077_, 0, v_fn_1073_);
if (v_isShared_1076_ == 0)
{
lean_ctor_set(v___x_1075_, 1, v___x_1077_);
v___x_1079_ = v___x_1075_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v_info_1072_);
lean_ctor_set(v_reuseFailAlloc_1080_, 1, v___x_1077_);
v___x_1079_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
return v___x_1079_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1(){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__1));
v___x_1090_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_1089_, v___x_1090_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___boxed(lean_object* v_a_1093_){
_start:
{
lean_object* v_res_1094_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1();
v_res_1094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1094_, 0, _res.v0);
}
return v_res_1094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedByFn(lean_object* v_p_1096_, lean_object* v_msg_1097_, lean_object* v_c_1098_, lean_object* v_s_1099_){
_start:
{
lean_object* v_pos_1100_; lean_object* v_iniSz_1101_; lean_object* v_s_1102_; lean_object* v_errorMsg_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; 
v_pos_1100_ = lean_ctor_get(v_s_1099_, 2);
lean_inc(v_pos_1100_);
v_iniSz_1101_ = l_Lean_Parser_ParserState_stackSize(v_s_1099_);
v_s_1102_ = lean_apply_2(v_p_1096_, v_c_1098_, v_s_1099_);
v_errorMsg_1103_ = lean_ctor_get(v_s_1102_, 4);
lean_inc(v_errorMsg_1103_);
v___x_1104_ = lean_box(0);
v___x_1105_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1103_, v___x_1104_);
lean_dec(v_errorMsg_1103_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; 
v___x_1106_ = l_Lean_Parser_ParserState_restore(v_s_1102_, v_iniSz_1101_, v_pos_1100_);
lean_dec(v_iniSz_1101_);
return v___x_1106_;
}
else
{
lean_object* v_s_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; 
v_s_1107_ = l_Lean_Parser_ParserState_restore(v_s_1102_, v_iniSz_1101_, v_pos_1100_);
lean_dec(v_iniSz_1101_);
v___x_1108_ = ((lean_object*)(l_Lean_Parser_notFollowedByFn___closed__0));
v___x_1109_ = lean_string_append(v___x_1108_, v_msg_1097_);
v___x_1110_ = lean_box(0);
v___x_1111_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1107_, v___x_1109_, v___x_1110_, v___x_1105_);
return v___x_1111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedByFn___boxed(lean_object* v_p_1112_, lean_object* v_msg_1113_, lean_object* v_c_1114_, lean_object* v_s_1115_){
_start:
{
lean_object* v_res_1116_; 
v_res_1116_ = l_Lean_Parser_notFollowedByFn(v_p_1112_, v_msg_1113_, v_c_1114_, v_s_1115_);
lean_dec_ref(v_msg_1113_);
return v_res_1116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedBy(lean_object* v_p_1117_, lean_object* v_msg_1118_){
_start:
{
lean_object* v_fn_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1128_; 
v_fn_1119_ = lean_ctor_get(v_p_1117_, 1);
v_isSharedCheck_1128_ = !lean_is_exclusive(v_p_1117_);
if (v_isSharedCheck_1128_ == 0)
{
lean_object* v_unused_1129_; 
v_unused_1129_ = lean_ctor_get(v_p_1117_, 0);
lean_dec(v_unused_1129_);
v___x_1121_ = v_p_1117_;
v_isShared_1122_ = v_isSharedCheck_1128_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_fn_1119_);
lean_dec(v_p_1117_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1128_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1126_; 
v___x_1123_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_1124_ = lean_alloc_closure((void*)(l_Lean_Parser_notFollowedByFn___boxed), 4, 2);
lean_closure_set(v___x_1124_, 0, v_fn_1119_);
lean_closure_set(v___x_1124_, 1, v_msg_1118_);
if (v_isShared_1122_ == 0)
{
lean_ctor_set(v___x_1121_, 1, v___x_1124_);
lean_ctor_set(v___x_1121_, 0, v___x_1123_);
v___x_1126_ = v___x_1121_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1127_, 1, v___x_1124_);
v___x_1126_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
return v___x_1126_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1(){
_start:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1137_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__1));
v___x_1138_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_1137_, v___x_1138_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___boxed(lean_object* v_a_1141_){
_start:
{
lean_object* v_res_1142_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1();
v_res_1142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1142_, 0, _res.v0);
}
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_manyAux(lean_object* v_p_1144_, lean_object* v_c_1145_, lean_object* v_s_1146_){
_start:
{
lean_object* v_pos_1147_; lean_object* v_iniSz_1148_; lean_object* v_s_1149_; lean_object* v_pos_1150_; lean_object* v_errorMsg_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
v_pos_1147_ = lean_ctor_get(v_s_1146_, 2);
lean_inc(v_pos_1147_);
v_iniSz_1148_ = l_Lean_Parser_ParserState_stackSize(v_s_1146_);
lean_inc_ref(v_p_1144_);
lean_inc_ref(v_c_1145_);
v_s_1149_ = lean_apply_2(v_p_1144_, v_c_1145_, v_s_1146_);
v_pos_1150_ = lean_ctor_get(v_s_1149_, 2);
lean_inc(v_pos_1150_);
v_errorMsg_1151_ = lean_ctor_get(v_s_1149_, 4);
lean_inc(v_errorMsg_1151_);
v___x_1152_ = lean_box(0);
v___x_1153_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1151_, v___x_1152_);
lean_dec(v_errorMsg_1151_);
if (v___x_1153_ == 0)
{
uint8_t v_decide_1154_; 
lean_dec_ref(v_c_1145_);
lean_dec_ref(v_p_1144_);
v_decide_1154_ = lean_nat_dec_eq(v_pos_1147_, v_pos_1150_);
lean_dec(v_pos_1150_);
if (v_decide_1154_ == 0)
{
lean_dec(v_iniSz_1148_);
lean_dec(v_pos_1147_);
return v_s_1149_;
}
else
{
lean_object* v___x_1155_; 
v___x_1155_ = l_Lean_Parser_ParserState_restore(v_s_1149_, v_iniSz_1148_, v_pos_1147_);
lean_dec(v_iniSz_1148_);
return v___x_1155_;
}
}
else
{
uint8_t v_decide_1156_; 
v_decide_1156_ = lean_nat_dec_eq(v_pos_1147_, v_pos_1150_);
lean_dec(v_pos_1150_);
lean_dec(v_pos_1147_);
if (v_decide_1156_ == 0)
{
lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; uint8_t v___x_1160_; 
v___x_1157_ = lean_unsigned_to_nat(1u);
v___x_1158_ = lean_nat_add(v_iniSz_1148_, v___x_1157_);
v___x_1159_ = l_Lean_Parser_ParserState_stackSize(v_s_1149_);
v___x_1160_ = lean_nat_dec_lt(v___x_1158_, v___x_1159_);
lean_dec(v___x_1159_);
lean_dec(v___x_1158_);
if (v___x_1160_ == 0)
{
lean_dec(v_iniSz_1148_);
v_s_1146_ = v_s_1149_;
goto _start;
}
else
{
lean_object* v___x_1162_; lean_object* v_s_1163_; 
v___x_1162_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v_s_1163_ = l_Lean_Parser_ParserState_mkNode(v_s_1149_, v___x_1162_, v_iniSz_1148_);
lean_dec(v_iniSz_1148_);
v_s_1146_ = v_s_1163_;
goto _start;
}
}
else
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; 
lean_dec(v_iniSz_1148_);
lean_dec_ref(v_c_1145_);
lean_dec_ref(v_p_1144_);
v___x_1165_ = ((lean_object*)(l_Lean_Parser_manyAux___closed__0));
v___x_1166_ = lean_box(0);
v___x_1167_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1149_, v___x_1165_, v___x_1166_, v___x_1153_);
return v___x_1167_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_manyFn(lean_object* v_p_1168_, lean_object* v_c_1169_, lean_object* v_s_1170_){
_start:
{
lean_object* v_iniSz_1171_; lean_object* v_s_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; 
v_iniSz_1171_ = l_Lean_Parser_ParserState_stackSize(v_s_1170_);
v_s_1172_ = l_Lean_Parser_manyAux(v_p_1168_, v_c_1169_, v_s_1170_);
v___x_1173_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1174_ = l_Lean_Parser_ParserState_mkNode(v_s_1172_, v___x_1173_, v_iniSz_1171_);
lean_dec(v_iniSz_1171_);
return v___x_1174_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_manyNoAntiquot(lean_object* v_p_1175_){
_start:
{
lean_object* v_info_1176_; lean_object* v_fn_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1186_; 
v_info_1176_ = lean_ctor_get(v_p_1175_, 0);
v_fn_1177_ = lean_ctor_get(v_p_1175_, 1);
v_isSharedCheck_1186_ = !lean_is_exclusive(v_p_1175_);
if (v_isSharedCheck_1186_ == 0)
{
v___x_1179_ = v_p_1175_;
v_isShared_1180_ = v_isSharedCheck_1186_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_fn_1177_);
lean_inc(v_info_1176_);
lean_dec(v_p_1175_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1186_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1184_; 
v___x_1181_ = l_Lean_Parser_noFirstTokenInfo(v_info_1176_);
v___x_1182_ = lean_alloc_closure((void*)(l_Lean_Parser_manyFn), 3, 1);
lean_closure_set(v___x_1182_, 0, v_fn_1177_);
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 1, v___x_1182_);
lean_ctor_set(v___x_1179_, 0, v___x_1181_);
v___x_1184_ = v___x_1179_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v___x_1181_);
lean_ctor_set(v_reuseFailAlloc_1185_, 1, v___x_1182_);
v___x_1184_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
return v___x_1184_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Fn(lean_object* v_p_1187_, lean_object* v_c_1188_, lean_object* v_s_1189_){
_start:
{
lean_object* v_iniSz_1190_; lean_object* v___x_1191_; lean_object* v_s_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; 
v_iniSz_1190_ = l_Lean_Parser_ParserState_stackSize(v_s_1189_);
lean_inc_ref(v_p_1187_);
v___x_1191_ = lean_alloc_closure((void*)(l_Lean_Parser_manyAux), 3, 1);
lean_closure_set(v___x_1191_, 0, v_p_1187_);
v_s_1192_ = l_Lean_Parser_andthenFn(v_p_1187_, v___x_1191_, v_c_1188_, v_s_1189_);
v___x_1193_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1194_ = l_Lean_Parser_ParserState_mkNode(v_s_1192_, v___x_1193_, v_iniSz_1190_);
lean_dec(v_iniSz_1190_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1NoAntiquot(lean_object* v_p_1195_){
_start:
{
lean_object* v_info_1196_; lean_object* v_fn_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1205_; 
v_info_1196_ = lean_ctor_get(v_p_1195_, 0);
v_fn_1197_ = lean_ctor_get(v_p_1195_, 1);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_p_1195_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1199_ = v_p_1195_;
v_isShared_1200_ = v_isSharedCheck_1205_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_fn_1197_);
lean_inc(v_info_1196_);
lean_dec(v_p_1195_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1205_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
lean_object* v___x_1201_; lean_object* v___x_1203_; 
v___x_1201_ = lean_alloc_closure((void*)(l_Lean_Parser_many1Fn), 3, 1);
lean_closure_set(v___x_1201_, 0, v_fn_1197_);
if (v_isShared_1200_ == 0)
{
lean_ctor_set(v___x_1199_, 1, v___x_1201_);
v___x_1203_ = v___x_1199_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v_info_1196_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v___x_1201_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
return v___x_1203_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(lean_object* v_p_1206_, lean_object* v_sep_1207_, uint8_t v_allowTrailingSep_1208_, lean_object* v_iniSz_1209_, uint8_t v_pOpt_1210_, lean_object* v_c_1211_, lean_object* v_s_1212_){
_start:
{
lean_object* v_s_1214_; lean_object* v_pos_1215_; lean_object* v_pos_1232_; lean_object* v_sz_1233_; lean_object* v_s_1234_; lean_object* v_pos_1235_; lean_object* v_errorMsg_1236_; lean_object* v___x_1237_; uint8_t v___x_1238_; 
v_pos_1232_ = lean_ctor_get(v_s_1212_, 2);
lean_inc(v_pos_1232_);
v_sz_1233_ = l_Lean_Parser_ParserState_stackSize(v_s_1212_);
lean_inc_ref(v_p_1206_);
lean_inc_ref(v_c_1211_);
v_s_1234_ = lean_apply_2(v_p_1206_, v_c_1211_, v_s_1212_);
v_pos_1235_ = lean_ctor_get(v_s_1234_, 2);
lean_inc(v_pos_1235_);
v_errorMsg_1236_ = lean_ctor_get(v_s_1234_, 4);
lean_inc(v_errorMsg_1236_);
v___x_1237_ = lean_box(0);
v___x_1238_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1236_, v___x_1237_);
lean_dec(v_errorMsg_1236_);
if (v___x_1238_ == 0)
{
uint8_t v___x_1239_; 
lean_dec_ref(v_c_1211_);
lean_dec_ref(v_sep_1207_);
lean_dec_ref(v_p_1206_);
v___x_1239_ = lean_nat_dec_lt(v_pos_1232_, v_pos_1235_);
lean_dec(v_pos_1235_);
if (v___x_1239_ == 0)
{
if (v_pOpt_1210_ == 0)
{
lean_object* v___x_1240_; lean_object* v_s_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
lean_dec(v_sz_1233_);
lean_dec(v_pos_1232_);
v___x_1240_ = lean_box(0);
v_s_1241_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1234_, v___x_1240_);
v___x_1242_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1243_ = l_Lean_Parser_ParserState_mkNode(v_s_1241_, v___x_1242_, v_iniSz_1209_);
return v___x_1243_;
}
else
{
lean_object* v_s_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; 
v_s_1244_ = l_Lean_Parser_ParserState_restore(v_s_1234_, v_sz_1233_, v_pos_1232_);
lean_dec(v_sz_1233_);
v___x_1245_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1246_ = l_Lean_Parser_ParserState_mkNode(v_s_1244_, v___x_1245_, v_iniSz_1209_);
return v___x_1246_;
}
}
else
{
lean_object* v___x_1247_; lean_object* v___x_1248_; 
lean_dec(v_sz_1233_);
lean_dec(v_pos_1232_);
v___x_1247_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1248_ = l_Lean_Parser_ParserState_mkNode(v_s_1234_, v___x_1247_, v_iniSz_1209_);
return v___x_1248_;
}
}
else
{
lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; 
lean_dec(v_pos_1232_);
v___x_1249_ = lean_unsigned_to_nat(1u);
v___x_1250_ = lean_nat_add(v_sz_1233_, v___x_1249_);
v___x_1251_ = l_Lean_Parser_ParserState_stackSize(v_s_1234_);
v___x_1252_ = lean_nat_dec_lt(v___x_1250_, v___x_1251_);
lean_dec(v___x_1251_);
lean_dec(v___x_1250_);
if (v___x_1252_ == 0)
{
lean_dec(v_sz_1233_);
v_s_1214_ = v_s_1234_;
v_pos_1215_ = v_pos_1235_;
goto v___jp_1213_;
}
else
{
lean_object* v___x_1253_; lean_object* v_s_1254_; lean_object* v_pos_1255_; 
lean_dec(v_pos_1235_);
v___x_1253_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v_s_1254_ = l_Lean_Parser_ParserState_mkNode(v_s_1234_, v___x_1253_, v_sz_1233_);
lean_dec(v_sz_1233_);
v_pos_1255_ = lean_ctor_get(v_s_1254_, 2);
lean_inc(v_pos_1255_);
v_s_1214_ = v_s_1254_;
v_pos_1215_ = v_pos_1255_;
goto v___jp_1213_;
}
}
v___jp_1213_:
{
lean_object* v_sz_1216_; lean_object* v_s_1217_; lean_object* v_errorMsg_1218_; lean_object* v___x_1219_; uint8_t v___x_1220_; 
v_sz_1216_ = l_Lean_Parser_ParserState_stackSize(v_s_1214_);
lean_inc_ref(v_sep_1207_);
lean_inc_ref(v_c_1211_);
v_s_1217_ = lean_apply_2(v_sep_1207_, v_c_1211_, v_s_1214_);
v_errorMsg_1218_ = lean_ctor_get(v_s_1217_, 4);
lean_inc(v_errorMsg_1218_);
v___x_1219_ = lean_box(0);
v___x_1220_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1218_, v___x_1219_);
lean_dec(v_errorMsg_1218_);
if (v___x_1220_ == 0)
{
lean_object* v_s_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; 
lean_dec_ref(v_c_1211_);
lean_dec_ref(v_sep_1207_);
lean_dec_ref(v_p_1206_);
v_s_1221_ = l_Lean_Parser_ParserState_restore(v_s_1217_, v_sz_1216_, v_pos_1215_);
lean_dec(v_sz_1216_);
v___x_1222_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1223_ = l_Lean_Parser_ParserState_mkNode(v_s_1221_, v___x_1222_, v_iniSz_1209_);
return v___x_1223_;
}
else
{
lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; uint8_t v___x_1227_; 
lean_dec(v_pos_1215_);
v___x_1224_ = lean_unsigned_to_nat(1u);
v___x_1225_ = lean_nat_add(v_sz_1216_, v___x_1224_);
v___x_1226_ = l_Lean_Parser_ParserState_stackSize(v_s_1217_);
v___x_1227_ = lean_nat_dec_lt(v___x_1225_, v___x_1226_);
lean_dec(v___x_1226_);
lean_dec(v___x_1225_);
if (v___x_1227_ == 0)
{
lean_dec(v_sz_1216_);
{
uint8_t _tmp_4 = v_allowTrailingSep_1208_;
lean_object* _tmp_6 = v_s_1217_;
v_pOpt_1210_ = _tmp_4;
v_s_1212_ = _tmp_6;
}
goto _start;
}
else
{
lean_object* v___x_1229_; lean_object* v_s_1230_; 
v___x_1229_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v_s_1230_ = l_Lean_Parser_ParserState_mkNode(v_s_1217_, v___x_1229_, v_sz_1216_);
lean_dec(v_sz_1216_);
{
uint8_t _tmp_4 = v_allowTrailingSep_1208_;
lean_object* _tmp_6 = v_s_1230_;
v_pOpt_1210_ = _tmp_4;
v_s_1212_ = _tmp_6;
}
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse___boxed(lean_object* v_p_1256_, lean_object* v_sep_1257_, lean_object* v_allowTrailingSep_1258_, lean_object* v_iniSz_1259_, lean_object* v_pOpt_1260_, lean_object* v_c_1261_, lean_object* v_s_1262_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1263_; uint8_t v_pOpt_boxed_1264_; lean_object* v_res_1265_; 
v_allowTrailingSep_boxed_1263_ = lean_unbox(v_allowTrailingSep_1258_);
v_pOpt_boxed_1264_ = lean_unbox(v_pOpt_1260_);
v_res_1265_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1256_, v_sep_1257_, v_allowTrailingSep_boxed_1263_, v_iniSz_1259_, v_pOpt_boxed_1264_, v_c_1261_, v_s_1262_);
lean_dec(v_iniSz_1259_);
return v_res_1265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux(lean_object* v_p_1266_, lean_object* v_sep_1267_, uint8_t v_allowTrailingSep_1268_, lean_object* v_iniSz_1269_, uint8_t v_pOpt_1270_, lean_object* v_c_1271_, lean_object* v_s_1272_){
_start:
{
lean_object* v___x_1273_; 
v___x_1273_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1266_, v_sep_1267_, v_allowTrailingSep_1268_, v_iniSz_1269_, v_pOpt_1270_, v_c_1271_, v_s_1272_);
return v___x_1273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux___boxed(lean_object* v_p_1274_, lean_object* v_sep_1275_, lean_object* v_allowTrailingSep_1276_, lean_object* v_iniSz_1277_, lean_object* v_pOpt_1278_, lean_object* v_c_1279_, lean_object* v_s_1280_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1281_; uint8_t v_pOpt_boxed_1282_; lean_object* v_res_1283_; 
v_allowTrailingSep_boxed_1281_ = lean_unbox(v_allowTrailingSep_1276_);
v_pOpt_boxed_1282_ = lean_unbox(v_pOpt_1278_);
v_res_1283_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux(v_p_1274_, v_sep_1275_, v_allowTrailingSep_boxed_1281_, v_iniSz_1277_, v_pOpt_boxed_1282_, v_c_1279_, v_s_1280_);
lean_dec(v_iniSz_1277_);
return v_res_1283_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByFn(uint8_t v_allowTrailingSep_1284_, lean_object* v_p_1285_, lean_object* v_sep_1286_, lean_object* v_c_1287_, lean_object* v_s_1288_){
_start:
{
lean_object* v_iniSz_1289_; uint8_t v___x_1290_; lean_object* v___x_1291_; 
v_iniSz_1289_ = l_Lean_Parser_ParserState_stackSize(v_s_1288_);
v___x_1290_ = 1;
v___x_1291_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1285_, v_sep_1286_, v_allowTrailingSep_1284_, v_iniSz_1289_, v___x_1290_, v_c_1287_, v_s_1288_);
lean_dec(v_iniSz_1289_);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByFn___boxed(lean_object* v_allowTrailingSep_1292_, lean_object* v_p_1293_, lean_object* v_sep_1294_, lean_object* v_c_1295_, lean_object* v_s_1296_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1297_; lean_object* v_res_1298_; 
v_allowTrailingSep_boxed_1297_ = lean_unbox(v_allowTrailingSep_1292_);
v_res_1298_ = l_Lean_Parser_sepByFn(v_allowTrailingSep_boxed_1297_, v_p_1293_, v_sep_1294_, v_c_1295_, v_s_1296_);
return v_res_1298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Fn(uint8_t v_allowTrailingSep_1299_, lean_object* v_p_1300_, lean_object* v_sep_1301_, lean_object* v_c_1302_, lean_object* v_s_1303_){
_start:
{
lean_object* v_iniSz_1304_; uint8_t v___x_1305_; lean_object* v___x_1306_; 
v_iniSz_1304_ = l_Lean_Parser_ParserState_stackSize(v_s_1303_);
v___x_1305_ = 0;
v___x_1306_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1300_, v_sep_1301_, v_allowTrailingSep_1299_, v_iniSz_1304_, v___x_1305_, v_c_1302_, v_s_1303_);
lean_dec(v_iniSz_1304_);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Fn___boxed(lean_object* v_allowTrailingSep_1307_, lean_object* v_p_1308_, lean_object* v_sep_1309_, lean_object* v_c_1310_, lean_object* v_s_1311_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1312_; lean_object* v_res_1313_; 
v_allowTrailingSep_boxed_1312_ = lean_unbox(v_allowTrailingSep_1307_);
v_res_1313_ = l_Lean_Parser_sepBy1Fn(v_allowTrailingSep_boxed_1312_, v_p_1308_, v_sep_1309_, v_c_1310_, v_s_1311_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByInfo(lean_object* v_p_1314_, lean_object* v_sep_1315_){
_start:
{
lean_object* v_collectTokens_1316_; lean_object* v_collectKinds_1317_; lean_object* v_collectTokens_1318_; lean_object* v_collectKinds_1319_; lean_object* v___x_1321_; uint8_t v_isShared_1322_; uint8_t v_isSharedCheck_1329_; 
v_collectTokens_1316_ = lean_ctor_get(v_p_1314_, 0);
lean_inc_ref(v_collectTokens_1316_);
v_collectKinds_1317_ = lean_ctor_get(v_p_1314_, 1);
lean_inc_ref(v_collectKinds_1317_);
lean_dec_ref(v_p_1314_);
v_collectTokens_1318_ = lean_ctor_get(v_sep_1315_, 0);
v_collectKinds_1319_ = lean_ctor_get(v_sep_1315_, 1);
v_isSharedCheck_1329_ = !lean_is_exclusive(v_sep_1315_);
if (v_isSharedCheck_1329_ == 0)
{
lean_object* v_unused_1330_; 
v_unused_1330_ = lean_ctor_get(v_sep_1315_, 2);
lean_dec(v_unused_1330_);
v___x_1321_ = v_sep_1315_;
v_isShared_1322_ = v_isSharedCheck_1329_;
goto v_resetjp_1320_;
}
else
{
lean_inc(v_collectKinds_1319_);
lean_inc(v_collectTokens_1318_);
lean_dec(v_sep_1315_);
v___x_1321_ = lean_box(0);
v_isShared_1322_ = v_isSharedCheck_1329_;
goto v_resetjp_1320_;
}
v_resetjp_1320_:
{
lean_object* v___f_1323_; lean_object* v___f_1324_; lean_object* v___x_1325_; lean_object* v___x_1327_; 
v___f_1323_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__0), 3, 2);
lean_closure_set(v___f_1323_, 0, v_collectKinds_1319_);
lean_closure_set(v___f_1323_, 1, v_collectKinds_1317_);
v___f_1324_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__1), 3, 2);
lean_closure_set(v___f_1324_, 0, v_collectTokens_1318_);
lean_closure_set(v___f_1324_, 1, v_collectTokens_1316_);
v___x_1325_ = lean_box(1);
if (v_isShared_1322_ == 0)
{
lean_ctor_set(v___x_1321_, 2, v___x_1325_);
lean_ctor_set(v___x_1321_, 1, v___f_1323_);
lean_ctor_set(v___x_1321_, 0, v___f_1324_);
v___x_1327_ = v___x_1321_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v___f_1324_);
lean_ctor_set(v_reuseFailAlloc_1328_, 1, v___f_1323_);
lean_ctor_set(v_reuseFailAlloc_1328_, 2, v___x_1325_);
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
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Info(lean_object* v_p_1331_, lean_object* v_sep_1332_){
_start:
{
lean_object* v_collectTokens_1333_; lean_object* v_collectKinds_1334_; lean_object* v_firstTokens_1335_; lean_object* v_collectTokens_1336_; lean_object* v_collectKinds_1337_; lean_object* v___x_1339_; uint8_t v_isShared_1340_; uint8_t v_isSharedCheck_1346_; 
v_collectTokens_1333_ = lean_ctor_get(v_p_1331_, 0);
lean_inc_ref(v_collectTokens_1333_);
v_collectKinds_1334_ = lean_ctor_get(v_p_1331_, 1);
lean_inc_ref(v_collectKinds_1334_);
v_firstTokens_1335_ = lean_ctor_get(v_p_1331_, 2);
lean_inc(v_firstTokens_1335_);
lean_dec_ref(v_p_1331_);
v_collectTokens_1336_ = lean_ctor_get(v_sep_1332_, 0);
v_collectKinds_1337_ = lean_ctor_get(v_sep_1332_, 1);
v_isSharedCheck_1346_ = !lean_is_exclusive(v_sep_1332_);
if (v_isSharedCheck_1346_ == 0)
{
lean_object* v_unused_1347_; 
v_unused_1347_ = lean_ctor_get(v_sep_1332_, 2);
lean_dec(v_unused_1347_);
v___x_1339_ = v_sep_1332_;
v_isShared_1340_ = v_isSharedCheck_1346_;
goto v_resetjp_1338_;
}
else
{
lean_inc(v_collectKinds_1337_);
lean_inc(v_collectTokens_1336_);
lean_dec(v_sep_1332_);
v___x_1339_ = lean_box(0);
v_isShared_1340_ = v_isSharedCheck_1346_;
goto v_resetjp_1338_;
}
v_resetjp_1338_:
{
lean_object* v___f_1341_; lean_object* v___f_1342_; lean_object* v___x_1344_; 
v___f_1341_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__0), 3, 2);
lean_closure_set(v___f_1341_, 0, v_collectKinds_1337_);
lean_closure_set(v___f_1341_, 1, v_collectKinds_1334_);
v___f_1342_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__1), 3, 2);
lean_closure_set(v___f_1342_, 0, v_collectTokens_1336_);
lean_closure_set(v___f_1342_, 1, v_collectTokens_1333_);
if (v_isShared_1340_ == 0)
{
lean_ctor_set(v___x_1339_, 2, v_firstTokens_1335_);
lean_ctor_set(v___x_1339_, 1, v___f_1341_);
lean_ctor_set(v___x_1339_, 0, v___f_1342_);
v___x_1344_ = v___x_1339_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___f_1342_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v___f_1341_);
lean_ctor_set(v_reuseFailAlloc_1345_, 2, v_firstTokens_1335_);
v___x_1344_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
return v___x_1344_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByNoAntiquot(lean_object* v_p_1348_, lean_object* v_sep_1349_, uint8_t v_allowTrailingSep_1350_){
_start:
{
lean_object* v_info_1351_; lean_object* v_fn_1352_; lean_object* v_info_1353_; lean_object* v_fn_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1364_; 
v_info_1351_ = lean_ctor_get(v_p_1348_, 0);
lean_inc_ref(v_info_1351_);
v_fn_1352_ = lean_ctor_get(v_p_1348_, 1);
lean_inc_ref(v_fn_1352_);
lean_dec_ref(v_p_1348_);
v_info_1353_ = lean_ctor_get(v_sep_1349_, 0);
v_fn_1354_ = lean_ctor_get(v_sep_1349_, 1);
v_isSharedCheck_1364_ = !lean_is_exclusive(v_sep_1349_);
if (v_isSharedCheck_1364_ == 0)
{
v___x_1356_ = v_sep_1349_;
v_isShared_1357_ = v_isSharedCheck_1364_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_fn_1354_);
lean_inc(v_info_1353_);
lean_dec(v_sep_1349_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1364_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1362_; 
v___x_1358_ = l_Lean_Parser_sepByInfo(v_info_1351_, v_info_1353_);
v___x_1359_ = lean_box(v_allowTrailingSep_1350_);
v___x_1360_ = lean_alloc_closure((void*)(l_Lean_Parser_sepByFn___boxed), 5, 3);
lean_closure_set(v___x_1360_, 0, v___x_1359_);
lean_closure_set(v___x_1360_, 1, v_fn_1352_);
lean_closure_set(v___x_1360_, 2, v_fn_1354_);
if (v_isShared_1357_ == 0)
{
lean_ctor_set(v___x_1356_, 1, v___x_1360_);
lean_ctor_set(v___x_1356_, 0, v___x_1358_);
v___x_1362_ = v___x_1356_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v___x_1358_);
lean_ctor_set(v_reuseFailAlloc_1363_, 1, v___x_1360_);
v___x_1362_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
return v___x_1362_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByNoAntiquot___boxed(lean_object* v_p_1365_, lean_object* v_sep_1366_, lean_object* v_allowTrailingSep_1367_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1368_; lean_object* v_res_1369_; 
v_allowTrailingSep_boxed_1368_ = lean_unbox(v_allowTrailingSep_1367_);
v_res_1369_ = l_Lean_Parser_sepByNoAntiquot(v_p_1365_, v_sep_1366_, v_allowTrailingSep_boxed_1368_);
return v_res_1369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1NoAntiquot(lean_object* v_p_1370_, lean_object* v_sep_1371_, uint8_t v_allowTrailingSep_1372_){
_start:
{
lean_object* v_info_1373_; lean_object* v_fn_1374_; lean_object* v_info_1375_; lean_object* v_fn_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1386_; 
v_info_1373_ = lean_ctor_get(v_p_1370_, 0);
lean_inc_ref(v_info_1373_);
v_fn_1374_ = lean_ctor_get(v_p_1370_, 1);
lean_inc_ref(v_fn_1374_);
lean_dec_ref(v_p_1370_);
v_info_1375_ = lean_ctor_get(v_sep_1371_, 0);
v_fn_1376_ = lean_ctor_get(v_sep_1371_, 1);
v_isSharedCheck_1386_ = !lean_is_exclusive(v_sep_1371_);
if (v_isSharedCheck_1386_ == 0)
{
v___x_1378_ = v_sep_1371_;
v_isShared_1379_ = v_isSharedCheck_1386_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_fn_1376_);
lean_inc(v_info_1375_);
lean_dec(v_sep_1371_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1386_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1384_; 
v___x_1380_ = l_Lean_Parser_sepBy1Info(v_info_1373_, v_info_1375_);
v___x_1381_ = lean_box(v_allowTrailingSep_1372_);
v___x_1382_ = lean_alloc_closure((void*)(l_Lean_Parser_sepBy1Fn___boxed), 5, 3);
lean_closure_set(v___x_1382_, 0, v___x_1381_);
lean_closure_set(v___x_1382_, 1, v_fn_1374_);
lean_closure_set(v___x_1382_, 2, v_fn_1376_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 1, v___x_1382_);
lean_ctor_set(v___x_1378_, 0, v___x_1380_);
v___x_1384_ = v___x_1378_;
goto v_reusejp_1383_;
}
else
{
lean_object* v_reuseFailAlloc_1385_; 
v_reuseFailAlloc_1385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1385_, 0, v___x_1380_);
lean_ctor_set(v_reuseFailAlloc_1385_, 1, v___x_1382_);
v___x_1384_ = v_reuseFailAlloc_1385_;
goto v_reusejp_1383_;
}
v_reusejp_1383_:
{
return v___x_1384_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1NoAntiquot___boxed(lean_object* v_p_1387_, lean_object* v_sep_1388_, lean_object* v_allowTrailingSep_1389_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1390_; lean_object* v_res_1391_; 
v_allowTrailingSep_boxed_1390_ = lean_unbox(v_allowTrailingSep_1389_);
v_res_1391_ = l_Lean_Parser_sepBy1NoAntiquot(v_p_1387_, v_sep_1388_, v_allowTrailingSep_boxed_1390_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOfFn(lean_object* v_p_1392_, lean_object* v_f_1393_, lean_object* v_c_1394_, lean_object* v_s_1395_){
_start:
{
lean_object* v_s_1396_; lean_object* v_stxStack_1397_; lean_object* v_errorMsg_1398_; lean_object* v___x_1399_; uint8_t v___x_1400_; 
v_s_1396_ = lean_apply_2(v_p_1392_, v_c_1394_, v_s_1395_);
v_stxStack_1397_ = lean_ctor_get(v_s_1396_, 0);
lean_inc_ref(v_stxStack_1397_);
v_errorMsg_1398_ = lean_ctor_get(v_s_1396_, 4);
lean_inc(v_errorMsg_1398_);
v___x_1399_ = lean_box(0);
v___x_1400_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1398_, v___x_1399_);
lean_dec(v_errorMsg_1398_);
if (v___x_1400_ == 0)
{
lean_dec_ref(v_stxStack_1397_);
lean_dec_ref(v_f_1393_);
return v_s_1396_;
}
else
{
lean_object* v_stx_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; 
v_stx_1401_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1397_);
lean_dec_ref(v_stxStack_1397_);
v___x_1402_ = l_Lean_Parser_ParserState_popSyntax(v_s_1396_);
v___x_1403_ = lean_apply_1(v_f_1393_, v_stx_1401_);
v___x_1404_ = l_Lean_Parser_ParserState_pushSyntax(v___x_1402_, v___x_1403_);
return v___x_1404_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOfInfo(lean_object* v_p_1405_){
_start:
{
lean_object* v_collectTokens_1406_; lean_object* v_collectKinds_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1415_; 
v_collectTokens_1406_ = lean_ctor_get(v_p_1405_, 0);
v_collectKinds_1407_ = lean_ctor_get(v_p_1405_, 1);
v_isSharedCheck_1415_ = !lean_is_exclusive(v_p_1405_);
if (v_isSharedCheck_1415_ == 0)
{
lean_object* v_unused_1416_; 
v_unused_1416_ = lean_ctor_get(v_p_1405_, 2);
lean_dec(v_unused_1416_);
v___x_1409_ = v_p_1405_;
v_isShared_1410_ = v_isSharedCheck_1415_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_collectKinds_1407_);
lean_inc(v_collectTokens_1406_);
lean_dec(v_p_1405_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1415_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1411_; lean_object* v___x_1413_; 
v___x_1411_ = lean_box(1);
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 2, v___x_1411_);
v___x_1413_ = v___x_1409_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v_collectTokens_1406_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v_collectKinds_1407_);
lean_ctor_set(v_reuseFailAlloc_1414_, 2, v___x_1411_);
v___x_1413_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
return v___x_1413_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOf(lean_object* v_p_1417_, lean_object* v_f_1418_){
_start:
{
lean_object* v_info_1419_; lean_object* v_fn_1420_; lean_object* v___x_1422_; uint8_t v_isShared_1423_; uint8_t v_isSharedCheck_1429_; 
v_info_1419_ = lean_ctor_get(v_p_1417_, 0);
v_fn_1420_ = lean_ctor_get(v_p_1417_, 1);
v_isSharedCheck_1429_ = !lean_is_exclusive(v_p_1417_);
if (v_isSharedCheck_1429_ == 0)
{
v___x_1422_ = v_p_1417_;
v_isShared_1423_ = v_isSharedCheck_1429_;
goto v_resetjp_1421_;
}
else
{
lean_inc(v_fn_1420_);
lean_inc(v_info_1419_);
lean_dec(v_p_1417_);
v___x_1422_ = lean_box(0);
v_isShared_1423_ = v_isSharedCheck_1429_;
goto v_resetjp_1421_;
}
v_resetjp_1421_:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1427_; 
v___x_1424_ = l_Lean_Parser_withResultOfInfo(v_info_1419_);
v___x_1425_ = lean_alloc_closure((void*)(l_Lean_Parser_withResultOfFn), 4, 2);
lean_closure_set(v___x_1425_, 0, v_fn_1420_);
lean_closure_set(v___x_1425_, 1, v_f_1418_);
if (v_isShared_1423_ == 0)
{
lean_ctor_set(v___x_1422_, 1, v___x_1425_);
lean_ctor_set(v___x_1422_, 0, v___x_1424_);
v___x_1427_ = v___x_1422_;
goto v_reusejp_1426_;
}
else
{
lean_object* v_reuseFailAlloc_1428_; 
v_reuseFailAlloc_1428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1428_, 0, v___x_1424_);
lean_ctor_set(v_reuseFailAlloc_1428_, 1, v___x_1425_);
v___x_1427_ = v_reuseFailAlloc_1428_;
goto v_reusejp_1426_;
}
v_reusejp_1426_:
{
return v___x_1427_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox___lam__0(lean_object* v_stx_1430_){
_start:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v___x_1431_ = l_Lean_Syntax_getNumArgs(v_stx_1430_);
v___x_1432_ = lean_unsigned_to_nat(1u);
v___x_1433_ = lean_nat_dec_eq(v___x_1431_, v___x_1432_);
lean_dec(v___x_1431_);
if (v___x_1433_ == 0)
{
lean_inc(v_stx_1430_);
return v_stx_1430_;
}
else
{
lean_object* v___x_1434_; lean_object* v___x_1435_; 
v___x_1434_ = lean_unsigned_to_nat(0u);
v___x_1435_ = l_Lean_Syntax_getArg(v_stx_1430_, v___x_1434_);
return v___x_1435_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox___lam__0___boxed(lean_object* v_stx_1436_){
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l_Lean_Parser_many1Unbox___lam__0(v_stx_1436_);
lean_dec(v_stx_1436_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox(lean_object* v_p_1439_){
_start:
{
lean_object* v___f_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___f_1440_ = ((lean_object*)(l_Lean_Parser_many1Unbox___closed__0));
v___x_1441_ = l_Lean_Parser_many1NoAntiquot(v_p_1439_);
v___x_1442_ = l_Lean_Parser_withResultOf(v___x_1441_, v___f_1440_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_satisfyFn(lean_object* v_p_1443_, lean_object* v_errorMsg_1444_, lean_object* v_c_1445_, lean_object* v_s_1446_){
_start:
{
lean_object* v_pos_1447_; lean_object* v_toInputContext_1448_; uint8_t v___x_1449_; 
v_pos_1447_ = lean_ctor_get(v_s_1446_, 2);
v_toInputContext_1448_ = lean_ctor_get(v_c_1445_, 0);
v___x_1449_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1448_, v_pos_1447_);
if (v___x_1449_ == 0)
{
lean_object* v_inputString_1450_; uint32_t v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; uint8_t v___x_1454_; 
v_inputString_1450_ = lean_ctor_get(v_toInputContext_1448_, 0);
v___x_1451_ = lean_string_utf8_get_fast(v_inputString_1450_, v_pos_1447_);
v___x_1452_ = lean_box_uint32(v___x_1451_);
v___x_1453_ = lean_apply_1(v_p_1443_, v___x_1452_);
v___x_1454_ = lean_unbox(v___x_1453_);
if (v___x_1454_ == 0)
{
uint8_t v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; 
v___x_1455_ = 1;
v___x_1456_ = lean_box(0);
v___x_1457_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1446_, v_errorMsg_1444_, v___x_1456_, v___x_1455_);
return v___x_1457_;
}
else
{
lean_object* v___x_1458_; 
lean_inc(v_pos_1447_);
lean_dec_ref(v_errorMsg_1444_);
v___x_1458_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1446_, v_c_1445_, v_pos_1447_);
lean_dec(v_pos_1447_);
return v___x_1458_;
}
}
else
{
lean_object* v___x_1459_; lean_object* v___x_1460_; 
lean_dec_ref(v_errorMsg_1444_);
lean_dec_ref(v_p_1443_);
v___x_1459_ = lean_box(0);
v___x_1460_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1446_, v___x_1459_);
return v___x_1460_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_satisfyFn___boxed(lean_object* v_p_1461_, lean_object* v_errorMsg_1462_, lean_object* v_c_1463_, lean_object* v_s_1464_){
_start:
{
lean_object* v_res_1465_; 
v_res_1465_ = l_Lean_Parser_satisfyFn(v_p_1461_, v_errorMsg_1462_, v_c_1463_, v_s_1464_);
lean_dec_ref(v_c_1463_);
return v_res_1465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeUntilFn(lean_object* v_p_1466_, lean_object* v_c_1467_, lean_object* v_s_1468_){
_start:
{
lean_object* v_pos_1469_; lean_object* v_toInputContext_1470_; uint8_t v___x_1471_; 
v_pos_1469_ = lean_ctor_get(v_s_1468_, 2);
v_toInputContext_1470_ = lean_ctor_get(v_c_1467_, 0);
v___x_1471_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1470_, v_pos_1469_);
if (v___x_1471_ == 0)
{
lean_object* v_inputString_1472_; uint32_t v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; uint8_t v___x_1476_; 
v_inputString_1472_ = lean_ctor_get(v_toInputContext_1470_, 0);
v___x_1473_ = lean_string_utf8_get_fast(v_inputString_1472_, v_pos_1469_);
v___x_1474_ = lean_box_uint32(v___x_1473_);
lean_inc_ref(v_p_1466_);
v___x_1475_ = lean_apply_1(v_p_1466_, v___x_1474_);
v___x_1476_ = lean_unbox(v___x_1475_);
if (v___x_1476_ == 0)
{
lean_object* v___x_1477_; 
lean_inc(v_pos_1469_);
v___x_1477_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1468_, v_c_1467_, v_pos_1469_);
lean_dec(v_pos_1469_);
v_s_1468_ = v___x_1477_;
goto _start;
}
else
{
lean_dec_ref(v_p_1466_);
return v_s_1468_;
}
}
else
{
lean_dec_ref(v_p_1466_);
return v_s_1468_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeUntilFn___boxed(lean_object* v_p_1479_, lean_object* v_c_1480_, lean_object* v_s_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l_Lean_Parser_takeUntilFn(v_p_1479_, v_c_1480_, v_s_1481_);
lean_dec_ref(v_c_1480_);
return v_res_1482_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_takeWhileFn___lam__0(lean_object* v_p_1483_, uint32_t v_c_1484_){
_start:
{
lean_object* v___x_1485_; lean_object* v___x_1486_; uint8_t v___x_1487_; 
v___x_1485_ = lean_box_uint32(v_c_1484_);
v___x_1486_ = lean_apply_1(v_p_1483_, v___x_1485_);
v___x_1487_ = lean_unbox(v___x_1486_);
if (v___x_1487_ == 0)
{
uint8_t v___x_1488_; 
v___x_1488_ = 1;
return v___x_1488_;
}
else
{
uint8_t v___x_1489_; 
v___x_1489_ = 0;
return v___x_1489_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn___lam__0___boxed(lean_object* v_p_1490_, lean_object* v_c_1491_){
_start:
{
uint32_t v_c_boxed_1492_; uint8_t v_res_1493_; lean_object* v_r_1494_; 
v_c_boxed_1492_ = lean_unbox_uint32(v_c_1491_);
lean_dec(v_c_1491_);
v_res_1493_ = l_Lean_Parser_takeWhileFn___lam__0(v_p_1490_, v_c_boxed_1492_);
v_r_1494_ = lean_box(v_res_1493_);
return v_r_1494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn(lean_object* v_p_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_){
_start:
{
lean_object* v___f_1498_; lean_object* v___x_1499_; 
v___f_1498_ = lean_alloc_closure((void*)(l_Lean_Parser_takeWhileFn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1498_, 0, v_p_1495_);
v___x_1499_ = l_Lean_Parser_takeUntilFn(v___f_1498_, v_a_1496_, v_a_1497_);
return v___x_1499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn___boxed(lean_object* v_p_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_){
_start:
{
lean_object* v_res_1503_; 
v_res_1503_ = l_Lean_Parser_takeWhileFn(v_p_1500_, v_a_1501_, v_a_1502_);
lean_dec_ref(v_a_1501_);
return v_res_1503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhile1Fn(lean_object* v_p_1504_, lean_object* v_errorMsg_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_){
_start:
{
lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; 
lean_inc_ref(v_p_1504_);
v___x_1508_ = lean_alloc_closure((void*)(l_Lean_Parser_satisfyFn___boxed), 4, 2);
lean_closure_set(v___x_1508_, 0, v_p_1504_);
lean_closure_set(v___x_1508_, 1, v_errorMsg_1505_);
v___x_1509_ = lean_alloc_closure((void*)(l_Lean_Parser_takeWhileFn___boxed), 3, 1);
lean_closure_set(v___x_1509_, 0, v_p_1504_);
v___x_1510_ = l_Lean_Parser_andthenFn(v___x_1508_, v___x_1509_, v_a_1506_, v_a_1507_);
return v___x_1510_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(uint8_t v_pushMissingOnError_1512_, lean_object* v_s_1513_){
_start:
{
lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1514_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi___closed__0));
v___x_1515_ = lean_box(0);
v___x_1516_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1513_, v___x_1514_, v___x_1515_, v_pushMissingOnError_1512_);
return v___x_1516_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi___boxed(lean_object* v_pushMissingOnError_1517_, lean_object* v_s_1518_){
_start:
{
uint8_t v_pushMissingOnError_boxed_1519_; lean_object* v_res_1520_; 
v_pushMissingOnError_boxed_1519_ = lean_unbox(v_pushMissingOnError_1517_);
v_res_1520_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_boxed_1519_, v_s_1518_);
return v_res_1520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_finishCommentBlock(uint8_t v_pushMissingOnError_1521_, lean_object* v_nesting_1522_, lean_object* v_c_1523_, lean_object* v_s_1524_){
_start:
{
lean_object* v_pos_1525_; lean_object* v_toInputContext_1526_; uint8_t v___x_1527_; 
v_pos_1525_ = lean_ctor_get(v_s_1524_, 2);
v_toInputContext_1526_ = lean_ctor_get(v_c_1523_, 0);
v___x_1527_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1526_, v_pos_1525_);
if (v___x_1527_ == 0)
{
lean_object* v_inputString_1528_; uint32_t v_curr_1529_; lean_object* v_i_1530_; uint32_t v___x_1531_; uint8_t v___x_1532_; 
v_inputString_1528_ = lean_ctor_get(v_toInputContext_1526_, 0);
v_curr_1529_ = lean_string_utf8_get_fast(v_inputString_1528_, v_pos_1525_);
v_i_1530_ = lean_string_utf8_next_fast(v_inputString_1528_, v_pos_1525_);
v___x_1531_ = 45;
v___x_1532_ = lean_uint32_dec_eq(v_curr_1529_, v___x_1531_);
if (v___x_1532_ == 0)
{
uint32_t v___x_1533_; uint8_t v___x_1534_; 
v___x_1533_ = 47;
v___x_1534_ = lean_uint32_dec_eq(v_curr_1529_, v___x_1533_);
if (v___x_1534_ == 0)
{
lean_object* v___x_1535_; 
v___x_1535_ = l_Lean_Parser_ParserState_setPos(v_s_1524_, v_i_1530_);
v_s_1524_ = v___x_1535_;
goto _start;
}
else
{
uint8_t v___x_1537_; 
v___x_1537_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1526_, v_i_1530_);
if (v___x_1537_ == 0)
{
uint32_t v_curr_1538_; uint8_t v___x_1539_; 
v_curr_1538_ = lean_string_utf8_get_fast(v_inputString_1528_, v_i_1530_);
v___x_1539_ = lean_uint32_dec_eq(v_curr_1538_, v___x_1531_);
if (v___x_1539_ == 0)
{
lean_object* v___x_1540_; 
v___x_1540_ = l_Lean_Parser_ParserState_setPos(v_s_1524_, v_i_1530_);
v_s_1524_ = v___x_1540_;
goto _start;
}
else
{
lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; 
v___x_1542_ = lean_unsigned_to_nat(1u);
v___x_1543_ = lean_nat_add(v_nesting_1522_, v___x_1542_);
lean_dec(v_nesting_1522_);
v___x_1544_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1524_, v_c_1523_, v_i_1530_);
v_nesting_1522_ = v___x_1543_;
v_s_1524_ = v___x_1544_;
goto _start;
}
}
else
{
lean_object* v___x_1546_; 
lean_dec(v_nesting_1522_);
v___x_1546_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_1521_, v_s_1524_);
return v___x_1546_;
}
}
}
else
{
uint8_t v___x_1547_; 
v___x_1547_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1526_, v_i_1530_);
if (v___x_1547_ == 0)
{
uint32_t v_curr_1548_; uint32_t v___x_1549_; uint8_t v___x_1550_; 
v_curr_1548_ = lean_string_utf8_get_fast(v_inputString_1528_, v_i_1530_);
v___x_1549_ = 47;
v___x_1550_ = lean_uint32_dec_eq(v_curr_1548_, v___x_1549_);
if (v___x_1550_ == 0)
{
lean_object* v___x_1551_; 
v___x_1551_ = l_Lean_Parser_ParserState_setPos(v_s_1524_, v_i_1530_);
v_s_1524_ = v___x_1551_;
goto _start;
}
else
{
lean_object* v___x_1553_; uint8_t v___x_1554_; 
v___x_1553_ = lean_unsigned_to_nat(1u);
v___x_1554_ = lean_nat_dec_eq(v_nesting_1522_, v___x_1553_);
if (v___x_1554_ == 0)
{
lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1555_ = lean_nat_sub(v_nesting_1522_, v___x_1553_);
lean_dec(v_nesting_1522_);
v___x_1556_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1524_, v_c_1523_, v_i_1530_);
v_nesting_1522_ = v___x_1555_;
v_s_1524_ = v___x_1556_;
goto _start;
}
else
{
lean_object* v___x_1558_; 
lean_dec(v_nesting_1522_);
v___x_1558_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1524_, v_c_1523_, v_i_1530_);
return v___x_1558_;
}
}
}
else
{
lean_object* v___x_1559_; 
lean_dec(v_nesting_1522_);
v___x_1559_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_1521_, v_s_1524_);
return v___x_1559_;
}
}
}
else
{
lean_object* v___x_1560_; 
lean_dec(v_nesting_1522_);
v___x_1560_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_1521_, v_s_1524_);
return v___x_1560_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_finishCommentBlock___boxed(lean_object* v_pushMissingOnError_1561_, lean_object* v_nesting_1562_, lean_object* v_c_1563_, lean_object* v_s_1564_){
_start:
{
uint8_t v_pushMissingOnError_boxed_1565_; lean_object* v_res_1566_; 
v_pushMissingOnError_boxed_1565_ = lean_unbox(v_pushMissingOnError_1561_);
v_res_1566_ = l_Lean_Parser_finishCommentBlock(v_pushMissingOnError_boxed_1565_, v_nesting_1562_, v_c_1563_, v_s_1564_);
lean_dec_ref(v_c_1563_);
return v_res_1566_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_whitespace___lam__0(uint32_t v_c_1567_){
_start:
{
uint32_t v___x_1568_; uint8_t v___x_1569_; 
v___x_1568_ = 10;
v___x_1569_ = lean_uint32_dec_eq(v_c_1567_, v___x_1568_);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_whitespace___lam__0___boxed(lean_object* v_c_1570_){
_start:
{
uint32_t v_c_boxed_1571_; uint8_t v_res_1572_; lean_object* v_r_1573_; 
v_c_boxed_1571_ = lean_unbox_uint32(v_c_1570_);
lean_dec(v_c_1570_);
v_res_1572_ = l_Lean_Parser_whitespace___lam__0(v_c_boxed_1571_);
v_r_1573_ = lean_box(v_res_1572_);
return v_r_1573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_whitespace(lean_object* v_c_1579_, lean_object* v_s_1580_){
_start:
{
lean_object* v_pos_1581_; lean_object* v_toInputContext_1585_; uint8_t v___x_1586_; 
v_pos_1581_ = lean_ctor_get(v_s_1580_, 2);
v_toInputContext_1585_ = lean_ctor_get(v_c_1579_, 0);
v___x_1586_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1585_, v_pos_1581_);
if (v___x_1586_ == 0)
{
lean_object* v_inputString_1587_; uint32_t v_curr_1588_; uint32_t v___x_1589_; uint8_t v___x_1590_; 
v_inputString_1587_ = lean_ctor_get(v_toInputContext_1585_, 0);
v_curr_1588_ = lean_string_utf8_get_fast(v_inputString_1587_, v_pos_1581_);
v___x_1589_ = 9;
v___x_1590_ = lean_uint32_dec_eq(v_curr_1588_, v___x_1589_);
if (v___x_1590_ == 0)
{
uint32_t v___x_1591_; uint8_t v___x_1592_; 
v___x_1591_ = 13;
v___x_1592_ = lean_uint32_dec_eq(v_curr_1588_, v___x_1591_);
if (v___x_1592_ == 0)
{
uint32_t v___x_1593_; uint8_t v___x_1594_; 
v___x_1593_ = 32;
v___x_1594_ = lean_uint32_dec_eq(v_curr_1588_, v___x_1593_);
if (v___x_1594_ == 0)
{
uint32_t v___x_1595_; uint8_t v___x_1596_; 
v___x_1595_ = 10;
v___x_1596_ = lean_uint32_dec_eq(v_curr_1588_, v___x_1595_);
if (v___x_1596_ == 0)
{
uint32_t v___x_1597_; uint8_t v___x_1598_; 
v___x_1597_ = 45;
v___x_1598_ = lean_uint32_dec_eq(v_curr_1588_, v___x_1597_);
if (v___x_1598_ == 0)
{
uint32_t v___x_1599_; uint8_t v___x_1600_; 
v___x_1599_ = 47;
v___x_1600_ = lean_uint32_dec_eq(v_curr_1588_, v___x_1599_);
if (v___x_1600_ == 0)
{
lean_dec_ref(v_c_1579_);
return v_s_1580_;
}
else
{
lean_object* v_i_1601_; uint32_t v_curr_1602_; uint8_t v___x_1603_; 
v_i_1601_ = lean_string_utf8_next_fast(v_inputString_1587_, v_pos_1581_);
v_curr_1602_ = lean_string_utf8_get(v_inputString_1587_, v_i_1601_);
v___x_1603_ = lean_uint32_dec_eq(v_curr_1602_, v___x_1597_);
if (v___x_1603_ == 0)
{
lean_dec_ref(v_c_1579_);
return v_s_1580_;
}
else
{
lean_object* v_i_1604_; uint32_t v_curr_1605_; uint8_t v___x_1606_; 
v_i_1604_ = lean_string_utf8_next(v_inputString_1587_, v_i_1601_);
v_curr_1605_ = lean_string_utf8_get(v_inputString_1587_, v_i_1604_);
v___x_1606_ = lean_uint32_dec_eq(v_curr_1605_, v___x_1597_);
if (v___x_1606_ == 0)
{
uint32_t v___x_1607_; uint8_t v___x_1608_; 
v___x_1607_ = 33;
v___x_1608_ = lean_uint32_dec_eq(v_curr_1605_, v___x_1607_);
if (v___x_1608_ == 0)
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; 
v___x_1609_ = lean_unsigned_to_nat(1u);
v___x_1610_ = lean_box(v___x_1608_);
v___x_1611_ = lean_alloc_closure((void*)(l_Lean_Parser_finishCommentBlock___boxed), 4, 2);
lean_closure_set(v___x_1611_, 0, v___x_1610_);
lean_closure_set(v___x_1611_, 1, v___x_1609_);
v___x_1612_ = lean_alloc_closure((void*)(l_Lean_Parser_whitespace), 2, 0);
v___x_1613_ = l_Lean_Parser_ParserState_next(v_s_1580_, v_c_1579_, v_i_1604_);
lean_dec(v_i_1604_);
v___x_1614_ = l_Lean_Parser_andthenFn(v___x_1611_, v___x_1612_, v_c_1579_, v___x_1613_);
return v___x_1614_;
}
else
{
lean_dec(v_i_1604_);
lean_dec_ref(v_c_1579_);
return v_s_1580_;
}
}
else
{
lean_dec(v_i_1604_);
lean_dec_ref(v_c_1579_);
return v_s_1580_;
}
}
}
}
else
{
lean_object* v_i_1615_; uint32_t v_curr_1616_; uint8_t v___x_1617_; 
v_i_1615_ = lean_string_utf8_next_fast(v_inputString_1587_, v_pos_1581_);
v_curr_1616_ = lean_string_utf8_get(v_inputString_1587_, v_i_1615_);
v___x_1617_ = lean_uint32_dec_eq(v_curr_1616_, v___x_1597_);
if (v___x_1617_ == 0)
{
lean_dec_ref(v_c_1579_);
return v_s_1580_;
}
else
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; 
v___x_1618_ = ((lean_object*)(l_Lean_Parser_whitespace___closed__1));
v___x_1619_ = lean_alloc_closure((void*)(l_Lean_Parser_whitespace), 2, 0);
v___x_1620_ = l_Lean_Parser_ParserState_next(v_s_1580_, v_c_1579_, v_i_1615_);
v___x_1621_ = l_Lean_Parser_andthenFn(v___x_1618_, v___x_1619_, v_c_1579_, v___x_1620_);
return v___x_1621_;
}
}
}
else
{
lean_inc(v_pos_1581_);
goto v___jp_1582_;
}
}
else
{
lean_inc(v_pos_1581_);
goto v___jp_1582_;
}
}
else
{
lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; 
lean_dec_ref(v_c_1579_);
v___x_1622_ = ((lean_object*)(l_Lean_Parser_whitespace___closed__2));
v___x_1623_ = lean_box(0);
v___x_1624_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1580_, v___x_1622_, v___x_1623_, v___x_1590_);
return v___x_1624_;
}
}
else
{
lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; 
lean_dec_ref(v_c_1579_);
v___x_1625_ = ((lean_object*)(l_Lean_Parser_whitespace___closed__3));
v___x_1626_ = lean_box(0);
v___x_1627_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1580_, v___x_1625_, v___x_1626_, v___x_1586_);
return v___x_1627_;
}
}
else
{
lean_dec_ref(v_c_1579_);
return v_s_1580_;
}
v___jp_1582_:
{
lean_object* v___x_1583_; 
v___x_1583_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1580_, v_c_1579_, v_pos_1581_);
lean_dec(v_pos_1581_);
v_s_1580_ = v___x_1583_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_mkEmptySubstringAt(lean_object* v_c_1628_, lean_object* v_p_1629_){
_start:
{
lean_object* v_toInputContext_1630_; lean_object* v_inputString_1631_; lean_object* v_endPos_1632_; uint8_t v___x_1633_; 
v_toInputContext_1630_ = lean_ctor_get(v_c_1628_, 0);
v_inputString_1631_ = lean_ctor_get(v_toInputContext_1630_, 0);
v_endPos_1632_ = lean_ctor_get(v_toInputContext_1630_, 3);
v___x_1633_ = lean_nat_dec_le(v_p_1629_, v_endPos_1632_);
if (v___x_1633_ == 0)
{
lean_object* v___x_1634_; 
lean_inc(v_endPos_1632_);
lean_inc_ref(v_inputString_1631_);
v___x_1634_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1634_, 0, v_inputString_1631_);
lean_ctor_set(v___x_1634_, 1, v_p_1629_);
lean_ctor_set(v___x_1634_, 2, v_endPos_1632_);
return v___x_1634_;
}
else
{
lean_object* v___x_1635_; 
lean_inc(v_p_1629_);
lean_inc_ref(v_inputString_1631_);
v___x_1635_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1635_, 0, v_inputString_1631_);
lean_ctor_set(v___x_1635_, 1, v_p_1629_);
lean_ctor_set(v___x_1635_, 2, v_p_1629_);
return v___x_1635_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_mkEmptySubstringAt___boxed(lean_object* v_c_1636_, lean_object* v_p_1637_){
_start:
{
lean_object* v_res_1638_; 
v_res_1638_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1636_, v_p_1637_);
lean_dec_ref(v_c_1636_);
return v_res_1638_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux(lean_object* v_startPos_1639_, uint8_t v_trailingWs_1640_, lean_object* v_c_1641_, lean_object* v_s_1642_){
_start:
{
lean_object* v_toInputContext_1643_; lean_object* v_pos_1644_; lean_object* v_inputString_1645_; lean_object* v_endPos_1646_; lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1674_; 
v_toInputContext_1643_ = lean_ctor_get(v_c_1641_, 0);
lean_inc_ref(v_toInputContext_1643_);
v_pos_1644_ = lean_ctor_get(v_s_1642_, 2);
v_inputString_1645_ = lean_ctor_get(v_toInputContext_1643_, 0);
v_endPos_1646_ = lean_ctor_get(v_toInputContext_1643_, 3);
v_isSharedCheck_1674_ = !lean_is_exclusive(v_toInputContext_1643_);
if (v_isSharedCheck_1674_ == 0)
{
lean_object* v_unused_1675_; lean_object* v_unused_1676_; 
v_unused_1675_ = lean_ctor_get(v_toInputContext_1643_, 2);
lean_dec(v_unused_1675_);
v_unused_1676_ = lean_ctor_get(v_toInputContext_1643_, 1);
lean_dec(v_unused_1676_);
v___x_1648_ = v_toInputContext_1643_;
v_isShared_1649_ = v_isSharedCheck_1674_;
goto v_resetjp_1647_;
}
else
{
lean_inc(v_endPos_1646_);
lean_inc(v_inputString_1645_);
lean_dec(v_toInputContext_1643_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1674_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v_leading_1650_; lean_object* v_val_1651_; 
lean_inc(v_startPos_1639_);
v_leading_1650_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1641_, v_startPos_1639_);
v_val_1651_ = lean_string_utf8_extract(v_inputString_1645_, v_startPos_1639_, v_pos_1644_);
if (v_trailingWs_1640_ == 0)
{
lean_object* v_trailing_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1656_; 
lean_dec(v_endPos_1646_);
lean_dec_ref(v_inputString_1645_);
lean_inc(v_pos_1644_);
v_trailing_1652_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1641_, v_pos_1644_);
lean_dec_ref(v_c_1641_);
v___x_1653_ = lean_string_utf8_byte_size(v_val_1651_);
v___x_1654_ = lean_nat_add(v_startPos_1639_, v___x_1653_);
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 3, v___x_1654_);
lean_ctor_set(v___x_1648_, 2, v_trailing_1652_);
lean_ctor_set(v___x_1648_, 1, v_startPos_1639_);
lean_ctor_set(v___x_1648_, 0, v_leading_1650_);
v___x_1656_ = v___x_1648_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1659_; 
v_reuseFailAlloc_1659_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1659_, 0, v_leading_1650_);
lean_ctor_set(v_reuseFailAlloc_1659_, 1, v_startPos_1639_);
lean_ctor_set(v_reuseFailAlloc_1659_, 2, v_trailing_1652_);
lean_ctor_set(v_reuseFailAlloc_1659_, 3, v___x_1654_);
v___x_1656_ = v_reuseFailAlloc_1659_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
lean_object* v_atom_1657_; lean_object* v___x_1658_; 
v_atom_1657_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_1657_, 0, v___x_1656_);
lean_ctor_set(v_atom_1657_, 1, v_val_1651_);
v___x_1658_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1642_, v_atom_1657_);
return v___x_1658_;
}
}
else
{
lean_object* v_s_1660_; lean_object* v___y_1662_; lean_object* v_pos_1670_; uint8_t v___x_1671_; 
lean_inc(v_pos_1644_);
v_s_1660_ = l_Lean_Parser_whitespace(v_c_1641_, v_s_1642_);
v_pos_1670_ = lean_ctor_get(v_s_1660_, 2);
v___x_1671_ = lean_nat_dec_le(v_pos_1670_, v_endPos_1646_);
if (v___x_1671_ == 0)
{
lean_object* v___x_1672_; 
v___x_1672_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1672_, 0, v_inputString_1645_);
lean_ctor_set(v___x_1672_, 1, v_pos_1644_);
lean_ctor_set(v___x_1672_, 2, v_endPos_1646_);
v___y_1662_ = v___x_1672_;
goto v___jp_1661_;
}
else
{
lean_object* v___x_1673_; 
lean_dec(v_endPos_1646_);
lean_inc(v_pos_1670_);
v___x_1673_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1673_, 0, v_inputString_1645_);
lean_ctor_set(v___x_1673_, 1, v_pos_1644_);
lean_ctor_set(v___x_1673_, 2, v_pos_1670_);
v___y_1662_ = v___x_1673_;
goto v___jp_1661_;
}
v___jp_1661_:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1666_; 
v___x_1663_ = lean_string_utf8_byte_size(v_val_1651_);
v___x_1664_ = lean_nat_add(v_startPos_1639_, v___x_1663_);
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 3, v___x_1664_);
lean_ctor_set(v___x_1648_, 2, v___y_1662_);
lean_ctor_set(v___x_1648_, 1, v_startPos_1639_);
lean_ctor_set(v___x_1648_, 0, v_leading_1650_);
v___x_1666_ = v___x_1648_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v_leading_1650_);
lean_ctor_set(v_reuseFailAlloc_1669_, 1, v_startPos_1639_);
lean_ctor_set(v_reuseFailAlloc_1669_, 2, v___y_1662_);
lean_ctor_set(v_reuseFailAlloc_1669_, 3, v___x_1664_);
v___x_1666_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
lean_object* v_atom_1667_; lean_object* v___x_1668_; 
v_atom_1667_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_1667_, 0, v___x_1666_);
lean_ctor_set(v_atom_1667_, 1, v_val_1651_);
v___x_1668_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1660_, v_atom_1667_);
return v___x_1668_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux___boxed(lean_object* v_startPos_1677_, lean_object* v_trailingWs_1678_, lean_object* v_c_1679_, lean_object* v_s_1680_){
_start:
{
uint8_t v_trailingWs_boxed_1681_; lean_object* v_res_1682_; 
v_trailingWs_boxed_1681_ = lean_unbox(v_trailingWs_1678_);
v_res_1682_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux(v_startPos_1677_, v_trailingWs_boxed_1681_, v_c_1679_, v_s_1680_);
return v_res_1682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawFn(lean_object* v_p_1683_, uint8_t v_trailingWs_1684_, lean_object* v_c_1685_, lean_object* v_s_1686_){
_start:
{
lean_object* v_pos_1687_; lean_object* v_s_1688_; lean_object* v_errorMsg_1689_; lean_object* v___x_1690_; uint8_t v___x_1691_; 
v_pos_1687_ = lean_ctor_get(v_s_1686_, 2);
lean_inc(v_pos_1687_);
lean_inc_ref(v_c_1685_);
v_s_1688_ = lean_apply_2(v_p_1683_, v_c_1685_, v_s_1686_);
v_errorMsg_1689_ = lean_ctor_get(v_s_1688_, 4);
lean_inc(v_errorMsg_1689_);
v___x_1690_ = lean_box(0);
v___x_1691_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1689_, v___x_1690_);
lean_dec(v_errorMsg_1689_);
if (v___x_1691_ == 0)
{
lean_dec(v_pos_1687_);
lean_dec_ref(v_c_1685_);
return v_s_1688_;
}
else
{
lean_object* v___x_1692_; 
v___x_1692_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux(v_pos_1687_, v_trailingWs_1684_, v_c_1685_, v_s_1688_);
return v___x_1692_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawFn___boxed(lean_object* v_p_1693_, lean_object* v_trailingWs_1694_, lean_object* v_c_1695_, lean_object* v_s_1696_){
_start:
{
uint8_t v_trailingWs_boxed_1697_; lean_object* v_res_1698_; 
v_trailingWs_boxed_1697_ = lean_unbox(v_trailingWs_1694_);
v_res_1698_ = l_Lean_Parser_rawFn(v_p_1693_, v_trailingWs_boxed_1697_, v_c_1695_, v_s_1696_);
return v_res_1698_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_chFn___lam__0(uint32_t v_c_1699_, uint32_t v_d_1700_){
_start:
{
uint8_t v___x_1701_; 
v___x_1701_ = lean_uint32_dec_eq(v_c_1699_, v_d_1700_);
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_chFn___lam__0___boxed(lean_object* v_c_1702_, lean_object* v_d_1703_){
_start:
{
uint32_t v_c_boxed_1704_; uint32_t v_d_boxed_1705_; uint8_t v_res_1706_; lean_object* v_r_1707_; 
v_c_boxed_1704_ = lean_unbox_uint32(v_c_1702_);
lean_dec(v_c_1702_);
v_d_boxed_1705_ = lean_unbox_uint32(v_d_1703_);
lean_dec(v_d_1703_);
v_res_1706_ = l_Lean_Parser_chFn___lam__0(v_c_boxed_1704_, v_d_boxed_1705_);
v_r_1707_ = lean_box(v_res_1706_);
return v_r_1707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_chFn(uint32_t v_c_1710_, uint8_t v_trailingWs_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_){
_start:
{
lean_object* v___x_1714_; lean_object* v___f_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v___x_1714_ = lean_box_uint32(v_c_1710_);
v___f_1715_ = lean_alloc_closure((void*)(l_Lean_Parser_chFn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1715_, 0, v___x_1714_);
v___x_1716_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_1717_ = ((lean_object*)(l_Lean_Parser_chFn___closed__1));
v___x_1718_ = lean_string_push(v___x_1717_, v_c_1710_);
v___x_1719_ = lean_string_append(v___x_1716_, v___x_1718_);
lean_dec_ref(v___x_1718_);
v___x_1720_ = lean_string_append(v___x_1719_, v___x_1716_);
v___x_1721_ = lean_alloc_closure((void*)(l_Lean_Parser_satisfyFn___boxed), 4, 2);
lean_closure_set(v___x_1721_, 0, v___f_1715_);
lean_closure_set(v___x_1721_, 1, v___x_1720_);
v___x_1722_ = l_Lean_Parser_rawFn(v___x_1721_, v_trailingWs_1711_, v_a_1712_, v_a_1713_);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_chFn___boxed(lean_object* v_c_1723_, lean_object* v_trailingWs_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_){
_start:
{
uint32_t v_c_boxed_1727_; uint8_t v_trailingWs_boxed_1728_; lean_object* v_res_1729_; 
v_c_boxed_1727_ = lean_unbox_uint32(v_c_1723_);
lean_dec(v_c_1723_);
v_trailingWs_boxed_1728_ = lean_unbox(v_trailingWs_1724_);
v_res_1729_ = l_Lean_Parser_chFn(v_c_boxed_1727_, v_trailingWs_boxed_1728_, v_a_1725_, v_a_1726_);
return v_res_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawCh(uint32_t v_c_1730_, uint8_t v_trailingWs_1731_){
_start:
{
lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; 
v___x_1732_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_1733_ = lean_box_uint32(v_c_1730_);
v___x_1734_ = lean_box(v_trailingWs_1731_);
v___x_1735_ = lean_alloc_closure((void*)(l_Lean_Parser_chFn___boxed), 4, 2);
lean_closure_set(v___x_1735_, 0, v___x_1733_);
lean_closure_set(v___x_1735_, 1, v___x_1734_);
v___x_1736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1736_, 0, v___x_1732_);
lean_ctor_set(v___x_1736_, 1, v___x_1735_);
return v___x_1736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawCh___boxed(lean_object* v_c_1737_, lean_object* v_trailingWs_1738_){
_start:
{
uint32_t v_c_boxed_1739_; uint8_t v_trailingWs_boxed_1740_; lean_object* v_res_1741_; 
v_c_boxed_1739_ = lean_unbox_uint32(v_c_1737_);
lean_dec(v_c_1737_);
v_trailingWs_boxed_1740_ = lean_unbox(v_trailingWs_1738_);
v_res_1741_ = l_Lean_Parser_rawCh(v_c_boxed_1739_, v_trailingWs_boxed_1740_);
return v_res_1741_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexDigitFn(lean_object* v_c_1743_, lean_object* v_s_1744_){
_start:
{
lean_object* v_pos_1745_; lean_object* v_toInputContext_1746_; uint8_t v___x_1747_; 
v_pos_1745_ = lean_ctor_get(v_s_1744_, 2);
v_toInputContext_1746_ = lean_ctor_get(v_c_1743_, 0);
v___x_1747_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1746_, v_pos_1745_);
if (v___x_1747_ == 0)
{
lean_object* v_inputString_1748_; uint8_t v___x_1749_; uint32_t v_curr_1754_; lean_object* v_i_1755_; uint32_t v___x_1768_; uint8_t v___x_1769_; 
v_inputString_1748_ = lean_ctor_get(v_toInputContext_1746_, 0);
v___x_1749_ = 1;
v_curr_1754_ = lean_string_utf8_get_fast(v_inputString_1748_, v_pos_1745_);
v_i_1755_ = lean_string_utf8_next_fast(v_inputString_1748_, v_pos_1745_);
v___x_1768_ = 48;
v___x_1769_ = lean_uint32_dec_le(v___x_1768_, v_curr_1754_);
if (v___x_1769_ == 0)
{
goto v___jp_1762_;
}
else
{
uint32_t v___x_1770_; uint8_t v___x_1771_; 
v___x_1770_ = 57;
v___x_1771_ = lean_uint32_dec_le(v_curr_1754_, v___x_1770_);
if (v___x_1771_ == 0)
{
goto v___jp_1762_;
}
else
{
lean_object* v___x_1772_; 
v___x_1772_ = l_Lean_Parser_ParserState_setPos(v_s_1744_, v_i_1755_);
return v___x_1772_;
}
}
v___jp_1750_:
{
lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; 
v___x_1751_ = ((lean_object*)(l_Lean_Parser_hexDigitFn___closed__0));
v___x_1752_ = lean_box(0);
v___x_1753_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1744_, v___x_1751_, v___x_1752_, v___x_1749_);
return v___x_1753_;
}
v___jp_1756_:
{
uint32_t v___x_1757_; uint8_t v___x_1758_; 
v___x_1757_ = 65;
v___x_1758_ = lean_uint32_dec_le(v___x_1757_, v_curr_1754_);
if (v___x_1758_ == 0)
{
goto v___jp_1750_;
}
else
{
uint32_t v___x_1759_; uint8_t v___x_1760_; 
v___x_1759_ = 70;
v___x_1760_ = lean_uint32_dec_le(v_curr_1754_, v___x_1759_);
if (v___x_1760_ == 0)
{
goto v___jp_1750_;
}
else
{
lean_object* v___x_1761_; 
v___x_1761_ = l_Lean_Parser_ParserState_setPos(v_s_1744_, v_i_1755_);
return v___x_1761_;
}
}
}
v___jp_1762_:
{
uint32_t v___x_1763_; uint8_t v___x_1764_; 
v___x_1763_ = 97;
v___x_1764_ = lean_uint32_dec_le(v___x_1763_, v_curr_1754_);
if (v___x_1764_ == 0)
{
goto v___jp_1756_;
}
else
{
uint32_t v___x_1765_; uint8_t v___x_1766_; 
v___x_1765_ = 102;
v___x_1766_ = lean_uint32_dec_le(v_curr_1754_, v___x_1765_);
if (v___x_1766_ == 0)
{
goto v___jp_1756_;
}
else
{
lean_object* v___x_1767_; 
v___x_1767_ = l_Lean_Parser_ParserState_setPos(v_s_1744_, v_i_1755_);
return v___x_1767_;
}
}
}
}
else
{
lean_object* v___x_1773_; lean_object* v___x_1774_; 
v___x_1773_ = lean_box(0);
v___x_1774_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1744_, v___x_1773_);
return v___x_1774_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexDigitFn___boxed(lean_object* v_c_1775_, lean_object* v_s_1776_){
_start:
{
lean_object* v_res_1777_; 
v_res_1777_ = l_Lean_Parser_hexDigitFn(v_c_1775_, v_s_1776_);
lean_dec_ref(v_c_1775_);
return v_res_1777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_stringGapFn(uint8_t v_seenNewline_1780_, lean_object* v_c_1781_, lean_object* v_s_1782_){
_start:
{
lean_object* v_pos_1783_; lean_object* v_toInputContext_1787_; uint8_t v___x_1788_; 
v_pos_1783_ = lean_ctor_get(v_s_1782_, 2);
v_toInputContext_1787_ = lean_ctor_get(v_c_1781_, 0);
v___x_1788_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1787_, v_pos_1783_);
if (v___x_1788_ == 0)
{
lean_object* v_inputString_1789_; uint8_t v___x_1790_; uint32_t v_curr_1791_; uint32_t v___x_1792_; uint8_t v___x_1793_; 
v_inputString_1789_ = lean_ctor_get(v_toInputContext_1787_, 0);
v___x_1790_ = 1;
v_curr_1791_ = lean_string_utf8_get_fast(v_inputString_1789_, v_pos_1783_);
v___x_1792_ = 10;
v___x_1793_ = lean_uint32_dec_eq(v_curr_1791_, v___x_1792_);
if (v___x_1793_ == 0)
{
uint32_t v___x_1794_; uint8_t v___x_1795_; 
v___x_1794_ = 32;
v___x_1795_ = lean_uint32_dec_eq(v_curr_1791_, v___x_1794_);
if (v___x_1795_ == 0)
{
uint32_t v___x_1796_; uint8_t v___x_1797_; 
v___x_1796_ = 9;
v___x_1797_ = lean_uint32_dec_eq(v_curr_1791_, v___x_1796_);
if (v___x_1797_ == 0)
{
uint32_t v___x_1798_; uint8_t v___x_1799_; 
v___x_1798_ = 13;
v___x_1799_ = lean_uint32_dec_eq(v_curr_1791_, v___x_1798_);
if (v___x_1799_ == 0)
{
if (v_seenNewline_1780_ == 0)
{
lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; 
v___x_1800_ = ((lean_object*)(l_Lean_Parser_stringGapFn___closed__0));
v___x_1801_ = lean_box(0);
v___x_1802_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1782_, v___x_1800_, v___x_1801_, v___x_1790_);
return v___x_1802_;
}
else
{
return v_s_1782_;
}
}
else
{
lean_inc(v_pos_1783_);
goto v___jp_1784_;
}
}
else
{
lean_inc(v_pos_1783_);
goto v___jp_1784_;
}
}
else
{
lean_inc(v_pos_1783_);
goto v___jp_1784_;
}
}
else
{
if (v_seenNewline_1780_ == 0)
{
lean_object* v___x_1803_; 
lean_inc(v_pos_1783_);
v___x_1803_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1782_, v_c_1781_, v_pos_1783_);
lean_dec(v_pos_1783_);
v_seenNewline_1780_ = v___x_1790_;
v_s_1782_ = v___x_1803_;
goto _start;
}
else
{
lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1805_ = ((lean_object*)(l_Lean_Parser_stringGapFn___closed__1));
v___x_1806_ = lean_box(0);
v___x_1807_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1782_, v___x_1805_, v___x_1806_, v___x_1790_);
return v___x_1807_;
}
}
}
else
{
return v_s_1782_;
}
v___jp_1784_:
{
lean_object* v___x_1785_; 
v___x_1785_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1782_, v_c_1781_, v_pos_1783_);
lean_dec(v_pos_1783_);
v_s_1782_ = v___x_1785_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_stringGapFn___boxed(lean_object* v_seenNewline_1808_, lean_object* v_c_1809_, lean_object* v_s_1810_){
_start:
{
uint8_t v_seenNewline_boxed_1811_; lean_object* v_res_1812_; 
v_seenNewline_boxed_1811_ = lean_unbox(v_seenNewline_1808_);
v_res_1812_ = l_Lean_Parser_stringGapFn(v_seenNewline_boxed_1811_, v_c_1809_, v_s_1810_);
lean_dec_ref(v_c_1809_);
return v_res_1812_;
}
}
static lean_object* _init_l_Lean_Parser_quotedCharCoreFn___closed__1(void){
_start:
{
lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1814_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
lean_inc_ref(v___x_1814_);
v___x_1815_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_1815_, 0, v___x_1814_);
lean_closure_set(v___x_1815_, 1, v___x_1814_);
return v___x_1815_;
}
}
static lean_object* _init_l_Lean_Parser_quotedCharCoreFn___closed__2(void){
_start:
{
lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; 
v___x_1816_ = lean_obj_once(&l_Lean_Parser_quotedCharCoreFn___closed__1, &l_Lean_Parser_quotedCharCoreFn___closed__1_once, _init_l_Lean_Parser_quotedCharCoreFn___closed__1);
v___x_1817_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
v___x_1818_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_1818_, 0, v___x_1817_);
lean_closure_set(v___x_1818_, 1, v___x_1816_);
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharCoreFn(lean_object* v_isQuotable_1819_, uint8_t v_inString_1820_, lean_object* v_c_1821_, lean_object* v_s_1822_){
_start:
{
lean_object* v_pos_1823_; lean_object* v_toInputContext_1824_; uint8_t v___x_1825_; 
v_pos_1823_ = lean_ctor_get(v_s_1822_, 2);
v_toInputContext_1824_ = lean_ctor_get(v_c_1821_, 0);
v___x_1825_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1824_, v_pos_1823_);
if (v___x_1825_ == 0)
{
lean_object* v_inputString_1826_; uint32_t v_curr_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; 
v_inputString_1826_ = lean_ctor_get(v_toInputContext_1824_, 0);
v_curr_1827_ = lean_string_utf8_get_fast(v_inputString_1826_, v_pos_1823_);
v___x_1828_ = lean_box_uint32(v_curr_1827_);
v___x_1829_ = lean_apply_1(v_isQuotable_1819_, v___x_1828_);
v___x_1830_ = lean_unbox(v___x_1829_);
if (v___x_1830_ == 0)
{
uint32_t v___x_1831_; uint8_t v___x_1832_; 
v___x_1831_ = 120;
v___x_1832_ = lean_uint32_dec_eq(v_curr_1827_, v___x_1831_);
if (v___x_1832_ == 0)
{
uint32_t v___x_1833_; uint8_t v___x_1834_; 
v___x_1833_ = 117;
v___x_1834_ = lean_uint32_dec_eq(v_curr_1827_, v___x_1833_);
if (v___x_1834_ == 0)
{
uint8_t v___x_1835_; 
v___x_1835_ = 1;
if (v_inString_1820_ == 0)
{
lean_dec_ref(v_c_1821_);
goto v___jp_1836_;
}
else
{
uint32_t v___x_1840_; uint8_t v___x_1841_; 
v___x_1840_ = 10;
v___x_1841_ = lean_uint32_dec_eq(v_curr_1827_, v___x_1840_);
if (v___x_1841_ == 0)
{
lean_dec_ref(v_c_1821_);
goto v___jp_1836_;
}
else
{
lean_object* v___x_1842_; 
v___x_1842_ = l_Lean_Parser_stringGapFn(v___x_1834_, v_c_1821_, v_s_1822_);
lean_dec_ref(v_c_1821_);
return v___x_1842_;
}
}
v___jp_1836_:
{
lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1837_ = ((lean_object*)(l_Lean_Parser_quotedCharCoreFn___closed__0));
v___x_1838_ = lean_box(0);
v___x_1839_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1822_, v___x_1837_, v___x_1838_, v___x_1835_);
return v___x_1839_;
}
}
else
{
lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; 
lean_inc(v_pos_1823_);
v___x_1843_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
v___x_1844_ = lean_obj_once(&l_Lean_Parser_quotedCharCoreFn___closed__2, &l_Lean_Parser_quotedCharCoreFn___closed__2_once, _init_l_Lean_Parser_quotedCharCoreFn___closed__2);
v___x_1845_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1822_, v_c_1821_, v_pos_1823_);
lean_dec(v_pos_1823_);
v___x_1846_ = l_Lean_Parser_andthenFn(v___x_1843_, v___x_1844_, v_c_1821_, v___x_1845_);
return v___x_1846_;
}
}
else
{
lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; 
lean_inc(v_pos_1823_);
v___x_1847_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
v___x_1848_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1822_, v_c_1821_, v_pos_1823_);
lean_dec(v_pos_1823_);
lean_inc_ref(v___x_1847_);
v___x_1849_ = l_Lean_Parser_andthenFn(v___x_1847_, v___x_1847_, v_c_1821_, v___x_1848_);
return v___x_1849_;
}
}
else
{
lean_object* v___x_1850_; 
lean_inc(v_pos_1823_);
v___x_1850_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1822_, v_c_1821_, v_pos_1823_);
lean_dec(v_pos_1823_);
lean_dec_ref(v_c_1821_);
return v___x_1850_;
}
}
else
{
lean_object* v___x_1851_; lean_object* v___x_1852_; 
lean_dec_ref(v_c_1821_);
lean_dec_ref(v_isQuotable_1819_);
v___x_1851_ = lean_box(0);
v___x_1852_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1822_, v___x_1851_);
return v___x_1852_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharCoreFn___boxed(lean_object* v_isQuotable_1853_, lean_object* v_inString_1854_, lean_object* v_c_1855_, lean_object* v_s_1856_){
_start:
{
uint8_t v_inString_boxed_1857_; lean_object* v_res_1858_; 
v_inString_boxed_1857_ = lean_unbox(v_inString_1854_);
v_res_1858_ = l_Lean_Parser_quotedCharCoreFn(v_isQuotable_1853_, v_inString_boxed_1857_, v_c_1855_, v_s_1856_);
return v_res_1858_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isQuotableCharDefault(uint32_t v_c_1859_){
_start:
{
uint32_t v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = 92;
v___x_1861_ = lean_uint32_dec_eq(v_c_1859_, v___x_1860_);
if (v___x_1861_ == 0)
{
uint32_t v___x_1862_; uint8_t v___x_1863_; 
v___x_1862_ = 34;
v___x_1863_ = lean_uint32_dec_eq(v_c_1859_, v___x_1862_);
if (v___x_1863_ == 0)
{
uint32_t v___x_1864_; uint8_t v___x_1865_; 
v___x_1864_ = 39;
v___x_1865_ = lean_uint32_dec_eq(v_c_1859_, v___x_1864_);
if (v___x_1865_ == 0)
{
uint32_t v___x_1866_; uint8_t v___x_1867_; 
v___x_1866_ = 114;
v___x_1867_ = lean_uint32_dec_eq(v_c_1859_, v___x_1866_);
if (v___x_1867_ == 0)
{
uint32_t v___x_1868_; uint8_t v___x_1869_; 
v___x_1868_ = 110;
v___x_1869_ = lean_uint32_dec_eq(v_c_1859_, v___x_1868_);
if (v___x_1869_ == 0)
{
uint32_t v___x_1870_; uint8_t v___x_1871_; 
v___x_1870_ = 116;
v___x_1871_ = lean_uint32_dec_eq(v_c_1859_, v___x_1870_);
return v___x_1871_;
}
else
{
return v___x_1869_;
}
}
else
{
return v___x_1867_;
}
}
else
{
return v___x_1865_;
}
}
else
{
return v___x_1863_;
}
}
else
{
return v___x_1861_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isQuotableCharDefault___boxed(lean_object* v_c_1872_){
_start:
{
uint32_t v_c_boxed_1873_; uint8_t v_res_1874_; lean_object* v_r_1875_; 
v_c_boxed_1873_ = lean_unbox_uint32(v_c_1872_);
lean_dec(v_c_1872_);
v_res_1874_ = l_Lean_Parser_isQuotableCharDefault(v_c_boxed_1873_);
v_r_1875_ = lean_box(v_res_1874_);
return v_r_1875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharFn(lean_object* v_a_1877_, lean_object* v_a_1878_){
_start:
{
lean_object* v___x_1879_; uint8_t v___x_1880_; lean_object* v___x_1881_; 
v___x_1879_ = ((lean_object*)(l_Lean_Parser_quotedCharFn___closed__0));
v___x_1880_ = 0;
v___x_1881_ = l_Lean_Parser_quotedCharCoreFn(v___x_1879_, v___x_1880_, v_a_1877_, v_a_1878_);
return v___x_1881_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedStringFn(lean_object* v_a_1882_, lean_object* v_a_1883_){
_start:
{
lean_object* v___x_1884_; uint8_t v___x_1885_; lean_object* v___x_1886_; 
v___x_1884_ = ((lean_object*)(l_Lean_Parser_quotedCharFn___closed__0));
v___x_1885_ = 1;
v___x_1886_ = l_Lean_Parser_quotedCharCoreFn(v___x_1884_, v___x_1885_, v_a_1882_, v_a_1883_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkNodeToken(lean_object* v_n_1887_, lean_object* v_startPos_1888_, uint8_t v_includeWhitespace_1889_, lean_object* v_c_1890_, lean_object* v_s_1891_){
_start:
{
lean_object* v_pos_1892_; lean_object* v_errorMsg_1893_; lean_object* v___x_1894_; uint8_t v___x_1895_; 
v_pos_1892_ = lean_ctor_get(v_s_1891_, 2);
v_errorMsg_1893_ = lean_ctor_get(v_s_1891_, 4);
v___x_1894_ = lean_box(0);
v___x_1895_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1893_, v___x_1894_);
if (v___x_1895_ == 0)
{
lean_dec_ref(v_c_1890_);
lean_dec(v_startPos_1888_);
lean_dec(v_n_1887_);
return v_s_1891_;
}
else
{
lean_object* v_toInputContext_1896_; lean_object* v_inputString_1897_; lean_object* v_endPos_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1920_; 
lean_inc(v_pos_1892_);
v_toInputContext_1896_ = lean_ctor_get(v_c_1890_, 0);
lean_inc_ref(v_toInputContext_1896_);
v_inputString_1897_ = lean_ctor_get(v_toInputContext_1896_, 0);
v_endPos_1898_ = lean_ctor_get(v_toInputContext_1896_, 3);
v_isSharedCheck_1920_ = !lean_is_exclusive(v_toInputContext_1896_);
if (v_isSharedCheck_1920_ == 0)
{
lean_object* v_unused_1921_; lean_object* v_unused_1922_; 
v_unused_1921_ = lean_ctor_get(v_toInputContext_1896_, 2);
lean_dec(v_unused_1921_);
v_unused_1922_ = lean_ctor_get(v_toInputContext_1896_, 1);
lean_dec(v_unused_1922_);
v___x_1900_ = v_toInputContext_1896_;
v_isShared_1901_ = v_isSharedCheck_1920_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_endPos_1898_);
lean_inc(v_inputString_1897_);
lean_dec(v_toInputContext_1896_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1920_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v_leading_1902_; lean_object* v_val_1903_; lean_object* v___y_1905_; lean_object* v___y_1906_; lean_object* v___y_1913_; lean_object* v_pos_1914_; 
lean_inc(v_startPos_1888_);
v_leading_1902_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1890_, v_startPos_1888_);
v_val_1903_ = lean_string_utf8_extract(v_inputString_1897_, v_startPos_1888_, v_pos_1892_);
if (v_includeWhitespace_1889_ == 0)
{
lean_dec_ref(v_c_1890_);
lean_inc(v_pos_1892_);
v___y_1913_ = v_s_1891_;
v_pos_1914_ = v_pos_1892_;
goto v___jp_1912_;
}
else
{
lean_object* v___x_1918_; lean_object* v_pos_1919_; 
v___x_1918_ = l_Lean_Parser_whitespace(v_c_1890_, v_s_1891_);
v_pos_1919_ = lean_ctor_get(v___x_1918_, 2);
lean_inc(v_pos_1919_);
v___y_1913_ = v___x_1918_;
v_pos_1914_ = v_pos_1919_;
goto v___jp_1912_;
}
v___jp_1904_:
{
lean_object* v_info_1908_; 
if (v_isShared_1901_ == 0)
{
lean_ctor_set(v___x_1900_, 3, v_pos_1892_);
lean_ctor_set(v___x_1900_, 2, v___y_1906_);
lean_ctor_set(v___x_1900_, 1, v_startPos_1888_);
lean_ctor_set(v___x_1900_, 0, v_leading_1902_);
v_info_1908_ = v___x_1900_;
goto v_reusejp_1907_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v_leading_1902_);
lean_ctor_set(v_reuseFailAlloc_1911_, 1, v_startPos_1888_);
lean_ctor_set(v_reuseFailAlloc_1911_, 2, v___y_1906_);
lean_ctor_set(v_reuseFailAlloc_1911_, 3, v_pos_1892_);
v_info_1908_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1907_;
}
v_reusejp_1907_:
{
lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1909_ = l_Lean_Syntax_mkLit(v_n_1887_, v_val_1903_, v_info_1908_);
v___x_1910_ = l_Lean_Parser_ParserState_pushSyntax(v___y_1905_, v___x_1909_);
return v___x_1910_;
}
}
v___jp_1912_:
{
uint8_t v___x_1915_; 
v___x_1915_ = lean_nat_dec_le(v_pos_1914_, v_endPos_1898_);
if (v___x_1915_ == 0)
{
lean_object* v___x_1916_; 
lean_dec(v_pos_1914_);
lean_inc(v_pos_1892_);
v___x_1916_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1916_, 0, v_inputString_1897_);
lean_ctor_set(v___x_1916_, 1, v_pos_1892_);
lean_ctor_set(v___x_1916_, 2, v_endPos_1898_);
v___y_1905_ = v___y_1913_;
v___y_1906_ = v___x_1916_;
goto v___jp_1904_;
}
else
{
lean_object* v___x_1917_; 
lean_dec(v_endPos_1898_);
lean_inc(v_pos_1892_);
v___x_1917_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1917_, 0, v_inputString_1897_);
lean_ctor_set(v___x_1917_, 1, v_pos_1892_);
lean_ctor_set(v___x_1917_, 2, v_pos_1914_);
v___y_1905_ = v___y_1913_;
v___y_1906_ = v___x_1917_;
goto v___jp_1904_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkNodeToken___boxed(lean_object* v_n_1923_, lean_object* v_startPos_1924_, lean_object* v_includeWhitespace_1925_, lean_object* v_c_1926_, lean_object* v_s_1927_){
_start:
{
uint8_t v_includeWhitespace_boxed_1928_; lean_object* v_res_1929_; 
v_includeWhitespace_boxed_1928_ = lean_unbox(v_includeWhitespace_1925_);
v_res_1929_ = l_Lean_Parser_mkNodeToken(v_n_1923_, v_startPos_1924_, v_includeWhitespace_boxed_1928_, v_c_1926_, v_s_1927_);
return v_res_1929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_charLitFnAux(lean_object* v_startPos_1934_, lean_object* v_c_1935_, lean_object* v_s_1936_){
_start:
{
lean_object* v_pos_1937_; lean_object* v_toInputContext_1938_; uint8_t v___x_1939_; 
v_pos_1937_ = lean_ctor_get(v_s_1936_, 2);
v_toInputContext_1938_ = lean_ctor_get(v_c_1935_, 0);
v___x_1939_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1938_, v_pos_1937_);
if (v___x_1939_ == 0)
{
lean_object* v_inputString_1940_; uint8_t v___x_1941_; lean_object* v___y_1943_; uint32_t v_curr_1958_; lean_object* v___x_1959_; lean_object* v_s_1960_; uint32_t v___x_1961_; uint8_t v___x_1962_; 
v_inputString_1940_ = lean_ctor_get(v_toInputContext_1938_, 0);
v___x_1941_ = 1;
v_curr_1958_ = lean_string_utf8_get_fast(v_inputString_1940_, v_pos_1937_);
v___x_1959_ = lean_string_utf8_next_fast(v_inputString_1940_, v_pos_1937_);
v_s_1960_ = l_Lean_Parser_ParserState_setPos(v_s_1936_, v___x_1959_);
v___x_1961_ = 92;
v___x_1962_ = lean_uint32_dec_eq(v_curr_1958_, v___x_1961_);
if (v___x_1962_ == 0)
{
v___y_1943_ = v_s_1960_;
goto v___jp_1942_;
}
else
{
lean_object* v___x_1963_; 
lean_inc_ref(v_c_1935_);
v___x_1963_ = l_Lean_Parser_quotedCharFn(v_c_1935_, v_s_1960_);
v___y_1943_ = v___x_1963_;
goto v___jp_1942_;
}
v___jp_1942_:
{
lean_object* v_pos_1944_; lean_object* v_errorMsg_1945_; lean_object* v___x_1946_; uint8_t v___x_1947_; 
v_pos_1944_ = lean_ctor_get(v___y_1943_, 2);
v_errorMsg_1945_ = lean_ctor_get(v___y_1943_, 4);
v___x_1946_ = lean_box(0);
v___x_1947_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1945_, v___x_1946_);
if (v___x_1947_ == 0)
{
lean_dec_ref(v_c_1935_);
lean_dec(v_startPos_1934_);
return v___y_1943_;
}
else
{
uint32_t v_curr_1948_; lean_object* v___x_1949_; lean_object* v_s_1950_; uint32_t v___x_1951_; uint8_t v___x_1952_; 
v_curr_1948_ = lean_string_utf8_get(v_inputString_1940_, v_pos_1944_);
v___x_1949_ = lean_string_utf8_next(v_inputString_1940_, v_pos_1944_);
v_s_1950_ = l_Lean_Parser_ParserState_setPos(v___y_1943_, v___x_1949_);
v___x_1951_ = 39;
v___x_1952_ = lean_uint32_dec_eq(v_curr_1948_, v___x_1951_);
if (v___x_1952_ == 0)
{
lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; 
lean_dec_ref(v_c_1935_);
lean_dec(v_startPos_1934_);
v___x_1953_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__0));
v___x_1954_ = lean_box(0);
v___x_1955_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1950_, v___x_1953_, v___x_1954_, v___x_1941_);
return v___x_1955_;
}
else
{
lean_object* v___x_1956_; lean_object* v___x_1957_; 
v___x_1956_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__2));
v___x_1957_ = l_Lean_Parser_mkNodeToken(v___x_1956_, v_startPos_1934_, v___x_1941_, v_c_1935_, v_s_1950_);
return v___x_1957_;
}
}
}
}
else
{
lean_object* v___x_1964_; lean_object* v___x_1965_; 
lean_dec_ref(v_c_1935_);
lean_dec(v_startPos_1934_);
v___x_1964_ = lean_box(0);
v___x_1965_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1936_, v___x_1964_);
return v___x_1965_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFnAux___boxed(lean_object* v_startPos_1970_, lean_object* v_includeWhitespace_1971_, lean_object* v_c_1972_, lean_object* v_s_1973_){
_start:
{
uint8_t v_includeWhitespace_boxed_1974_; lean_object* v_res_1975_; 
v_includeWhitespace_boxed_1974_ = lean_unbox(v_includeWhitespace_1971_);
v_res_1975_ = l_Lean_Parser_strLitFnAux(v_startPos_1970_, v_includeWhitespace_boxed_1974_, v_c_1972_, v_s_1973_);
return v_res_1975_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFnAux(lean_object* v_startPos_1976_, uint8_t v_includeWhitespace_1977_, lean_object* v_c_1978_, lean_object* v_s_1979_){
_start:
{
lean_object* v_pos_1980_; lean_object* v_toInputContext_1981_; uint8_t v___x_1982_; 
v_pos_1980_ = lean_ctor_get(v_s_1979_, 2);
v_toInputContext_1981_ = lean_ctor_get(v_c_1978_, 0);
v___x_1982_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1981_, v_pos_1980_);
if (v___x_1982_ == 0)
{
lean_object* v_inputString_1983_; uint32_t v_curr_1984_; lean_object* v___x_1985_; lean_object* v_s_1986_; uint32_t v___x_1987_; uint8_t v___x_1988_; 
v_inputString_1983_ = lean_ctor_get(v_toInputContext_1981_, 0);
v_curr_1984_ = lean_string_utf8_get_fast(v_inputString_1983_, v_pos_1980_);
v___x_1985_ = lean_string_utf8_next_fast(v_inputString_1983_, v_pos_1980_);
v_s_1986_ = l_Lean_Parser_ParserState_setPos(v_s_1979_, v___x_1985_);
v___x_1987_ = 34;
v___x_1988_ = lean_uint32_dec_eq(v_curr_1984_, v___x_1987_);
if (v___x_1988_ == 0)
{
uint32_t v___x_1989_; uint8_t v___x_1990_; 
v___x_1989_ = 92;
v___x_1990_ = lean_uint32_dec_eq(v_curr_1984_, v___x_1989_);
if (v___x_1990_ == 0)
{
v_s_1979_ = v_s_1986_;
goto _start;
}
else
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1992_ = lean_alloc_closure((void*)(l_Lean_Parser_quotedStringFn), 2, 0);
v___x_1993_ = lean_box(v_includeWhitespace_1977_);
v___x_1994_ = lean_alloc_closure((void*)(l_Lean_Parser_strLitFnAux___boxed), 4, 2);
lean_closure_set(v___x_1994_, 0, v_startPos_1976_);
lean_closure_set(v___x_1994_, 1, v___x_1993_);
v___x_1995_ = l_Lean_Parser_andthenFn(v___x_1992_, v___x_1994_, v_c_1978_, v_s_1986_);
return v___x_1995_;
}
}
else
{
lean_object* v___x_1996_; lean_object* v___x_1997_; 
v___x_1996_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_1997_ = l_Lean_Parser_mkNodeToken(v___x_1996_, v_startPos_1976_, v_includeWhitespace_1977_, v_c_1978_, v_s_1986_);
return v___x_1997_;
}
}
else
{
lean_object* v___x_1998_; lean_object* v___x_1999_; 
lean_dec_ref(v_c_1978_);
v___x_1998_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__2));
v___x_1999_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_1979_, v___x_1998_, v_startPos_1976_);
return v___x_1999_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_byteStrLitFnAux(lean_object* v_startPos_2006_, lean_object* v_c_2007_, lean_object* v_s_2008_){
_start:
{
lean_object* v_pos_2009_; lean_object* v_toInputContext_2010_; uint8_t v___x_2011_; 
v_pos_2009_ = lean_ctor_get(v_s_2008_, 2);
v_toInputContext_2010_ = lean_ctor_get(v_c_2007_, 0);
v___x_2011_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2010_, v_pos_2009_);
if (v___x_2011_ == 0)
{
lean_object* v_inputString_2012_; uint8_t v___x_2013_; uint32_t v_curr_2014_; uint32_t v___x_2015_; uint8_t v___x_2016_; 
v_inputString_2012_ = lean_ctor_get(v_toInputContext_2010_, 0);
v___x_2013_ = 1;
v_curr_2014_ = lean_string_utf8_get_fast(v_inputString_2012_, v_pos_2009_);
v___x_2015_ = 34;
v___x_2016_ = lean_uint32_dec_eq(v_curr_2014_, v___x_2015_);
if (v___x_2016_ == 0)
{
uint32_t v___x_2017_; uint8_t v___x_2018_; 
v___x_2017_ = 92;
v___x_2018_ = lean_uint32_dec_eq(v_curr_2014_, v___x_2017_);
if (v___x_2018_ == 0)
{
lean_object* v___x_2019_; lean_object* v___x_2020_; uint8_t v___x_2021_; 
v___x_2019_ = lean_unsigned_to_nat(128u);
v___x_2020_ = lean_uint32_to_nat(v_curr_2014_);
v___x_2021_ = lean_nat_dec_le(v___x_2019_, v___x_2020_);
lean_dec(v___x_2020_);
if (v___x_2021_ == 0)
{
lean_object* v___x_2022_; 
lean_inc(v_pos_2009_);
v___x_2022_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2008_, v_c_2007_, v_pos_2009_);
lean_dec(v_pos_2009_);
v_s_2008_ = v___x_2022_;
goto _start;
}
else
{
lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; 
lean_dec_ref(v_c_2007_);
lean_dec(v_startPos_2006_);
v___x_2024_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__0));
v___x_2025_ = lean_box(0);
v___x_2026_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2008_, v___x_2024_, v___x_2025_, v___x_2013_);
return v___x_2026_;
}
}
else
{
lean_object* v_s_2027_; lean_object* v_pos_2028_; uint8_t v___x_2029_; 
lean_inc(v_pos_2009_);
v_s_2027_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2008_, v_c_2007_, v_pos_2009_);
lean_dec(v_pos_2009_);
v_pos_2028_ = lean_ctor_get(v_s_2027_, 2);
v___x_2029_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2010_, v_pos_2028_);
if (v___x_2029_ == 0)
{
uint32_t v___x_2030_; uint32_t v___x_2031_; uint8_t v___x_2032_; 
v___x_2030_ = lean_string_utf8_get_fast(v_inputString_2012_, v_pos_2028_);
v___x_2031_ = 117;
v___x_2032_ = lean_uint32_dec_eq(v___x_2030_, v___x_2031_);
if (v___x_2032_ == 0)
{
lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
v___x_2033_ = lean_alloc_closure((void*)(l_Lean_Parser_quotedStringFn), 2, 0);
v___x_2034_ = lean_alloc_closure((void*)(l_Lean_Parser_byteStrLitFnAux), 3, 1);
lean_closure_set(v___x_2034_, 0, v_startPos_2006_);
v___x_2035_ = l_Lean_Parser_andthenFn(v___x_2033_, v___x_2034_, v_c_2007_, v_s_2027_);
return v___x_2035_;
}
else
{
lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; 
lean_dec_ref(v_c_2007_);
lean_dec(v_startPos_2006_);
v___x_2036_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__1));
v___x_2037_ = lean_box(0);
v___x_2038_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2027_, v___x_2036_, v___x_2037_, v___x_2013_);
return v___x_2038_;
}
}
else
{
lean_object* v___x_2039_; lean_object* v___x_2040_; 
lean_dec_ref(v_c_2007_);
lean_dec(v_startPos_2006_);
v___x_2039_ = lean_box(0);
v___x_2040_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2027_, v___x_2039_);
return v___x_2040_;
}
}
}
else
{
lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; 
lean_inc(v_pos_2009_);
v___x_2041_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__3));
v___x_2042_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2008_, v_c_2007_, v_pos_2009_);
lean_dec(v_pos_2009_);
v___x_2043_ = l_Lean_Parser_mkNodeToken(v___x_2041_, v_startPos_2006_, v___x_2013_, v_c_2007_, v___x_2042_);
return v___x_2043_;
}
}
else
{
lean_object* v___x_2044_; lean_object* v___x_2045_; 
lean_dec_ref(v_c_2007_);
v___x_2044_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__4));
v___x_2045_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_2008_, v___x_2044_, v_startPos_2006_);
return v___x_2045_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isRawStrLitStart(lean_object* v_c_2046_, lean_object* v_i_2047_){
_start:
{
lean_object* v_toInputContext_2048_; uint8_t v___x_2049_; 
v_toInputContext_2048_ = lean_ctor_get(v_c_2046_, 0);
v___x_2049_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2048_, v_i_2047_);
if (v___x_2049_ == 0)
{
lean_object* v_inputString_2050_; uint32_t v_curr_2051_; uint32_t v___x_2052_; uint8_t v___x_2053_; 
v_inputString_2050_ = lean_ctor_get(v_toInputContext_2048_, 0);
v_curr_2051_ = lean_string_utf8_get_fast(v_inputString_2050_, v_i_2047_);
v___x_2052_ = 35;
v___x_2053_ = lean_uint32_dec_eq(v_curr_2051_, v___x_2052_);
if (v___x_2053_ == 0)
{
uint32_t v___x_2054_; uint8_t v___x_2055_; 
lean_dec(v_i_2047_);
v___x_2054_ = 34;
v___x_2055_ = lean_uint32_dec_eq(v_curr_2051_, v___x_2054_);
return v___x_2055_;
}
else
{
lean_object* v___x_2056_; 
v___x_2056_ = lean_string_utf8_next_fast(v_inputString_2050_, v_i_2047_);
lean_dec(v_i_2047_);
v_i_2047_ = v___x_2056_;
goto _start;
}
}
else
{
uint8_t v___x_2058_; 
lean_dec(v_i_2047_);
v___x_2058_ = 0;
return v___x_2058_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isRawStrLitStart___boxed(lean_object* v_c_2059_, lean_object* v_i_2060_){
_start:
{
uint8_t v_res_2061_; lean_object* v_r_2062_; 
v_res_2061_ = l_Lean_Parser_isRawStrLitStart(v_c_2059_, v_i_2060_);
lean_dec_ref(v_c_2059_);
v_r_2062_ = lean_box(v_res_2061_);
return v_r_2062_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(lean_object* v_startPos_2064_, lean_object* v_s_2065_){
_start:
{
lean_object* v___x_2066_; lean_object* v___x_2067_; 
v___x_2066_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated___closed__0));
v___x_2067_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_2065_, v___x_2066_, v_startPos_2064_);
return v___x_2067_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState(lean_object* v_startPos_2068_, lean_object* v_num_2069_, lean_object* v_closingNum_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_){
_start:
{
lean_object* v_pos_2073_; lean_object* v_toInputContext_2074_; uint8_t v___x_2075_; 
v_pos_2073_ = lean_ctor_get(v_a_2072_, 2);
v_toInputContext_2074_ = lean_ctor_get(v_a_2071_, 0);
v___x_2075_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2074_, v_pos_2073_);
if (v___x_2075_ == 0)
{
lean_object* v_inputString_2076_; uint32_t v_curr_2077_; lean_object* v___x_2078_; lean_object* v_s_2079_; uint32_t v___x_2080_; uint8_t v___x_2081_; 
v_inputString_2076_ = lean_ctor_get(v_toInputContext_2074_, 0);
v_curr_2077_ = lean_string_utf8_get_fast(v_inputString_2076_, v_pos_2073_);
v___x_2078_ = lean_string_utf8_next_fast(v_inputString_2076_, v_pos_2073_);
v_s_2079_ = l_Lean_Parser_ParserState_setPos(v_a_2072_, v___x_2078_);
v___x_2080_ = 35;
v___x_2081_ = lean_uint32_dec_eq(v_curr_2077_, v___x_2080_);
if (v___x_2081_ == 0)
{
uint32_t v___x_2082_; uint8_t v___x_2083_; 
lean_dec(v_closingNum_2070_);
v___x_2082_ = 34;
v___x_2083_ = lean_uint32_dec_eq(v_curr_2077_, v___x_2082_);
if (v___x_2083_ == 0)
{
lean_object* v___x_2084_; 
v___x_2084_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(v_startPos_2068_, v_num_2069_, v_a_2071_, v_s_2079_);
return v___x_2084_;
}
else
{
lean_object* v___x_2085_; 
v___x_2085_ = lean_unsigned_to_nat(0u);
v_closingNum_2070_ = v___x_2085_;
v_a_2072_ = v_s_2079_;
goto _start;
}
}
else
{
lean_object* v___x_2087_; lean_object* v___x_2088_; uint8_t v___x_2089_; 
v___x_2087_ = lean_unsigned_to_nat(1u);
v___x_2088_ = lean_nat_add(v_closingNum_2070_, v___x_2087_);
lean_dec(v_closingNum_2070_);
v___x_2089_ = lean_nat_dec_eq(v___x_2088_, v_num_2069_);
if (v___x_2089_ == 0)
{
v_closingNum_2070_ = v___x_2088_;
v_a_2072_ = v_s_2079_;
goto _start;
}
else
{
lean_object* v___x_2091_; lean_object* v___x_2092_; 
lean_dec(v___x_2088_);
v___x_2091_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_2092_ = l_Lean_Parser_mkNodeToken(v___x_2091_, v_startPos_2068_, v___x_2089_, v_a_2071_, v_s_2079_);
return v___x_2092_;
}
}
}
else
{
lean_object* v___x_2093_; 
lean_dec_ref(v_a_2071_);
lean_dec(v_closingNum_2070_);
v___x_2093_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2068_, v_a_2072_);
return v___x_2093_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(lean_object* v_startPos_2094_, lean_object* v_num_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_){
_start:
{
lean_object* v_pos_2098_; lean_object* v_toInputContext_2099_; uint8_t v___x_2100_; 
v_pos_2098_ = lean_ctor_get(v_a_2097_, 2);
v_toInputContext_2099_ = lean_ctor_get(v_a_2096_, 0);
v___x_2100_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2099_, v_pos_2098_);
if (v___x_2100_ == 0)
{
lean_object* v_inputString_2101_; uint32_t v_curr_2102_; lean_object* v___x_2103_; lean_object* v_s_2104_; uint32_t v___x_2105_; uint8_t v___x_2106_; 
v_inputString_2101_ = lean_ctor_get(v_toInputContext_2099_, 0);
v_curr_2102_ = lean_string_utf8_get_fast(v_inputString_2101_, v_pos_2098_);
v___x_2103_ = lean_string_utf8_next_fast(v_inputString_2101_, v_pos_2098_);
v_s_2104_ = l_Lean_Parser_ParserState_setPos(v_a_2097_, v___x_2103_);
v___x_2105_ = 34;
v___x_2106_ = lean_uint32_dec_eq(v_curr_2102_, v___x_2105_);
if (v___x_2106_ == 0)
{
v_a_2097_ = v_s_2104_;
goto _start;
}
else
{
lean_object* v___x_2108_; uint8_t v___x_2109_; 
v___x_2108_ = lean_unsigned_to_nat(0u);
v___x_2109_ = lean_nat_dec_eq(v_num_2095_, v___x_2108_);
if (v___x_2109_ == 0)
{
lean_object* v___x_2110_; 
v___x_2110_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState(v_startPos_2094_, v_num_2095_, v___x_2108_, v_a_2096_, v_s_2104_);
return v___x_2110_;
}
else
{
lean_object* v___x_2111_; lean_object* v___x_2112_; 
v___x_2111_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_2112_ = l_Lean_Parser_mkNodeToken(v___x_2111_, v_startPos_2094_, v___x_2109_, v_a_2096_, v_s_2104_);
return v___x_2112_;
}
}
}
else
{
lean_object* v___x_2113_; 
lean_dec_ref(v_a_2096_);
v___x_2113_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2094_, v_a_2097_);
return v___x_2113_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState___boxed(lean_object* v_startPos_2114_, lean_object* v_num_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_){
_start:
{
lean_object* v_res_2118_; 
v_res_2118_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(v_startPos_2114_, v_num_2115_, v_a_2116_, v_a_2117_);
lean_dec(v_num_2115_);
return v_res_2118_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState___boxed(lean_object* v_startPos_2119_, lean_object* v_num_2120_, lean_object* v_closingNum_2121_, lean_object* v_a_2122_, lean_object* v_a_2123_){
_start:
{
lean_object* v_res_2124_; 
v_res_2124_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState(v_startPos_2119_, v_num_2120_, v_closingNum_2121_, v_a_2122_, v_a_2123_);
lean_dec(v_num_2120_);
return v_res_2124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_initState(lean_object* v_startPos_2125_, lean_object* v_num_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_){
_start:
{
lean_object* v_pos_2129_; lean_object* v_toInputContext_2130_; uint8_t v___x_2131_; 
v_pos_2129_ = lean_ctor_get(v_a_2128_, 2);
v_toInputContext_2130_ = lean_ctor_get(v_a_2127_, 0);
v___x_2131_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2130_, v_pos_2129_);
if (v___x_2131_ == 0)
{
lean_object* v_inputString_2132_; uint32_t v_curr_2133_; lean_object* v___x_2134_; lean_object* v_s_2135_; uint32_t v___x_2136_; uint8_t v___x_2137_; 
v_inputString_2132_ = lean_ctor_get(v_toInputContext_2130_, 0);
v_curr_2133_ = lean_string_utf8_get_fast(v_inputString_2132_, v_pos_2129_);
v___x_2134_ = lean_string_utf8_next_fast(v_inputString_2132_, v_pos_2129_);
v_s_2135_ = l_Lean_Parser_ParserState_setPos(v_a_2128_, v___x_2134_);
v___x_2136_ = 35;
v___x_2137_ = lean_uint32_dec_eq(v_curr_2133_, v___x_2136_);
if (v___x_2137_ == 0)
{
uint32_t v___x_2138_; uint8_t v___x_2139_; 
v___x_2138_ = 34;
v___x_2139_ = lean_uint32_dec_eq(v_curr_2133_, v___x_2138_);
if (v___x_2139_ == 0)
{
lean_object* v___x_2140_; 
lean_dec_ref(v_a_2127_);
lean_dec(v_num_2126_);
v___x_2140_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2125_, v_s_2135_);
return v___x_2140_;
}
else
{
lean_object* v___x_2141_; 
v___x_2141_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(v_startPos_2125_, v_num_2126_, v_a_2127_, v_s_2135_);
lean_dec(v_num_2126_);
return v___x_2141_;
}
}
else
{
lean_object* v___x_2142_; lean_object* v___x_2143_; 
v___x_2142_ = lean_unsigned_to_nat(1u);
v___x_2143_ = lean_nat_add(v_num_2126_, v___x_2142_);
lean_dec(v_num_2126_);
v_num_2126_ = v___x_2143_;
v_a_2128_ = v_s_2135_;
goto _start;
}
}
else
{
lean_object* v___x_2145_; 
lean_dec_ref(v_a_2127_);
lean_dec(v_num_2126_);
v___x_2145_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2125_, v_a_2128_);
return v___x_2145_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawStrLitFnAux(lean_object* v_startPos_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_){
_start:
{
lean_object* v___x_2149_; lean_object* v___x_2150_; 
v___x_2149_ = lean_unsigned_to_nat(0u);
v___x_2150_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_initState(v_startPos_2146_, v___x_2149_, v_a_2147_, v_a_2148_);
return v___x_2150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeDigitsFn(lean_object* v_isDigit_2152_, lean_object* v_expecting_2153_, uint8_t v_needDigit_2154_, lean_object* v_c_2155_, lean_object* v_s_2156_){
_start:
{
lean_object* v_pos_2157_; lean_object* v_toInputContext_2158_; uint8_t v___x_2159_; 
v_pos_2157_ = lean_ctor_get(v_s_2156_, 2);
v_toInputContext_2158_ = lean_ctor_get(v_c_2155_, 0);
v___x_2159_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2158_, v_pos_2157_);
if (v___x_2159_ == 0)
{
lean_object* v_inputString_2160_; uint8_t v___x_2161_; uint32_t v_curr_2162_; uint32_t v___x_2163_; uint8_t v___x_2164_; 
v_inputString_2160_ = lean_ctor_get(v_toInputContext_2158_, 0);
v___x_2161_ = 1;
v_curr_2162_ = lean_string_utf8_get_fast(v_inputString_2160_, v_pos_2157_);
v___x_2163_ = 95;
v___x_2164_ = lean_uint32_dec_eq(v_curr_2162_, v___x_2163_);
if (v___x_2164_ == 0)
{
lean_object* v___x_2165_; lean_object* v___x_2166_; uint8_t v___x_2167_; 
v___x_2165_ = lean_box_uint32(v_curr_2162_);
lean_inc_ref(v_isDigit_2152_);
v___x_2166_ = lean_apply_1(v_isDigit_2152_, v___x_2165_);
v___x_2167_ = lean_unbox(v___x_2166_);
if (v___x_2167_ == 0)
{
lean_dec_ref(v_isDigit_2152_);
if (v_needDigit_2154_ == 0)
{
lean_dec_ref(v_expecting_2153_);
return v_s_2156_;
}
else
{
lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; 
v___x_2168_ = ((lean_object*)(l_Lean_Parser_takeDigitsFn___closed__0));
v___x_2169_ = lean_box(0);
v___x_2170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2170_, 0, v_expecting_2153_);
lean_ctor_set(v___x_2170_, 1, v___x_2169_);
v___x_2171_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2156_, v___x_2168_, v___x_2170_, v___x_2161_);
return v___x_2171_;
}
}
else
{
lean_object* v___x_2172_; 
lean_inc(v_pos_2157_);
v___x_2172_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2156_, v_c_2155_, v_pos_2157_);
lean_dec(v_pos_2157_);
v_needDigit_2154_ = v___x_2164_;
v_s_2156_ = v___x_2172_;
goto _start;
}
}
else
{
lean_object* v___x_2174_; 
lean_inc(v_pos_2157_);
v___x_2174_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2156_, v_c_2155_, v_pos_2157_);
lean_dec(v_pos_2157_);
v_needDigit_2154_ = v___x_2161_;
v_s_2156_ = v___x_2174_;
goto _start;
}
}
else
{
lean_dec_ref(v_isDigit_2152_);
if (v_needDigit_2154_ == 0)
{
lean_dec_ref(v_expecting_2153_);
return v_s_2156_;
}
else
{
lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___x_2176_ = lean_box(0);
v___x_2177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2177_, 0, v_expecting_2153_);
lean_ctor_set(v___x_2177_, 1, v___x_2176_);
v___x_2178_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2156_, v___x_2177_);
return v___x_2178_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeDigitsFn___boxed(lean_object* v_isDigit_2179_, lean_object* v_expecting_2180_, lean_object* v_needDigit_2181_, lean_object* v_c_2182_, lean_object* v_s_2183_){
_start:
{
uint8_t v_needDigit_boxed_2184_; lean_object* v_res_2185_; 
v_needDigit_boxed_2184_ = lean_unbox(v_needDigit_2181_);
v_res_2185_ = l_Lean_Parser_takeDigitsFn(v_isDigit_2179_, v_expecting_2180_, v_needDigit_boxed_2184_, v_c_2182_, v_s_2183_);
lean_dec_ref(v_c_2182_);
return v_res_2185_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0(uint32_t v_c_2186_){
_start:
{
uint32_t v___x_2187_; uint8_t v___x_2188_; 
v___x_2187_ = 48;
v___x_2188_ = lean_uint32_dec_le(v___x_2187_, v_c_2186_);
if (v___x_2188_ == 0)
{
return v___x_2188_;
}
else
{
uint32_t v___x_2189_; uint8_t v___x_2190_; 
v___x_2189_ = 57;
v___x_2190_ = lean_uint32_dec_le(v_c_2186_, v___x_2189_);
return v___x_2190_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0___boxed(lean_object* v_c_2191_){
_start:
{
uint32_t v_c_boxed_2192_; uint8_t v_res_2193_; lean_object* v_r_2194_; 
v_c_boxed_2192_ = lean_unbox_uint32(v_c_2191_);
lean_dec(v_c_2191_);
v_res_2193_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0(v_c_boxed_2192_);
v_r_2194_ = lean_box(v_res_2193_);
return v_r_2194_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp(lean_object* v_startPos_2199_, lean_object* v_c_2200_, lean_object* v_s_2201_, uint8_t v_hasBareDot_2202_){
_start:
{
lean_object* v_toInputContext_2203_; lean_object* v_pos_2204_; uint8_t v___x_2205_; 
v_toInputContext_2203_ = lean_ctor_get(v_c_2200_, 0);
v_pos_2204_ = lean_ctor_get(v_s_2201_, 2);
v___x_2205_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2203_, v_pos_2204_);
if (v___x_2205_ == 0)
{
lean_object* v_inputString_2206_; lean_object* v___f_2207_; uint8_t v___x_2208_; lean_object* v___y_2214_; lean_object* v___y_2224_; lean_object* v___y_2225_; uint32_t v_curr_2239_; uint32_t v___x_2251_; uint8_t v___x_2252_; 
v_inputString_2206_ = lean_ctor_get(v_toInputContext_2203_, 0);
v___f_2207_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v___x_2208_ = 1;
v_curr_2239_ = lean_string_utf8_get_fast(v_inputString_2206_, v_pos_2204_);
v___x_2251_ = 101;
v___x_2252_ = lean_uint32_dec_eq(v_curr_2239_, v___x_2251_);
if (v___x_2252_ == 0)
{
uint32_t v___x_2253_; uint8_t v___x_2254_; 
v___x_2253_ = 69;
v___x_2254_ = lean_uint32_dec_eq(v_curr_2239_, v___x_2253_);
if (v___x_2254_ == 0)
{
if (v_hasBareDot_2202_ == 0)
{
lean_dec(v_startPos_2199_);
return v_s_2201_;
}
else
{
uint32_t v___x_2255_; uint8_t v___x_2256_; 
v___x_2255_ = 65;
v___x_2256_ = lean_uint32_dec_le(v___x_2255_, v_curr_2239_);
if (v___x_2256_ == 0)
{
goto v___jp_2246_;
}
else
{
uint32_t v___x_2257_; uint8_t v___x_2258_; 
v___x_2257_ = 90;
v___x_2258_ = lean_uint32_dec_le(v_curr_2239_, v___x_2257_);
if (v___x_2258_ == 0)
{
goto v___jp_2246_;
}
else
{
goto v___jp_2234_;
}
}
}
}
else
{
lean_dec(v_startPos_2199_);
goto v___jp_2227_;
}
}
else
{
lean_dec(v_startPos_2199_);
goto v___jp_2227_;
}
v___jp_2209_:
{
lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2210_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__1));
v___x_2211_ = lean_box(0);
v___x_2212_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2201_, v___x_2210_, v___x_2211_, v___x_2208_);
return v___x_2212_;
}
v___jp_2213_:
{
uint32_t v_curr_2215_; uint32_t v___x_2216_; uint8_t v___x_2217_; 
v_curr_2215_ = lean_string_utf8_get(v_inputString_2206_, v___y_2214_);
v___x_2216_ = 48;
v___x_2217_ = lean_uint32_dec_le(v___x_2216_, v_curr_2215_);
if (v___x_2217_ == 0)
{
lean_dec(v___y_2214_);
goto v___jp_2209_;
}
else
{
uint32_t v___x_2218_; uint8_t v___x_2219_; 
v___x_2218_ = 57;
v___x_2219_ = lean_uint32_dec_le(v_curr_2215_, v___x_2218_);
if (v___x_2219_ == 0)
{
lean_dec(v___y_2214_);
goto v___jp_2209_;
}
else
{
lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___x_2220_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2));
v___x_2221_ = l_Lean_Parser_ParserState_setPos(v_s_2201_, v___y_2214_);
v___x_2222_ = l_Lean_Parser_takeDigitsFn(v___f_2207_, v___x_2220_, v___x_2205_, v_c_2200_, v___x_2221_);
return v___x_2222_;
}
}
}
v___jp_2223_:
{
lean_object* v___x_2226_; 
v___x_2226_ = lean_string_utf8_next(v___y_2225_, v___y_2224_);
lean_dec(v___y_2224_);
v___y_2214_ = v___x_2226_;
goto v___jp_2213_;
}
v___jp_2227_:
{
lean_object* v_i_2228_; uint32_t v___x_2229_; uint32_t v___x_2230_; uint8_t v___x_2231_; 
v_i_2228_ = lean_string_utf8_next(v_inputString_2206_, v_pos_2204_);
v___x_2229_ = lean_string_utf8_get(v_inputString_2206_, v_i_2228_);
v___x_2230_ = 45;
v___x_2231_ = lean_uint32_dec_eq(v___x_2229_, v___x_2230_);
if (v___x_2231_ == 0)
{
uint32_t v___x_2232_; uint8_t v___x_2233_; 
v___x_2232_ = 43;
v___x_2233_ = lean_uint32_dec_eq(v___x_2229_, v___x_2232_);
if (v___x_2233_ == 0)
{
v___y_2214_ = v_i_2228_;
goto v___jp_2213_;
}
else
{
v___y_2224_ = v_i_2228_;
v___y_2225_ = v_inputString_2206_;
goto v___jp_2223_;
}
}
else
{
v___y_2224_ = v_i_2228_;
v___y_2225_ = v_inputString_2206_;
goto v___jp_2223_;
}
}
v___jp_2234_:
{
lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2235_ = l_Lean_Parser_ParserState_setPos(v_s_2201_, v_startPos_2199_);
v___x_2236_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__3));
v___x_2237_ = lean_box(0);
v___x_2238_ = l_Lean_Parser_ParserState_mkUnexpectedError(v___x_2235_, v___x_2236_, v___x_2237_, v___x_2208_);
return v___x_2238_;
}
v___jp_2240_:
{
uint32_t v___x_2241_; uint8_t v___x_2242_; 
v___x_2241_ = 95;
v___x_2242_ = lean_uint32_dec_eq(v_curr_2239_, v___x_2241_);
if (v___x_2242_ == 0)
{
uint8_t v___x_2243_; 
v___x_2243_ = l_Lean_isLetterLike(v_curr_2239_);
if (v___x_2243_ == 0)
{
uint32_t v___x_2244_; uint8_t v___x_2245_; 
v___x_2244_ = l_Lean_idBeginEscape;
v___x_2245_ = lean_uint32_dec_eq(v_curr_2239_, v___x_2244_);
if (v___x_2245_ == 0)
{
lean_dec(v_startPos_2199_);
return v_s_2201_;
}
else
{
goto v___jp_2234_;
}
}
else
{
goto v___jp_2234_;
}
}
else
{
goto v___jp_2234_;
}
}
v___jp_2246_:
{
uint32_t v___x_2247_; uint8_t v___x_2248_; 
v___x_2247_ = 97;
v___x_2248_ = lean_uint32_dec_le(v___x_2247_, v_curr_2239_);
if (v___x_2248_ == 0)
{
goto v___jp_2240_;
}
else
{
uint32_t v___x_2249_; uint8_t v___x_2250_; 
v___x_2249_ = 122;
v___x_2250_ = lean_uint32_dec_le(v_curr_2239_, v___x_2249_);
if (v___x_2250_ == 0)
{
goto v___jp_2240_;
}
else
{
goto v___jp_2234_;
}
}
}
}
else
{
lean_dec(v_startPos_2199_);
return v_s_2201_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___boxed(lean_object* v_startPos_2259_, lean_object* v_c_2260_, lean_object* v_s_2261_, lean_object* v_hasBareDot_2262_){
_start:
{
uint8_t v_hasBareDot_boxed_2263_; lean_object* v_res_2264_; 
v_hasBareDot_boxed_2263_ = lean_unbox(v_hasBareDot_2262_);
v_res_2264_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp(v_startPos_2259_, v_c_2260_, v_s_2261_, v_hasBareDot_boxed_2263_);
lean_dec_ref(v_c_2260_);
return v_res_2264_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot(lean_object* v_c_2265_, lean_object* v_s_2266_){
_start:
{
lean_object* v_toInputContext_2267_; lean_object* v_pos_2268_; lean_object* v_inputString_2269_; uint32_t v_curr_2270_; uint32_t v___x_2271_; uint8_t v___x_2272_; 
v_toInputContext_2267_ = lean_ctor_get(v_c_2265_, 0);
v_pos_2268_ = lean_ctor_get(v_s_2266_, 2);
v_inputString_2269_ = lean_ctor_get(v_toInputContext_2267_, 0);
v_curr_2270_ = lean_string_utf8_get(v_inputString_2269_, v_pos_2268_);
v___x_2271_ = 46;
v___x_2272_ = lean_uint32_dec_eq(v_curr_2270_, v___x_2271_);
if (v___x_2272_ == 0)
{
lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2273_ = lean_box(v___x_2272_);
v___x_2274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2274_, 0, v_s_2266_);
lean_ctor_set(v___x_2274_, 1, v___x_2273_);
return v___x_2274_;
}
else
{
lean_object* v_i_2275_; uint32_t v_curr_2280_; uint32_t v___x_2281_; uint8_t v___x_2282_; 
v_i_2275_ = lean_string_utf8_next(v_inputString_2269_, v_pos_2268_);
v_curr_2280_ = lean_string_utf8_get(v_inputString_2269_, v_i_2275_);
v___x_2281_ = 48;
v___x_2282_ = lean_uint32_dec_le(v___x_2281_, v_curr_2280_);
if (v___x_2282_ == 0)
{
goto v___jp_2276_;
}
else
{
uint32_t v___x_2283_; uint8_t v___x_2284_; 
v___x_2283_ = 57;
v___x_2284_ = lean_uint32_dec_le(v_curr_2280_, v___x_2283_);
if (v___x_2284_ == 0)
{
goto v___jp_2276_;
}
else
{
lean_object* v___f_2285_; lean_object* v___x_2286_; uint8_t v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; 
v___f_2285_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v___x_2286_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2));
v___x_2287_ = 0;
v___x_2288_ = l_Lean_Parser_ParserState_setPos(v_s_2266_, v_i_2275_);
v___x_2289_ = l_Lean_Parser_takeDigitsFn(v___f_2285_, v___x_2286_, v___x_2287_, v_c_2265_, v___x_2288_);
v___x_2290_ = lean_box(v___x_2287_);
v___x_2291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2291_, 0, v___x_2289_);
lean_ctor_set(v___x_2291_, 1, v___x_2290_);
return v___x_2291_;
}
}
v___jp_2276_:
{
lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; 
v___x_2277_ = l_Lean_Parser_ParserState_setPos(v_s_2266_, v_i_2275_);
v___x_2278_ = lean_box(v___x_2272_);
v___x_2279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2279_, 0, v___x_2277_);
lean_ctor_set(v___x_2279_, 1, v___x_2278_);
return v___x_2279_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot___boxed(lean_object* v_c_2292_, lean_object* v_s_2293_){
_start:
{
lean_object* v_res_2294_; 
v_res_2294_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot(v_c_2292_, v_s_2293_);
lean_dec_ref(v_c_2292_);
return v_res_2294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(lean_object* v_startPos_2298_, uint8_t v_includeWhitespace_2299_, lean_object* v_c_2300_, lean_object* v_s_2301_){
_start:
{
lean_object* v___x_2302_; lean_object* v_fst_2303_; lean_object* v_snd_2304_; uint8_t v___x_2305_; lean_object* v_s_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; 
v___x_2302_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot(v_c_2300_, v_s_2301_);
v_fst_2303_ = lean_ctor_get(v___x_2302_, 0);
lean_inc(v_fst_2303_);
v_snd_2304_ = lean_ctor_get(v___x_2302_, 1);
lean_inc(v_snd_2304_);
lean_dec_ref(v___x_2302_);
v___x_2305_ = lean_unbox(v_snd_2304_);
lean_dec(v_snd_2304_);
lean_inc(v_startPos_2298_);
v_s_2306_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp(v_startPos_2298_, v_c_2300_, v_fst_2303_, v___x_2305_);
v___x_2307_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__1));
v___x_2308_ = l_Lean_Parser_mkNodeToken(v___x_2307_, v_startPos_2298_, v_includeWhitespace_2299_, v_c_2300_, v_s_2306_);
return v___x_2308_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___boxed(lean_object* v_startPos_2309_, lean_object* v_includeWhitespace_2310_, lean_object* v_c_2311_, lean_object* v_s_2312_){
_start:
{
uint8_t v_includeWhitespace_boxed_2313_; lean_object* v_res_2314_; 
v_includeWhitespace_boxed_2313_ = lean_unbox(v_includeWhitespace_2310_);
v_res_2314_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2309_, v_includeWhitespace_boxed_2313_, v_c_2311_, v_s_2312_);
return v_res_2314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_decimalNumberFn(lean_object* v_startPos_2318_, uint8_t v_includeWhitespace_2319_, lean_object* v_c_2320_, lean_object* v_s_2321_){
_start:
{
lean_object* v___f_2322_; lean_object* v___x_2323_; uint8_t v___x_2324_; lean_object* v_s_2325_; lean_object* v_pos_2326_; lean_object* v_toInputContext_2327_; uint8_t v___x_2328_; 
v___f_2322_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v___x_2323_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2));
v___x_2324_ = 0;
v_s_2325_ = l_Lean_Parser_takeDigitsFn(v___f_2322_, v___x_2323_, v___x_2324_, v_c_2320_, v_s_2321_);
v_pos_2326_ = lean_ctor_get(v_s_2325_, 2);
v_toInputContext_2327_ = lean_ctor_get(v_c_2320_, 0);
v___x_2328_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2327_, v_pos_2326_);
if (v___x_2328_ == 0)
{
lean_object* v_inputString_2329_; uint32_t v_curr_2330_; lean_object* v_j_2343_; uint8_t v___x_2344_; 
v_inputString_2329_ = lean_ctor_get(v_toInputContext_2327_, 0);
v_curr_2330_ = lean_string_utf8_get_fast(v_inputString_2329_, v_pos_2326_);
v_j_2343_ = lean_string_utf8_next(v_inputString_2329_, v_pos_2326_);
v___x_2344_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2327_, v_j_2343_);
if (v___x_2344_ == 0)
{
uint32_t v___x_2345_; uint8_t v___x_2346_; 
v___x_2345_ = 46;
v___x_2346_ = lean_uint32_dec_eq(v_curr_2330_, v___x_2345_);
if (v___x_2346_ == 0)
{
lean_dec(v_j_2343_);
goto v___jp_2331_;
}
else
{
uint32_t v___x_2347_; uint8_t v___x_2348_; 
v___x_2347_ = lean_string_utf8_get_fast(v_inputString_2329_, v_j_2343_);
lean_dec(v_j_2343_);
v___x_2348_ = lean_uint32_dec_eq(v___x_2347_, v___x_2345_);
if (v___x_2348_ == 0)
{
goto v___jp_2331_;
}
else
{
lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2349_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2350_ = l_Lean_Parser_mkNodeToken(v___x_2349_, v_startPos_2318_, v_includeWhitespace_2319_, v_c_2320_, v_s_2325_);
return v___x_2350_;
}
}
}
else
{
lean_dec(v_j_2343_);
goto v___jp_2331_;
}
v___jp_2331_:
{
uint32_t v___x_2332_; uint8_t v___x_2333_; 
v___x_2332_ = 46;
v___x_2333_ = lean_uint32_dec_eq(v_curr_2330_, v___x_2332_);
if (v___x_2333_ == 0)
{
uint32_t v___x_2334_; uint8_t v___x_2335_; 
v___x_2334_ = 101;
v___x_2335_ = lean_uint32_dec_eq(v_curr_2330_, v___x_2334_);
if (v___x_2335_ == 0)
{
uint32_t v___x_2336_; uint8_t v___x_2337_; 
v___x_2336_ = 69;
v___x_2337_ = lean_uint32_dec_eq(v_curr_2330_, v___x_2336_);
if (v___x_2337_ == 0)
{
lean_object* v___x_2338_; lean_object* v___x_2339_; 
v___x_2338_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2339_ = l_Lean_Parser_mkNodeToken(v___x_2338_, v_startPos_2318_, v_includeWhitespace_2319_, v_c_2320_, v_s_2325_);
return v___x_2339_;
}
else
{
lean_object* v___x_2340_; 
v___x_2340_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2318_, v_includeWhitespace_2319_, v_c_2320_, v_s_2325_);
return v___x_2340_;
}
}
else
{
lean_object* v___x_2341_; 
v___x_2341_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2318_, v_includeWhitespace_2319_, v_c_2320_, v_s_2325_);
return v___x_2341_;
}
}
else
{
lean_object* v___x_2342_; 
v___x_2342_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2318_, v_includeWhitespace_2319_, v_c_2320_, v_s_2325_);
return v___x_2342_;
}
}
}
else
{
lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2351_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2352_ = l_Lean_Parser_mkNodeToken(v___x_2351_, v_startPos_2318_, v___x_2328_, v_c_2320_, v_s_2325_);
return v___x_2352_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_decimalNumberFn___boxed(lean_object* v_startPos_2353_, lean_object* v_includeWhitespace_2354_, lean_object* v_c_2355_, lean_object* v_s_2356_){
_start:
{
uint8_t v_includeWhitespace_boxed_2357_; lean_object* v_res_2358_; 
v_includeWhitespace_boxed_2357_ = lean_unbox(v_includeWhitespace_2354_);
v_res_2358_ = l_Lean_Parser_decimalNumberFn(v_startPos_2353_, v_includeWhitespace_boxed_2357_, v_c_2355_, v_s_2356_);
return v_res_2358_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_binNumberFn___lam__0(uint32_t v_c_2359_){
_start:
{
uint32_t v___x_2360_; uint8_t v___x_2361_; 
v___x_2360_ = 48;
v___x_2361_ = lean_uint32_dec_eq(v_c_2359_, v___x_2360_);
if (v___x_2361_ == 0)
{
uint32_t v___x_2362_; uint8_t v___x_2363_; 
v___x_2362_ = 49;
v___x_2363_ = lean_uint32_dec_eq(v_c_2359_, v___x_2362_);
return v___x_2363_;
}
else
{
return v___x_2361_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn___lam__0___boxed(lean_object* v_c_2364_){
_start:
{
uint32_t v_c_boxed_2365_; uint8_t v_res_2366_; lean_object* v_r_2367_; 
v_c_boxed_2365_ = lean_unbox_uint32(v_c_2364_);
lean_dec(v_c_2364_);
v_res_2366_ = l_Lean_Parser_binNumberFn___lam__0(v_c_boxed_2365_);
v_r_2367_ = lean_box(v_res_2366_);
return v_r_2367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn(lean_object* v_startPos_2370_, uint8_t v_includeWhitespace_2371_, lean_object* v_c_2372_, lean_object* v_s_2373_){
_start:
{
lean_object* v___f_2374_; lean_object* v___x_2375_; uint8_t v___x_2376_; lean_object* v_s_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; 
v___f_2374_ = ((lean_object*)(l_Lean_Parser_binNumberFn___closed__0));
v___x_2375_ = ((lean_object*)(l_Lean_Parser_binNumberFn___closed__1));
v___x_2376_ = 1;
v_s_2377_ = l_Lean_Parser_takeDigitsFn(v___f_2374_, v___x_2375_, v___x_2376_, v_c_2372_, v_s_2373_);
v___x_2378_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2379_ = l_Lean_Parser_mkNodeToken(v___x_2378_, v_startPos_2370_, v_includeWhitespace_2371_, v_c_2372_, v_s_2377_);
return v___x_2379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn___boxed(lean_object* v_startPos_2380_, lean_object* v_includeWhitespace_2381_, lean_object* v_c_2382_, lean_object* v_s_2383_){
_start:
{
uint8_t v_includeWhitespace_boxed_2384_; lean_object* v_res_2385_; 
v_includeWhitespace_boxed_2384_ = lean_unbox(v_includeWhitespace_2381_);
v_res_2385_ = l_Lean_Parser_binNumberFn(v_startPos_2380_, v_includeWhitespace_boxed_2384_, v_c_2382_, v_s_2383_);
return v_res_2385_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_octalNumberFn___lam__0(uint32_t v_c_2386_){
_start:
{
uint32_t v___x_2387_; uint8_t v___x_2388_; 
v___x_2387_ = 48;
v___x_2388_ = lean_uint32_dec_le(v___x_2387_, v_c_2386_);
if (v___x_2388_ == 0)
{
return v___x_2388_;
}
else
{
uint32_t v___x_2389_; uint8_t v___x_2390_; 
v___x_2389_ = 55;
v___x_2390_ = lean_uint32_dec_le(v_c_2386_, v___x_2389_);
return v___x_2390_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn___lam__0___boxed(lean_object* v_c_2391_){
_start:
{
uint32_t v_c_boxed_2392_; uint8_t v_res_2393_; lean_object* v_r_2394_; 
v_c_boxed_2392_ = lean_unbox_uint32(v_c_2391_);
lean_dec(v_c_2391_);
v_res_2393_ = l_Lean_Parser_octalNumberFn___lam__0(v_c_boxed_2392_);
v_r_2394_ = lean_box(v_res_2393_);
return v_r_2394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn(lean_object* v_startPos_2397_, uint8_t v_includeWhitespace_2398_, lean_object* v_c_2399_, lean_object* v_s_2400_){
_start:
{
lean_object* v___f_2401_; lean_object* v___x_2402_; uint8_t v___x_2403_; lean_object* v_s_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; 
v___f_2401_ = ((lean_object*)(l_Lean_Parser_octalNumberFn___closed__0));
v___x_2402_ = ((lean_object*)(l_Lean_Parser_octalNumberFn___closed__1));
v___x_2403_ = 1;
v_s_2404_ = l_Lean_Parser_takeDigitsFn(v___f_2401_, v___x_2402_, v___x_2403_, v_c_2399_, v_s_2400_);
v___x_2405_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2406_ = l_Lean_Parser_mkNodeToken(v___x_2405_, v_startPos_2397_, v_includeWhitespace_2398_, v_c_2399_, v_s_2404_);
return v___x_2406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn___boxed(lean_object* v_startPos_2407_, lean_object* v_includeWhitespace_2408_, lean_object* v_c_2409_, lean_object* v_s_2410_){
_start:
{
uint8_t v_includeWhitespace_boxed_2411_; lean_object* v_res_2412_; 
v_includeWhitespace_boxed_2411_ = lean_unbox(v_includeWhitespace_2408_);
v_res_2412_ = l_Lean_Parser_octalNumberFn(v_startPos_2407_, v_includeWhitespace_boxed_2411_, v_c_2409_, v_s_2410_);
return v_res_2412_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit(uint32_t v_c_2413_){
_start:
{
uint32_t v___x_2424_; uint8_t v___x_2425_; 
v___x_2424_ = 48;
v___x_2425_ = lean_uint32_dec_le(v___x_2424_, v_c_2413_);
if (v___x_2425_ == 0)
{
goto v___jp_2419_;
}
else
{
uint32_t v___x_2426_; uint8_t v___x_2427_; 
v___x_2426_ = 57;
v___x_2427_ = lean_uint32_dec_le(v_c_2413_, v___x_2426_);
if (v___x_2427_ == 0)
{
goto v___jp_2419_;
}
else
{
return v___x_2427_;
}
}
v___jp_2414_:
{
uint32_t v___x_2415_; uint8_t v___x_2416_; 
v___x_2415_ = 65;
v___x_2416_ = lean_uint32_dec_le(v___x_2415_, v_c_2413_);
if (v___x_2416_ == 0)
{
return v___x_2416_;
}
else
{
uint32_t v___x_2417_; uint8_t v___x_2418_; 
v___x_2417_ = 70;
v___x_2418_ = lean_uint32_dec_le(v_c_2413_, v___x_2417_);
return v___x_2418_;
}
}
v___jp_2419_:
{
uint32_t v___x_2420_; uint8_t v___x_2421_; 
v___x_2420_ = 97;
v___x_2421_ = lean_uint32_dec_le(v___x_2420_, v_c_2413_);
if (v___x_2421_ == 0)
{
goto v___jp_2414_;
}
else
{
uint32_t v___x_2422_; uint8_t v___x_2423_; 
v___x_2422_ = 102;
v___x_2423_ = lean_uint32_dec_le(v_c_2413_, v___x_2422_);
if (v___x_2423_ == 0)
{
goto v___jp_2414_;
}
else
{
return v___x_2423_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit___boxed(lean_object* v_c_2428_){
_start:
{
uint32_t v_c_boxed_2429_; uint8_t v_res_2430_; lean_object* v_r_2431_; 
v_c_boxed_2429_ = lean_unbox_uint32(v_c_2428_);
lean_dec(v_c_2428_);
v_res_2430_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit(v_c_boxed_2429_);
v_r_2431_ = lean_box(v_res_2430_);
return v_r_2431_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_hexNumberFn___lam__0(uint32_t v___y_2432_){
_start:
{
uint32_t v___x_2443_; uint8_t v___x_2444_; 
v___x_2443_ = 48;
v___x_2444_ = lean_uint32_dec_le(v___x_2443_, v___y_2432_);
if (v___x_2444_ == 0)
{
goto v___jp_2438_;
}
else
{
uint32_t v___x_2445_; uint8_t v___x_2446_; 
v___x_2445_ = 57;
v___x_2446_ = lean_uint32_dec_le(v___y_2432_, v___x_2445_);
if (v___x_2446_ == 0)
{
goto v___jp_2438_;
}
else
{
return v___x_2446_;
}
}
v___jp_2433_:
{
uint32_t v___x_2434_; uint8_t v___x_2435_; 
v___x_2434_ = 65;
v___x_2435_ = lean_uint32_dec_le(v___x_2434_, v___y_2432_);
if (v___x_2435_ == 0)
{
return v___x_2435_;
}
else
{
uint32_t v___x_2436_; uint8_t v___x_2437_; 
v___x_2436_ = 70;
v___x_2437_ = lean_uint32_dec_le(v___y_2432_, v___x_2436_);
return v___x_2437_;
}
}
v___jp_2438_:
{
uint32_t v___x_2439_; uint8_t v___x_2440_; 
v___x_2439_ = 97;
v___x_2440_ = lean_uint32_dec_le(v___x_2439_, v___y_2432_);
if (v___x_2440_ == 0)
{
goto v___jp_2433_;
}
else
{
uint32_t v___x_2441_; uint8_t v___x_2442_; 
v___x_2441_ = 102;
v___x_2442_ = lean_uint32_dec_le(v___y_2432_, v___x_2441_);
if (v___x_2442_ == 0)
{
goto v___jp_2433_;
}
else
{
return v___x_2442_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn___lam__0___boxed(lean_object* v___y_2447_){
_start:
{
uint32_t v___y_110__boxed_2448_; uint8_t v_res_2449_; lean_object* v_r_2450_; 
v___y_110__boxed_2448_ = lean_unbox_uint32(v___y_2447_);
lean_dec(v___y_2447_);
v_res_2449_ = l_Lean_Parser_hexNumberFn___lam__0(v___y_110__boxed_2448_);
v_r_2450_ = lean_box(v_res_2449_);
return v_r_2450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn(lean_object* v_startPos_2453_, uint8_t v_includeWhitespace_2454_, lean_object* v_kind_2455_, lean_object* v_c_2456_, lean_object* v_s_2457_){
_start:
{
lean_object* v___f_2458_; lean_object* v___x_2459_; uint8_t v___x_2460_; lean_object* v_s_2461_; lean_object* v___x_2462_; 
v___f_2458_ = ((lean_object*)(l_Lean_Parser_hexNumberFn___closed__0));
v___x_2459_ = ((lean_object*)(l_Lean_Parser_hexNumberFn___closed__1));
v___x_2460_ = 1;
v_s_2461_ = l_Lean_Parser_takeDigitsFn(v___f_2458_, v___x_2459_, v___x_2460_, v_c_2456_, v_s_2457_);
v___x_2462_ = l_Lean_Parser_mkNodeToken(v_kind_2455_, v_startPos_2453_, v_includeWhitespace_2454_, v_c_2456_, v_s_2461_);
return v___x_2462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn___boxed(lean_object* v_startPos_2463_, lean_object* v_includeWhitespace_2464_, lean_object* v_kind_2465_, lean_object* v_c_2466_, lean_object* v_s_2467_){
_start:
{
uint8_t v_includeWhitespace_boxed_2468_; lean_object* v_res_2469_; 
v_includeWhitespace_boxed_2468_ = lean_unbox(v_includeWhitespace_2464_);
v_res_2469_ = l_Lean_Parser_hexNumberFn(v_startPos_2463_, v_includeWhitespace_boxed_2468_, v_kind_2465_, v_c_2466_, v_s_2467_);
return v_res_2469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_numberFnAux(uint8_t v_includeWhitespace_2471_, lean_object* v_c_2472_, lean_object* v_s_2473_){
_start:
{
lean_object* v_pos_2477_; lean_object* v_toInputContext_2478_; uint8_t v___x_2479_; 
v_pos_2477_ = lean_ctor_get(v_s_2473_, 2);
v_toInputContext_2478_ = lean_ctor_get(v_c_2472_, 0);
v___x_2479_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2478_, v_pos_2477_);
if (v___x_2479_ == 0)
{
lean_object* v_inputString_2480_; uint32_t v_curr_2481_; uint32_t v___x_2482_; uint8_t v___x_2483_; 
v_inputString_2480_ = lean_ctor_get(v_toInputContext_2478_, 0);
v_curr_2481_ = lean_string_utf8_get_fast(v_inputString_2480_, v_pos_2477_);
v___x_2482_ = 48;
v___x_2483_ = lean_uint32_dec_eq(v_curr_2481_, v___x_2482_);
if (v___x_2483_ == 0)
{
uint8_t v___x_2484_; 
v___x_2484_ = lean_uint32_dec_le(v___x_2482_, v_curr_2481_);
if (v___x_2484_ == 0)
{
lean_dec_ref(v_c_2472_);
goto v___jp_2474_;
}
else
{
uint32_t v___x_2485_; uint8_t v___x_2486_; 
v___x_2485_ = 57;
v___x_2486_ = lean_uint32_dec_le(v_curr_2481_, v___x_2485_);
if (v___x_2486_ == 0)
{
lean_dec_ref(v_c_2472_);
goto v___jp_2474_;
}
else
{
lean_object* v___x_2487_; lean_object* v___x_2488_; 
lean_inc(v_pos_2477_);
v___x_2487_ = l_Lean_Parser_ParserState_next(v_s_2473_, v_c_2472_, v_pos_2477_);
v___x_2488_ = l_Lean_Parser_decimalNumberFn(v_pos_2477_, v_includeWhitespace_2471_, v_c_2472_, v___x_2487_);
return v___x_2488_;
}
}
}
else
{
lean_object* v_i_2489_; uint32_t v_curr_2500_; uint32_t v___x_2501_; uint8_t v___x_2502_; 
lean_inc(v_pos_2477_);
v_i_2489_ = lean_string_utf8_next_fast(v_inputString_2480_, v_pos_2477_);
v_curr_2500_ = lean_string_utf8_get(v_inputString_2480_, v_i_2489_);
v___x_2501_ = 98;
v___x_2502_ = lean_uint32_dec_eq(v_curr_2500_, v___x_2501_);
if (v___x_2502_ == 0)
{
uint32_t v___x_2503_; uint8_t v___x_2504_; 
v___x_2503_ = 66;
v___x_2504_ = lean_uint32_dec_eq(v_curr_2500_, v___x_2503_);
if (v___x_2504_ == 0)
{
uint32_t v___x_2505_; uint8_t v___x_2506_; 
v___x_2505_ = 111;
v___x_2506_ = lean_uint32_dec_eq(v_curr_2500_, v___x_2505_);
if (v___x_2506_ == 0)
{
uint32_t v___x_2507_; uint8_t v___x_2508_; 
v___x_2507_ = 79;
v___x_2508_ = lean_uint32_dec_eq(v_curr_2500_, v___x_2507_);
if (v___x_2508_ == 0)
{
uint32_t v___x_2509_; uint8_t v___x_2510_; 
v___x_2509_ = 120;
v___x_2510_ = lean_uint32_dec_eq(v_curr_2500_, v___x_2509_);
if (v___x_2510_ == 0)
{
uint32_t v___x_2511_; uint8_t v___x_2512_; 
v___x_2511_ = 88;
v___x_2512_ = lean_uint32_dec_eq(v_curr_2500_, v___x_2511_);
if (v___x_2512_ == 0)
{
lean_object* v___x_2513_; lean_object* v___x_2514_; 
v___x_2513_ = l_Lean_Parser_ParserState_setPos(v_s_2473_, v_i_2489_);
v___x_2514_ = l_Lean_Parser_decimalNumberFn(v_pos_2477_, v_includeWhitespace_2471_, v_c_2472_, v___x_2513_);
return v___x_2514_;
}
else
{
goto v___jp_2490_;
}
}
else
{
goto v___jp_2490_;
}
}
else
{
goto v___jp_2494_;
}
}
else
{
goto v___jp_2494_;
}
}
else
{
goto v___jp_2497_;
}
}
else
{
goto v___jp_2497_;
}
v___jp_2490_:
{
lean_object* v___x_2491_; lean_object* v___x_2492_; lean_object* v___x_2493_; 
v___x_2491_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2492_ = l_Lean_Parser_ParserState_next(v_s_2473_, v_c_2472_, v_i_2489_);
v___x_2493_ = l_Lean_Parser_hexNumberFn(v_pos_2477_, v_includeWhitespace_2471_, v___x_2491_, v_c_2472_, v___x_2492_);
return v___x_2493_;
}
v___jp_2494_:
{
lean_object* v___x_2495_; lean_object* v___x_2496_; 
v___x_2495_ = l_Lean_Parser_ParserState_next(v_s_2473_, v_c_2472_, v_i_2489_);
v___x_2496_ = l_Lean_Parser_octalNumberFn(v_pos_2477_, v_includeWhitespace_2471_, v_c_2472_, v___x_2495_);
return v___x_2496_;
}
v___jp_2497_:
{
lean_object* v___x_2498_; lean_object* v___x_2499_; 
v___x_2498_ = l_Lean_Parser_ParserState_next(v_s_2473_, v_c_2472_, v_i_2489_);
v___x_2499_ = l_Lean_Parser_binNumberFn(v_pos_2477_, v_includeWhitespace_2471_, v_c_2472_, v___x_2498_);
return v___x_2499_;
}
}
}
else
{
lean_object* v___x_2515_; lean_object* v___x_2516_; 
lean_dec_ref(v_c_2472_);
v___x_2515_ = lean_box(0);
v___x_2516_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2473_, v___x_2515_);
return v___x_2516_;
}
v___jp_2474_:
{
lean_object* v___x_2475_; lean_object* v___x_2476_; 
v___x_2475_ = ((lean_object*)(l_Lean_Parser_numberFnAux___closed__0));
v___x_2476_ = l_Lean_Parser_ParserState_mkError(v_s_2473_, v___x_2475_);
return v___x_2476_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_numberFnAux___boxed(lean_object* v_includeWhitespace_2517_, lean_object* v_c_2518_, lean_object* v_s_2519_){
_start:
{
uint8_t v_includeWhitespace_boxed_2520_; lean_object* v_res_2521_; 
v_includeWhitespace_boxed_2520_ = lean_unbox(v_includeWhitespace_2517_);
v_res_2521_ = l_Lean_Parser_numberFnAux(v_includeWhitespace_boxed_2520_, v_c_2518_, v_s_2519_);
return v_res_2521_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isIdCont(lean_object* v_c_2522_, lean_object* v_s_2523_){
_start:
{
lean_object* v_toInputContext_2524_; lean_object* v_pos_2525_; lean_object* v_inputString_2526_; uint32_t v_curr_2527_; uint32_t v___x_2528_; uint8_t v___x_2529_; 
v_toInputContext_2524_ = lean_ctor_get(v_c_2522_, 0);
v_pos_2525_ = lean_ctor_get(v_s_2523_, 2);
v_inputString_2526_ = lean_ctor_get(v_toInputContext_2524_, 0);
v_curr_2527_ = lean_string_utf8_get(v_inputString_2526_, v_pos_2525_);
v___x_2528_ = 46;
v___x_2529_ = lean_uint32_dec_eq(v_curr_2527_, v___x_2528_);
if (v___x_2529_ == 0)
{
return v___x_2529_;
}
else
{
lean_object* v_i_2530_; uint8_t v___x_2531_; 
v_i_2530_ = lean_string_utf8_next(v_inputString_2526_, v_pos_2525_);
v___x_2531_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2524_, v_i_2530_);
if (v___x_2531_ == 0)
{
uint32_t v_curr_2532_; uint32_t v___x_2544_; uint8_t v___x_2545_; 
v_curr_2532_ = lean_string_utf8_get(v_inputString_2526_, v_i_2530_);
lean_dec(v_i_2530_);
v___x_2544_ = 65;
v___x_2545_ = lean_uint32_dec_le(v___x_2544_, v_curr_2532_);
if (v___x_2545_ == 0)
{
goto v___jp_2539_;
}
else
{
uint32_t v___x_2546_; uint8_t v___x_2547_; 
v___x_2546_ = 90;
v___x_2547_ = lean_uint32_dec_le(v_curr_2532_, v___x_2546_);
if (v___x_2547_ == 0)
{
goto v___jp_2539_;
}
else
{
return v___x_2529_;
}
}
v___jp_2533_:
{
uint32_t v___x_2534_; uint8_t v___x_2535_; 
v___x_2534_ = 95;
v___x_2535_ = lean_uint32_dec_eq(v_curr_2532_, v___x_2534_);
if (v___x_2535_ == 0)
{
uint8_t v___x_2536_; 
v___x_2536_ = l_Lean_isLetterLike(v_curr_2532_);
if (v___x_2536_ == 0)
{
uint32_t v___x_2537_; uint8_t v___x_2538_; 
v___x_2537_ = l_Lean_idBeginEscape;
v___x_2538_ = lean_uint32_dec_eq(v_curr_2532_, v___x_2537_);
return v___x_2538_;
}
else
{
return v___x_2529_;
}
}
else
{
return v___x_2529_;
}
}
v___jp_2539_:
{
uint32_t v___x_2540_; uint8_t v___x_2541_; 
v___x_2540_ = 97;
v___x_2541_ = lean_uint32_dec_le(v___x_2540_, v_curr_2532_);
if (v___x_2541_ == 0)
{
goto v___jp_2533_;
}
else
{
uint32_t v___x_2542_; uint8_t v___x_2543_; 
v___x_2542_ = 122;
v___x_2543_ = lean_uint32_dec_le(v_curr_2532_, v___x_2542_);
if (v___x_2543_ == 0)
{
goto v___jp_2533_;
}
else
{
return v___x_2529_;
}
}
}
}
else
{
uint8_t v___x_2548_; 
lean_dec(v_i_2530_);
v___x_2548_ = 0;
return v___x_2548_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isIdCont___boxed(lean_object* v_c_2549_, lean_object* v_s_2550_){
_start:
{
uint8_t v_res_2551_; lean_object* v_r_2552_; 
v_res_2551_ = l_Lean_Parser_isIdCont(v_c_2549_, v_s_2550_);
lean_dec_ref(v_s_2550_);
lean_dec_ref(v_c_2549_);
v_r_2552_ = lean_box(v_res_2551_);
return v_r_2552_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isToken(lean_object* v_idStartPos_2553_, lean_object* v_idStopPos_2554_, lean_object* v_tk_2555_){
_start:
{
if (!lean_is_scalar(v_tk_2555_))
{
lean_object* v_val_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; uint8_t v___x_2560_; 
v_val_2557_ = lean_ctor_get(v_tk_2555_, 0);
v___x_2558_ = lean_nat_sub(v_idStopPos_2554_, v_idStartPos_2553_);
v___x_2559_ = lean_string_utf8_byte_size(v_val_2557_);
v___x_2560_ = lean_nat_dec_le(v___x_2558_, v___x_2559_);
lean_dec(v___x_2558_);
return v___x_2560_;
}
else
{
uint8_t v___x_2556_; 
v___x_2556_ = 0;
return v___x_2556_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isToken___boxed(lean_object* v_idStartPos_2561_, lean_object* v_idStopPos_2562_, lean_object* v_tk_2563_){
_start:
{
uint8_t v_res_2564_; lean_object* v_r_2565_; 
v_res_2564_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isToken(v_idStartPos_2561_, v_idStopPos_2562_, v_tk_2563_);
lean_dec(v_tk_2563_);
lean_dec(v_idStopPos_2562_);
lean_dec(v_idStartPos_2561_);
v_r_2565_ = lean_box(v_res_2564_);
return v_r_2565_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0(lean_object* v_a_2566_, lean_object* v_as_2567_, size_t v_i_2568_, size_t v_stop_2569_){
_start:
{
uint8_t v___x_2570_; 
v___x_2570_ = lean_usize_dec_eq(v_i_2568_, v_stop_2569_);
if (v___x_2570_ == 0)
{
lean_object* v___x_2571_; uint8_t v___x_2572_; 
v___x_2571_ = lean_array_uget_borrowed(v_as_2567_, v_i_2568_);
v___x_2572_ = lean_string_dec_eq(v_a_2566_, v___x_2571_);
if (v___x_2572_ == 0)
{
size_t v___x_2573_; size_t v___x_2574_; 
v___x_2573_ = ((size_t)1ULL);
v___x_2574_ = lean_usize_add(v_i_2568_, v___x_2573_);
v_i_2568_ = v___x_2574_;
goto _start;
}
else
{
return v___x_2572_;
}
}
else
{
uint8_t v___x_2576_; 
v___x_2576_ = 0;
return v___x_2576_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0___boxed(lean_object* v_a_2577_, lean_object* v_as_2578_, lean_object* v_i_2579_, lean_object* v_stop_2580_){
_start:
{
size_t v_i_boxed_2581_; size_t v_stop_boxed_2582_; uint8_t v_res_2583_; lean_object* v_r_2584_; 
v_i_boxed_2581_ = lean_unbox_usize(v_i_2579_);
lean_dec(v_i_2579_);
v_stop_boxed_2582_ = lean_unbox_usize(v_stop_2580_);
lean_dec(v_stop_2580_);
v_res_2583_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0(v_a_2577_, v_as_2578_, v_i_boxed_2581_, v_stop_boxed_2582_);
lean_dec_ref(v_as_2578_);
lean_dec_ref(v_a_2577_);
v_r_2584_ = lean_box(v_res_2583_);
return v_r_2584_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(lean_object* v_as_2585_, lean_object* v_a_2586_){
_start:
{
lean_object* v___x_2587_; lean_object* v___x_2588_; uint8_t v___x_2589_; 
v___x_2587_ = lean_unsigned_to_nat(0u);
v___x_2588_ = lean_array_get_size(v_as_2585_);
v___x_2589_ = lean_nat_dec_lt(v___x_2587_, v___x_2588_);
if (v___x_2589_ == 0)
{
return v___x_2589_;
}
else
{
size_t v___x_2590_; size_t v___x_2591_; uint8_t v___x_2592_; 
v___x_2590_ = ((size_t)0ULL);
v___x_2591_ = lean_usize_of_nat(v___x_2588_);
v___x_2592_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0(v_a_2586_, v_as_2585_, v___x_2590_, v___x_2591_);
return v___x_2592_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0___boxed(lean_object* v_as_2593_, lean_object* v_a_2594_){
_start:
{
uint8_t v_res_2595_; lean_object* v_r_2596_; 
v_res_2595_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_as_2593_, v_a_2594_);
lean_dec_ref(v_a_2594_);
lean_dec_ref(v_as_2593_);
v_r_2596_ = lean_box(v_res_2595_);
return v_r_2596_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkTokenAndFixPos(lean_object* v_startPos_2599_, lean_object* v_tk_2600_, lean_object* v_c_2601_, lean_object* v_s_2602_){
_start:
{
if (!lean_is_scalar(v_tk_2600_))
{
lean_object* v_toCacheableParserContext_2606_; lean_object* v_val_2607_; lean_object* v_toInputContext_2608_; lean_object* v_forbiddenTks_2609_; uint8_t v___x_2610_; 
v_toCacheableParserContext_2606_ = lean_ctor_get(v_c_2601_, 2);
v_val_2607_ = lean_ctor_get(v_tk_2600_, 0);
v_toInputContext_2608_ = lean_ctor_get(v_c_2601_, 0);
lean_inc_ref(v_toInputContext_2608_);
v_forbiddenTks_2609_ = lean_ctor_get(v_toCacheableParserContext_2606_, 3);
v___x_2610_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_forbiddenTks_2609_, v_val_2607_);
if (v___x_2610_ == 0)
{
lean_object* v_leading_2611_; lean_object* v___x_2612_; lean_object* v_stopPos_2613_; lean_object* v_s_2614_; lean_object* v_s_2615_; lean_object* v___y_2617_; lean_object* v_pos_2621_; lean_object* v_inputString_2622_; lean_object* v_endPos_2623_; uint8_t v___x_2624_; 
lean_inc(v_startPos_2599_);
v_leading_2611_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_2601_, v_startPos_2599_);
v___x_2612_ = lean_string_utf8_byte_size(v_val_2607_);
v_stopPos_2613_ = lean_nat_add(v_startPos_2599_, v___x_2612_);
lean_inc(v_stopPos_2613_);
v_s_2614_ = l_Lean_Parser_ParserState_setPos(v_s_2602_, v_stopPos_2613_);
v_s_2615_ = l_Lean_Parser_whitespace(v_c_2601_, v_s_2614_);
v_pos_2621_ = lean_ctor_get(v_s_2615_, 2);
v_inputString_2622_ = lean_ctor_get(v_toInputContext_2608_, 0);
lean_inc_ref(v_inputString_2622_);
v_endPos_2623_ = lean_ctor_get(v_toInputContext_2608_, 3);
lean_inc(v_endPos_2623_);
lean_dec_ref(v_toInputContext_2608_);
v___x_2624_ = lean_nat_dec_le(v_pos_2621_, v_endPos_2623_);
if (v___x_2624_ == 0)
{
lean_object* v___x_2625_; 
lean_inc(v_stopPos_2613_);
v___x_2625_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2625_, 0, v_inputString_2622_);
lean_ctor_set(v___x_2625_, 1, v_stopPos_2613_);
lean_ctor_set(v___x_2625_, 2, v_endPos_2623_);
v___y_2617_ = v___x_2625_;
goto v___jp_2616_;
}
else
{
lean_object* v___x_2626_; 
lean_dec(v_endPos_2623_);
lean_inc(v_pos_2621_);
lean_inc(v_stopPos_2613_);
v___x_2626_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2626_, 0, v_inputString_2622_);
lean_ctor_set(v___x_2626_, 1, v_stopPos_2613_);
lean_ctor_set(v___x_2626_, 2, v_pos_2621_);
v___y_2617_ = v___x_2626_;
goto v___jp_2616_;
}
v___jp_2616_:
{
lean_object* v___x_2618_; lean_object* v_atom_2619_; lean_object* v___x_2620_; 
v___x_2618_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2618_, 0, v_leading_2611_);
lean_ctor_set(v___x_2618_, 1, v_startPos_2599_);
lean_ctor_set(v___x_2618_, 2, v___y_2617_);
lean_ctor_set(v___x_2618_, 3, v_stopPos_2613_);
lean_inc(v_val_2607_);
v_atom_2619_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_2619_, 0, v___x_2618_);
lean_ctor_set(v_atom_2619_, 1, v_val_2607_);
v___x_2620_ = l_Lean_Parser_ParserState_pushSyntax(v_s_2615_, v_atom_2619_);
return v___x_2620_;
}
}
else
{
lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; 
lean_dec_ref(v_toInputContext_2608_);
lean_dec_ref(v_c_2601_);
v___x_2627_ = ((lean_object*)(l_Lean_Parser_mkTokenAndFixPos___closed__1));
v___x_2628_ = lean_box(0);
v___x_2629_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_2602_, v___x_2627_, v_startPos_2599_, v___x_2628_);
return v___x_2629_;
}
}
else
{
lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; 
lean_dec_ref(v_c_2601_);
v___x_2603_ = ((lean_object*)(l_Lean_Parser_mkTokenAndFixPos___closed__0));
v___x_2604_ = lean_box(0);
v___x_2605_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_2602_, v___x_2603_, v_startPos_2599_, v___x_2604_);
return v___x_2605_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkTokenAndFixPos___boxed(lean_object* v_startPos_2630_, lean_object* v_tk_2631_, lean_object* v_c_2632_, lean_object* v_s_2633_){
_start:
{
lean_object* v_res_2634_; 
v_res_2634_ = l_Lean_Parser_mkTokenAndFixPos(v_startPos_2630_, v_tk_2631_, v_c_2632_, v_s_2633_);
lean_dec(v_tk_2631_);
return v_res_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkIdResult(lean_object* v_startPos_2635_, lean_object* v_tk_2636_, lean_object* v_val_2637_, uint8_t v_includeWhitespace_2638_, lean_object* v_c_2639_, lean_object* v_s_2640_){
_start:
{
lean_object* v_pos_2641_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; uint8_t v___x_2651_; 
v_pos_2641_ = lean_ctor_get(v_s_2640_, 2);
v___x_2651_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isToken(v_startPos_2635_, v_pos_2641_, v_tk_2636_);
if (v___x_2651_ == 0)
{
lean_object* v_toInputContext_2652_; lean_object* v_inputString_2653_; lean_object* v_endPos_2654_; lean_object* v___y_2656_; lean_object* v___y_2657_; lean_object* v_pos_2658_; lean_object* v___y_2664_; uint8_t v___x_2667_; 
lean_inc(v_pos_2641_);
v_toInputContext_2652_ = lean_ctor_get(v_c_2639_, 0);
v_inputString_2653_ = lean_ctor_get(v_toInputContext_2652_, 0);
lean_inc_ref(v_inputString_2653_);
v_endPos_2654_ = lean_ctor_get(v_toInputContext_2652_, 3);
lean_inc(v_endPos_2654_);
v___x_2667_ = lean_nat_dec_le(v_pos_2641_, v_endPos_2654_);
if (v___x_2667_ == 0)
{
lean_object* v___x_2668_; 
lean_inc(v_endPos_2654_);
lean_inc(v_startPos_2635_);
lean_inc_ref(v_inputString_2653_);
v___x_2668_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2668_, 0, v_inputString_2653_);
lean_ctor_set(v___x_2668_, 1, v_startPos_2635_);
lean_ctor_set(v___x_2668_, 2, v_endPos_2654_);
v___y_2664_ = v___x_2668_;
goto v___jp_2663_;
}
else
{
lean_object* v___x_2669_; 
lean_inc(v_pos_2641_);
lean_inc(v_startPos_2635_);
lean_inc_ref(v_inputString_2653_);
v___x_2669_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2669_, 0, v_inputString_2653_);
lean_ctor_set(v___x_2669_, 1, v_startPos_2635_);
lean_ctor_set(v___x_2669_, 2, v_pos_2641_);
v___y_2664_ = v___x_2669_;
goto v___jp_2663_;
}
v___jp_2655_:
{
lean_object* v_leading_2659_; uint8_t v___x_2660_; 
lean_inc(v_startPos_2635_);
v_leading_2659_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_2639_, v_startPos_2635_);
lean_dec_ref(v_c_2639_);
v___x_2660_ = lean_nat_dec_le(v_pos_2658_, v_endPos_2654_);
if (v___x_2660_ == 0)
{
lean_object* v___x_2661_; 
lean_dec(v_pos_2658_);
lean_inc(v_pos_2641_);
v___x_2661_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2661_, 0, v_inputString_2653_);
lean_ctor_set(v___x_2661_, 1, v_pos_2641_);
lean_ctor_set(v___x_2661_, 2, v_endPos_2654_);
v___y_2643_ = v_leading_2659_;
v___y_2644_ = v___y_2656_;
v___y_2645_ = v___y_2657_;
v___y_2646_ = v___x_2661_;
goto v___jp_2642_;
}
else
{
lean_object* v___x_2662_; 
lean_dec(v_endPos_2654_);
lean_inc(v_pos_2641_);
v___x_2662_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2662_, 0, v_inputString_2653_);
lean_ctor_set(v___x_2662_, 1, v_pos_2641_);
lean_ctor_set(v___x_2662_, 2, v_pos_2658_);
v___y_2643_ = v_leading_2659_;
v___y_2644_ = v___y_2656_;
v___y_2645_ = v___y_2657_;
v___y_2646_ = v___x_2662_;
goto v___jp_2642_;
}
}
v___jp_2663_:
{
if (v_includeWhitespace_2638_ == 0)
{
lean_inc(v_pos_2641_);
v___y_2656_ = v___y_2664_;
v___y_2657_ = v_s_2640_;
v_pos_2658_ = v_pos_2641_;
goto v___jp_2655_;
}
else
{
lean_object* v___x_2665_; lean_object* v_pos_2666_; 
lean_inc_ref(v_c_2639_);
v___x_2665_ = l_Lean_Parser_whitespace(v_c_2639_, v_s_2640_);
v_pos_2666_ = lean_ctor_get(v___x_2665_, 2);
lean_inc(v_pos_2666_);
v___y_2656_ = v___y_2664_;
v___y_2657_ = v___x_2665_;
v_pos_2658_ = v_pos_2666_;
goto v___jp_2655_;
}
}
}
else
{
lean_object* v___x_2670_; 
lean_dec(v_val_2637_);
v___x_2670_ = l_Lean_Parser_mkTokenAndFixPos(v_startPos_2635_, v_tk_2636_, v_c_2639_, v_s_2640_);
return v___x_2670_;
}
v___jp_2642_:
{
lean_object* v_info_2647_; lean_object* v___x_2648_; lean_object* v_atom_2649_; lean_object* v___x_2650_; 
v_info_2647_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_2647_, 0, v___y_2643_);
lean_ctor_set(v_info_2647_, 1, v_startPos_2635_);
lean_ctor_set(v_info_2647_, 2, v___y_2646_);
lean_ctor_set(v_info_2647_, 3, v_pos_2641_);
v___x_2648_ = lean_box(0);
v_atom_2649_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_atom_2649_, 0, v_info_2647_);
lean_ctor_set(v_atom_2649_, 1, v___y_2644_);
lean_ctor_set(v_atom_2649_, 2, v_val_2637_);
lean_ctor_set(v_atom_2649_, 3, v___x_2648_);
v___x_2650_ = l_Lean_Parser_ParserState_pushSyntax(v___y_2645_, v_atom_2649_);
return v___x_2650_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkIdResult___boxed(lean_object* v_startPos_2671_, lean_object* v_tk_2672_, lean_object* v_val_2673_, lean_object* v_includeWhitespace_2674_, lean_object* v_c_2675_, lean_object* v_s_2676_){
_start:
{
uint8_t v_includeWhitespace_boxed_2677_; lean_object* v_res_2678_; 
v_includeWhitespace_boxed_2677_ = lean_unbox(v_includeWhitespace_2674_);
v_res_2678_ = l_Lean_Parser_mkIdResult(v_startPos_2671_, v_tk_2672_, v_val_2673_, v_includeWhitespace_boxed_2677_, v_c_2675_, v_s_2676_);
lean_dec(v_tk_2672_);
return v_res_2678_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0(uint32_t v___y_2679_){
_start:
{
uint32_t v___x_2701_; uint8_t v___x_2702_; 
v___x_2701_ = 65;
v___x_2702_ = lean_uint32_dec_le(v___x_2701_, v___y_2679_);
if (v___x_2702_ == 0)
{
goto v___jp_2696_;
}
else
{
uint32_t v___x_2703_; uint8_t v___x_2704_; 
v___x_2703_ = 90;
v___x_2704_ = lean_uint32_dec_le(v___y_2679_, v___x_2703_);
if (v___x_2704_ == 0)
{
goto v___jp_2696_;
}
else
{
return v___x_2704_;
}
}
v___jp_2680_:
{
uint32_t v___x_2681_; uint8_t v___x_2682_; 
v___x_2681_ = 95;
v___x_2682_ = lean_uint32_dec_eq(v___y_2679_, v___x_2681_);
if (v___x_2682_ == 0)
{
uint32_t v___x_2683_; uint8_t v___x_2684_; 
v___x_2683_ = 39;
v___x_2684_ = lean_uint32_dec_eq(v___y_2679_, v___x_2683_);
if (v___x_2684_ == 0)
{
uint32_t v___x_2685_; uint8_t v___x_2686_; 
v___x_2685_ = 33;
v___x_2686_ = lean_uint32_dec_eq(v___y_2679_, v___x_2685_);
if (v___x_2686_ == 0)
{
uint32_t v___x_2687_; uint8_t v___x_2688_; 
v___x_2687_ = 63;
v___x_2688_ = lean_uint32_dec_eq(v___y_2679_, v___x_2687_);
if (v___x_2688_ == 0)
{
uint8_t v___x_2689_; 
v___x_2689_ = l_Lean_isLetterLike(v___y_2679_);
if (v___x_2689_ == 0)
{
uint8_t v___x_2690_; 
v___x_2690_ = l_Lean_isSubScriptAlnum(v___y_2679_);
return v___x_2690_;
}
else
{
return v___x_2689_;
}
}
else
{
return v___x_2688_;
}
}
else
{
return v___x_2686_;
}
}
else
{
return v___x_2684_;
}
}
else
{
return v___x_2682_;
}
}
v___jp_2691_:
{
uint32_t v___x_2692_; uint8_t v___x_2693_; 
v___x_2692_ = 48;
v___x_2693_ = lean_uint32_dec_le(v___x_2692_, v___y_2679_);
if (v___x_2693_ == 0)
{
goto v___jp_2680_;
}
else
{
uint32_t v___x_2694_; uint8_t v___x_2695_; 
v___x_2694_ = 57;
v___x_2695_ = lean_uint32_dec_le(v___y_2679_, v___x_2694_);
if (v___x_2695_ == 0)
{
goto v___jp_2680_;
}
else
{
return v___x_2695_;
}
}
}
v___jp_2696_:
{
uint32_t v___x_2697_; uint8_t v___x_2698_; 
v___x_2697_ = 97;
v___x_2698_ = lean_uint32_dec_le(v___x_2697_, v___y_2679_);
if (v___x_2698_ == 0)
{
goto v___jp_2691_;
}
else
{
uint32_t v___x_2699_; uint8_t v___x_2700_; 
v___x_2699_ = 122;
v___x_2700_ = lean_uint32_dec_le(v___y_2679_, v___x_2699_);
if (v___x_2700_ == 0)
{
goto v___jp_2691_;
}
else
{
return v___x_2700_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0___boxed(lean_object* v___y_2705_){
_start:
{
uint32_t v___y_274__boxed_2706_; uint8_t v_res_2707_; lean_object* v_r_2708_; 
v___y_274__boxed_2706_ = lean_unbox_uint32(v___y_2705_);
lean_dec(v___y_2705_);
v_res_2707_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0(v___y_274__boxed_2706_);
v_r_2708_ = lean_box(v_res_2707_);
return v_r_2708_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1(uint32_t v___y_2709_){
_start:
{
uint32_t v___x_2710_; uint8_t v___x_2711_; 
v___x_2710_ = l_Lean_idEndEscape;
v___x_2711_ = lean_uint32_dec_eq(v___y_2709_, v___x_2710_);
return v___x_2711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1___boxed(lean_object* v___y_2712_){
_start:
{
uint32_t v___y_327__boxed_2713_; uint8_t v_res_2714_; lean_object* v_r_2715_; 
v___y_327__boxed_2713_ = lean_unbox_uint32(v___y_2712_);
lean_dec(v___y_2712_);
v_res_2714_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1(v___y_327__boxed_2713_);
v_r_2715_ = lean_box(v_res_2714_);
return v_r_2715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(lean_object* v_startPos_2719_, lean_object* v_tk_2720_, uint8_t v_includeWhitespace_2721_, lean_object* v_r_2722_, lean_object* v_c_2723_, lean_object* v_s_2724_){
_start:
{
lean_object* v_pos_2725_; lean_object* v_toInputContext_2726_; uint8_t v___x_2727_; 
v_pos_2725_ = lean_ctor_get(v_s_2724_, 2);
v_toInputContext_2726_ = lean_ctor_get(v_c_2723_, 0);
v___x_2727_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2726_, v_pos_2725_);
if (v___x_2727_ == 0)
{
lean_object* v_inputString_2728_; uint32_t v_curr_2729_; uint32_t v___x_2730_; uint8_t v___x_2731_; 
v_inputString_2728_ = lean_ctor_get(v_toInputContext_2726_, 0);
v_curr_2729_ = lean_string_utf8_get_fast(v_inputString_2728_, v_pos_2725_);
v___x_2730_ = l_Lean_idBeginEscape;
v___x_2731_ = lean_uint32_dec_eq(v_curr_2729_, v___x_2730_);
if (v___x_2731_ == 0)
{
lean_object* v___f_2732_; uint32_t v___x_2753_; uint8_t v___x_2754_; 
v___f_2732_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__0));
v___x_2753_ = 65;
v___x_2754_ = lean_uint32_dec_le(v___x_2753_, v_curr_2729_);
if (v___x_2754_ == 0)
{
goto v___jp_2748_;
}
else
{
uint32_t v___x_2755_; uint8_t v___x_2756_; 
v___x_2755_ = 90;
v___x_2756_ = lean_uint32_dec_le(v_curr_2729_, v___x_2755_);
if (v___x_2756_ == 0)
{
goto v___jp_2748_;
}
else
{
lean_inc(v_pos_2725_);
goto v___jp_2733_;
}
}
v___jp_2733_:
{
lean_object* v___x_2734_; lean_object* v_s_2735_; lean_object* v_pos_2736_; lean_object* v___x_2737_; lean_object* v_r_2738_; uint8_t v___x_2739_; 
v___x_2734_ = l_Lean_Parser_ParserState_next(v_s_2724_, v_c_2723_, v_pos_2725_);
v_s_2735_ = l_Lean_Parser_takeWhileFn(v___f_2732_, v_c_2723_, v___x_2734_);
v_pos_2736_ = lean_ctor_get(v_s_2735_, 2);
v___x_2737_ = lean_string_utf8_extract(v_inputString_2728_, v_pos_2725_, v_pos_2736_);
lean_dec(v_pos_2725_);
v_r_2738_ = l_Lean_Name_str___override(v_r_2722_, v___x_2737_);
v___x_2739_ = l_Lean_Parser_isIdCont(v_c_2723_, v_s_2735_);
if (v___x_2739_ == 0)
{
lean_object* v___x_2740_; 
v___x_2740_ = l_Lean_Parser_mkIdResult(v_startPos_2719_, v_tk_2720_, v_r_2738_, v_includeWhitespace_2721_, v_c_2723_, v_s_2735_);
return v___x_2740_;
}
else
{
lean_object* v_s_2741_; 
lean_inc(v_pos_2736_);
v_s_2741_ = l_Lean_Parser_ParserState_next(v_s_2735_, v_c_2723_, v_pos_2736_);
lean_dec(v_pos_2736_);
v_r_2722_ = v_r_2738_;
v_s_2724_ = v_s_2741_;
goto _start;
}
}
v___jp_2743_:
{
uint32_t v___x_2744_; uint8_t v___x_2745_; 
v___x_2744_ = 95;
v___x_2745_ = lean_uint32_dec_eq(v_curr_2729_, v___x_2744_);
if (v___x_2745_ == 0)
{
uint8_t v___x_2746_; 
v___x_2746_ = l_Lean_isLetterLike(v_curr_2729_);
if (v___x_2746_ == 0)
{
lean_object* v___x_2747_; 
lean_dec(v_r_2722_);
v___x_2747_ = l_Lean_Parser_mkTokenAndFixPos(v_startPos_2719_, v_tk_2720_, v_c_2723_, v_s_2724_);
return v___x_2747_;
}
else
{
lean_inc(v_pos_2725_);
goto v___jp_2733_;
}
}
else
{
lean_inc(v_pos_2725_);
goto v___jp_2733_;
}
}
v___jp_2748_:
{
uint32_t v___x_2749_; uint8_t v___x_2750_; 
v___x_2749_ = 97;
v___x_2750_ = lean_uint32_dec_le(v___x_2749_, v_curr_2729_);
if (v___x_2750_ == 0)
{
goto v___jp_2743_;
}
else
{
uint32_t v___x_2751_; uint8_t v___x_2752_; 
v___x_2751_ = 122;
v___x_2752_ = lean_uint32_dec_le(v_curr_2729_, v___x_2751_);
if (v___x_2752_ == 0)
{
goto v___jp_2743_;
}
else
{
lean_inc(v_pos_2725_);
goto v___jp_2733_;
}
}
}
}
else
{
lean_object* v___f_2757_; lean_object* v_startPart_2758_; lean_object* v___x_2759_; lean_object* v_s_2760_; lean_object* v_pos_2761_; uint8_t v___x_2762_; 
v___f_2757_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__1));
v_startPart_2758_ = lean_string_utf8_next_fast(v_inputString_2728_, v_pos_2725_);
v___x_2759_ = l_Lean_Parser_ParserState_setPos(v_s_2724_, v_startPart_2758_);
v_s_2760_ = l_Lean_Parser_takeUntilFn(v___f_2757_, v_c_2723_, v___x_2759_);
v_pos_2761_ = lean_ctor_get(v_s_2760_, 2);
v___x_2762_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2726_, v_pos_2761_);
if (v___x_2762_ == 0)
{
lean_object* v_s_2763_; lean_object* v___x_2764_; lean_object* v_r_2765_; uint8_t v___x_2766_; 
lean_inc(v_pos_2761_);
v_s_2763_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2760_, v_c_2723_, v_pos_2761_);
v___x_2764_ = lean_string_utf8_extract(v_inputString_2728_, v_startPart_2758_, v_pos_2761_);
lean_dec(v_pos_2761_);
v_r_2765_ = l_Lean_Name_str___override(v_r_2722_, v___x_2764_);
v___x_2766_ = l_Lean_Parser_isIdCont(v_c_2723_, v_s_2763_);
if (v___x_2766_ == 0)
{
lean_object* v___x_2767_; 
v___x_2767_ = l_Lean_Parser_mkIdResult(v_startPos_2719_, v_tk_2720_, v_r_2765_, v_includeWhitespace_2721_, v_c_2723_, v_s_2763_);
return v___x_2767_;
}
else
{
lean_object* v_pos_2768_; lean_object* v_s_2769_; 
v_pos_2768_ = lean_ctor_get(v_s_2763_, 2);
lean_inc(v_pos_2768_);
v_s_2769_ = l_Lean_Parser_ParserState_next(v_s_2763_, v_c_2723_, v_pos_2768_);
lean_dec(v_pos_2768_);
v_r_2722_ = v_r_2765_;
v_s_2724_ = v_s_2769_;
goto _start;
}
}
else
{
lean_object* v___x_2771_; lean_object* v___x_2772_; 
lean_dec_ref(v_c_2723_);
lean_dec(v_r_2722_);
lean_dec(v_startPos_2719_);
v___x_2771_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__2));
v___x_2772_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_2760_, v___x_2771_, v_startPart_2758_);
return v___x_2772_;
}
}
}
else
{
lean_object* v___x_2773_; lean_object* v___x_2774_; 
lean_dec_ref(v_c_2723_);
lean_dec(v_r_2722_);
lean_dec(v_startPos_2719_);
v___x_2773_ = lean_box(0);
v___x_2774_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2724_, v___x_2773_);
return v___x_2774_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___boxed(lean_object* v_startPos_2775_, lean_object* v_tk_2776_, lean_object* v_includeWhitespace_2777_, lean_object* v_r_2778_, lean_object* v_c_2779_, lean_object* v_s_2780_){
_start:
{
uint8_t v_includeWhitespace_boxed_2781_; lean_object* v_res_2782_; 
v_includeWhitespace_boxed_2781_ = lean_unbox(v_includeWhitespace_2777_);
v_res_2782_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_startPos_2775_, v_tk_2776_, v_includeWhitespace_boxed_2781_, v_r_2778_, v_c_2779_, v_s_2780_);
lean_dec(v_tk_2776_);
return v_res_2782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identFnAux(lean_object* v_startPos_2783_, lean_object* v_tk_2784_, lean_object* v_r_2785_, uint8_t v_includeWhitespace_2786_, lean_object* v_c_2787_, lean_object* v_s_2788_){
_start:
{
lean_object* v___x_2789_; 
v___x_2789_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_startPos_2783_, v_tk_2784_, v_includeWhitespace_2786_, v_r_2785_, v_c_2787_, v_s_2788_);
return v___x_2789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identFnAux___boxed(lean_object* v_startPos_2790_, lean_object* v_tk_2791_, lean_object* v_r_2792_, lean_object* v_includeWhitespace_2793_, lean_object* v_c_2794_, lean_object* v_s_2795_){
_start:
{
uint8_t v_includeWhitespace_boxed_2796_; lean_object* v_res_2797_; 
v_includeWhitespace_boxed_2796_ = lean_unbox(v_includeWhitespace_2793_);
v_res_2797_ = l_Lean_Parser_identFnAux(v_startPos_2790_, v_tk_2791_, v_r_2792_, v_includeWhitespace_boxed_2796_, v_c_2794_, v_s_2795_);
lean_dec(v_tk_2791_);
return v_res_2797_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape(uint32_t v_c_2798_){
_start:
{
uint32_t v___x_2810_; uint8_t v___x_2811_; 
v___x_2810_ = 65;
v___x_2811_ = lean_uint32_dec_le(v___x_2810_, v_c_2798_);
if (v___x_2811_ == 0)
{
goto v___jp_2805_;
}
else
{
uint32_t v___x_2812_; uint8_t v___x_2813_; 
v___x_2812_ = 90;
v___x_2813_ = lean_uint32_dec_le(v_c_2798_, v___x_2812_);
if (v___x_2813_ == 0)
{
goto v___jp_2805_;
}
else
{
return v___x_2813_;
}
}
v___jp_2799_:
{
uint32_t v___x_2800_; uint8_t v___x_2801_; 
v___x_2800_ = 95;
v___x_2801_ = lean_uint32_dec_eq(v_c_2798_, v___x_2800_);
if (v___x_2801_ == 0)
{
uint8_t v___x_2802_; 
v___x_2802_ = l_Lean_isLetterLike(v_c_2798_);
if (v___x_2802_ == 0)
{
uint32_t v___x_2803_; uint8_t v___x_2804_; 
v___x_2803_ = l_Lean_idBeginEscape;
v___x_2804_ = lean_uint32_dec_eq(v_c_2798_, v___x_2803_);
return v___x_2804_;
}
else
{
return v___x_2802_;
}
}
else
{
return v___x_2801_;
}
}
v___jp_2805_:
{
uint32_t v___x_2806_; uint8_t v___x_2807_; 
v___x_2806_ = 97;
v___x_2807_ = lean_uint32_dec_le(v___x_2806_, v_c_2798_);
if (v___x_2807_ == 0)
{
goto v___jp_2799_;
}
else
{
uint32_t v___x_2808_; uint8_t v___x_2809_; 
v___x_2808_ = 122;
v___x_2809_ = lean_uint32_dec_le(v_c_2798_, v___x_2808_);
if (v___x_2809_ == 0)
{
goto v___jp_2799_;
}
else
{
return v___x_2809_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape___boxed(lean_object* v_c_2814_){
_start:
{
uint32_t v_c_boxed_2815_; uint8_t v_res_2816_; lean_object* v_r_2817_; 
v_c_boxed_2815_ = lean_unbox_uint32(v_c_2814_);
lean_dec(v_c_2814_);
v_res_2816_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape(v_c_boxed_2815_);
v_r_2817_ = lean_box(v_res_2816_);
return v_r_2817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux(lean_object* v_startPos_2819_, lean_object* v_c_2820_, lean_object* v_s_2821_){
_start:
{
lean_object* v___x_2822_; lean_object* v___x_2823_; uint8_t v___x_2824_; lean_object* v___x_2825_; lean_object* v_s_2826_; lean_object* v_stxStack_2827_; lean_object* v_errorMsg_2828_; uint8_t v___x_2829_; 
v___x_2822_ = lean_box(0);
v___x_2823_ = lean_box(0);
v___x_2824_ = 1;
v___x_2825_ = l_Lean_Parser_ParserState_next(v_s_2821_, v_c_2820_, v_startPos_2819_);
v_s_2826_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_startPos_2819_, v___x_2822_, v___x_2824_, v___x_2823_, v_c_2820_, v___x_2825_);
v_stxStack_2827_ = lean_ctor_get(v_s_2826_, 0);
v_errorMsg_2828_ = lean_ctor_get(v_s_2826_, 4);
v___x_2829_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_2828_, v___x_2822_);
if (v___x_2829_ == 0)
{
return v_s_2826_;
}
else
{
lean_object* v_stx_2830_; 
v_stx_2830_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2827_);
if (lean_obj_tag(v_stx_2830_) == 3)
{
lean_object* v_rawVal_2831_; lean_object* v_info_2832_; lean_object* v_str_2833_; lean_object* v_startPos_2834_; lean_object* v_stopPos_2835_; lean_object* v_s_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; 
v_rawVal_2831_ = lean_ctor_get(v_stx_2830_, 1);
lean_inc_ref(v_rawVal_2831_);
v_info_2832_ = lean_ctor_get(v_stx_2830_, 0);
lean_inc(v_info_2832_);
lean_dec_ref_known(v_stx_2830_, 4);
v_str_2833_ = lean_ctor_get(v_rawVal_2831_, 0);
lean_inc_ref(v_str_2833_);
v_startPos_2834_ = lean_ctor_get(v_rawVal_2831_, 1);
lean_inc(v_startPos_2834_);
v_stopPos_2835_ = lean_ctor_get(v_rawVal_2831_, 2);
lean_inc(v_stopPos_2835_);
lean_dec_ref(v_rawVal_2831_);
v_s_2836_ = l_Lean_Parser_ParserState_popSyntax(v_s_2826_);
v___x_2837_ = lean_string_utf8_extract(v_str_2833_, v_startPos_2834_, v_stopPos_2835_);
lean_dec(v_stopPos_2835_);
lean_dec(v_startPos_2834_);
lean_dec_ref(v_str_2833_);
v___x_2838_ = l_Lean_Syntax_mkNameLit(v___x_2837_, v_info_2832_);
v___x_2839_ = l_Lean_Parser_ParserState_pushSyntax(v_s_2836_, v___x_2838_);
return v___x_2839_;
}
else
{
lean_object* v___x_2840_; lean_object* v___x_2841_; 
lean_dec(v_stx_2830_);
v___x_2840_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux___closed__0));
v___x_2841_ = l_Lean_Parser_ParserState_mkError(v_s_2826_, v___x_2840_);
return v___x_2841_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_tokenFnAux(lean_object* v_c_2842_, lean_object* v_s_2843_){
_start:
{
lean_object* v_toInputContext_2844_; lean_object* v_pos_2845_; lean_object* v_tokens_2846_; lean_object* v_inputString_2847_; lean_object* v_endPos_2848_; uint32_t v_curr_2849_; uint32_t v___x_2850_; uint8_t v___x_2851_; uint8_t v___x_2852_; 
v_toInputContext_2844_ = lean_ctor_get(v_c_2842_, 0);
v_pos_2845_ = lean_ctor_get(v_s_2843_, 2);
v_tokens_2846_ = lean_ctor_get(v_c_2842_, 3);
v_inputString_2847_ = lean_ctor_get(v_toInputContext_2844_, 0);
v_endPos_2848_ = lean_ctor_get(v_toInputContext_2844_, 3);
v_curr_2849_ = lean_string_utf8_get(v_inputString_2847_, v_pos_2845_);
v___x_2850_ = 34;
v___x_2851_ = lean_uint32_dec_eq(v_curr_2849_, v___x_2850_);
v___x_2852_ = 1;
if (v___x_2851_ == 0)
{
uint32_t v___x_2885_; uint8_t v___x_2886_; 
v___x_2885_ = 39;
v___x_2886_ = lean_uint32_dec_eq(v_curr_2849_, v___x_2885_);
if (v___x_2886_ == 0)
{
goto v___jp_2879_;
}
else
{
lean_object* v___x_2887_; uint32_t v___x_2888_; uint8_t v___x_2889_; 
v___x_2887_ = lean_string_utf8_next(v_inputString_2847_, v_pos_2845_);
v___x_2888_ = lean_string_utf8_get(v_inputString_2847_, v___x_2887_);
lean_dec(v___x_2887_);
v___x_2889_ = lean_uint32_dec_eq(v___x_2888_, v___x_2885_);
if (v___x_2889_ == 0)
{
lean_object* v___x_2890_; lean_object* v___x_2891_; 
lean_inc(v_pos_2845_);
v___x_2890_ = l_Lean_Parser_ParserState_next(v_s_2843_, v_c_2842_, v_pos_2845_);
v___x_2891_ = l_Lean_Parser_charLitFnAux(v_pos_2845_, v_c_2842_, v___x_2890_);
return v___x_2891_;
}
else
{
goto v___jp_2879_;
}
}
}
else
{
lean_object* v___x_2892_; lean_object* v___x_2893_; 
lean_inc(v_pos_2845_);
v___x_2892_ = l_Lean_Parser_ParserState_next(v_s_2843_, v_c_2842_, v_pos_2845_);
v___x_2893_ = l_Lean_Parser_strLitFnAux(v_pos_2845_, v___x_2852_, v_c_2842_, v___x_2892_);
return v___x_2893_;
}
v___jp_2853_:
{
lean_object* v_tk_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; 
lean_inc(v_pos_2845_);
v_tk_2854_ = l_Lean_Data_Trie_matchPrefix___redArg(v_inputString_2847_, v_tokens_2846_, v_pos_2845_, v_endPos_2848_);
v___x_2855_ = lean_box(0);
v___x_2856_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_pos_2845_, v_tk_2854_, v___x_2852_, v___x_2855_, v_c_2842_, v_s_2843_);
lean_dec(v_tk_2854_);
return v___x_2856_;
}
v___jp_2857_:
{
uint32_t v___x_2858_; uint8_t v___x_2859_; 
v___x_2858_ = 98;
v___x_2859_ = lean_uint32_dec_eq(v_curr_2849_, v___x_2858_);
if (v___x_2859_ == 0)
{
goto v___jp_2853_;
}
else
{
lean_object* v___x_2860_; uint32_t v___x_2861_; uint8_t v___x_2862_; 
v___x_2860_ = lean_string_utf8_next(v_inputString_2847_, v_pos_2845_);
v___x_2861_ = lean_string_utf8_get(v_inputString_2847_, v___x_2860_);
v___x_2862_ = lean_uint32_dec_eq(v___x_2861_, v___x_2850_);
if (v___x_2862_ == 0)
{
lean_dec(v___x_2860_);
goto v___jp_2853_;
}
else
{
lean_object* v___x_2863_; lean_object* v___x_2864_; 
v___x_2863_ = l_Lean_Parser_ParserState_next(v_s_2843_, v_c_2842_, v___x_2860_);
lean_dec(v___x_2860_);
v___x_2864_ = l_Lean_Parser_byteStrLitFnAux(v_pos_2845_, v_c_2842_, v___x_2863_);
return v___x_2864_;
}
}
}
v___jp_2865_:
{
uint32_t v___x_2866_; uint8_t v___x_2867_; 
v___x_2866_ = 114;
v___x_2867_ = lean_uint32_dec_eq(v_curr_2849_, v___x_2866_);
if (v___x_2867_ == 0)
{
goto v___jp_2857_;
}
else
{
lean_object* v___x_2868_; uint8_t v___x_2869_; 
v___x_2868_ = lean_string_utf8_next(v_inputString_2847_, v_pos_2845_);
v___x_2869_ = l_Lean_Parser_isRawStrLitStart(v_c_2842_, v___x_2868_);
if (v___x_2869_ == 0)
{
goto v___jp_2857_;
}
else
{
lean_object* v___x_2870_; lean_object* v___x_2871_; 
v___x_2870_ = l_Lean_Parser_ParserState_next(v_s_2843_, v_c_2842_, v_pos_2845_);
v___x_2871_ = l_Lean_Parser_rawStrLitFnAux(v_pos_2845_, v_c_2842_, v___x_2870_);
return v___x_2871_;
}
}
}
v___jp_2872_:
{
uint32_t v___x_2873_; uint8_t v___x_2874_; 
v___x_2873_ = 96;
v___x_2874_ = lean_uint32_dec_eq(v_curr_2849_, v___x_2873_);
if (v___x_2874_ == 0)
{
goto v___jp_2865_;
}
else
{
lean_object* v___x_2875_; uint32_t v___x_2876_; uint8_t v___x_2877_; 
v___x_2875_ = lean_string_utf8_next(v_inputString_2847_, v_pos_2845_);
v___x_2876_ = lean_string_utf8_get(v_inputString_2847_, v___x_2875_);
lean_dec(v___x_2875_);
v___x_2877_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape(v___x_2876_);
if (v___x_2877_ == 0)
{
goto v___jp_2865_;
}
else
{
lean_object* v___x_2878_; 
v___x_2878_ = l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux(v_pos_2845_, v_c_2842_, v_s_2843_);
return v___x_2878_;
}
}
}
v___jp_2879_:
{
uint32_t v___x_2880_; uint8_t v___x_2881_; 
v___x_2880_ = 48;
v___x_2881_ = lean_uint32_dec_le(v___x_2880_, v_curr_2849_);
if (v___x_2881_ == 0)
{
lean_inc(v_pos_2845_);
goto v___jp_2872_;
}
else
{
uint32_t v___x_2882_; uint8_t v___x_2883_; 
v___x_2882_ = 57;
v___x_2883_ = lean_uint32_dec_le(v_curr_2849_, v___x_2882_);
if (v___x_2883_ == 0)
{
lean_inc(v_pos_2845_);
goto v___jp_2872_;
}
else
{
lean_object* v___x_2884_; 
v___x_2884_ = l_Lean_Parser_numberFnAux(v___x_2852_, v_c_2842_, v_s_2843_);
return v___x_2884_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_updateTokenCache(lean_object* v_startPos_2894_, lean_object* v_s_2895_){
_start:
{
lean_object* v_cache_2896_; lean_object* v_errorMsg_2897_; 
v_cache_2896_ = lean_ctor_get(v_s_2895_, 3);
lean_inc_ref(v_cache_2896_);
v_errorMsg_2897_ = lean_ctor_get(v_s_2895_, 4);
if (lean_obj_tag(v_errorMsg_2897_) == 0)
{
lean_object* v_stxStack_2898_; lean_object* v_lhsPrec_2899_; lean_object* v_pos_2900_; lean_object* v_recoveredErrors_2901_; lean_object* v_parserCache_2902_; lean_object* v___x_2904_; uint8_t v_isShared_2905_; uint8_t v_isSharedCheck_2927_; 
v_stxStack_2898_ = lean_ctor_get(v_s_2895_, 0);
v_lhsPrec_2899_ = lean_ctor_get(v_s_2895_, 1);
v_pos_2900_ = lean_ctor_get(v_s_2895_, 2);
v_recoveredErrors_2901_ = lean_ctor_get(v_s_2895_, 5);
v_parserCache_2902_ = lean_ctor_get(v_cache_2896_, 1);
v_isSharedCheck_2927_ = !lean_is_exclusive(v_cache_2896_);
if (v_isSharedCheck_2927_ == 0)
{
lean_object* v_unused_2928_; 
v_unused_2928_ = lean_ctor_get(v_cache_2896_, 0);
lean_dec(v_unused_2928_);
v___x_2904_ = v_cache_2896_;
v_isShared_2905_ = v_isSharedCheck_2927_;
goto v_resetjp_2903_;
}
else
{
lean_inc(v_parserCache_2902_);
lean_dec(v_cache_2896_);
v___x_2904_ = lean_box(0);
v_isShared_2905_ = v_isSharedCheck_2927_;
goto v_resetjp_2903_;
}
v_resetjp_2903_:
{
lean_object* v___x_2906_; lean_object* v___x_2907_; uint8_t v___x_2908_; 
v___x_2906_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_2898_);
v___x_2907_ = lean_unsigned_to_nat(0u);
v___x_2908_ = lean_nat_dec_eq(v___x_2906_, v___x_2907_);
lean_dec(v___x_2906_);
if (v___x_2908_ == 0)
{
lean_object* v___x_2910_; uint8_t v_isShared_2911_; uint8_t v_isSharedCheck_2920_; 
lean_inc_ref(v_recoveredErrors_2901_);
lean_inc(v_pos_2900_);
lean_inc(v_lhsPrec_2899_);
lean_inc(v_errorMsg_2897_);
lean_inc_ref(v_stxStack_2898_);
v_isSharedCheck_2920_ = !lean_is_exclusive(v_s_2895_);
if (v_isSharedCheck_2920_ == 0)
{
lean_object* v_unused_2921_; lean_object* v_unused_2922_; lean_object* v_unused_2923_; lean_object* v_unused_2924_; lean_object* v_unused_2925_; lean_object* v_unused_2926_; 
v_unused_2921_ = lean_ctor_get(v_s_2895_, 5);
lean_dec(v_unused_2921_);
v_unused_2922_ = lean_ctor_get(v_s_2895_, 4);
lean_dec(v_unused_2922_);
v_unused_2923_ = lean_ctor_get(v_s_2895_, 3);
lean_dec(v_unused_2923_);
v_unused_2924_ = lean_ctor_get(v_s_2895_, 2);
lean_dec(v_unused_2924_);
v_unused_2925_ = lean_ctor_get(v_s_2895_, 1);
lean_dec(v_unused_2925_);
v_unused_2926_ = lean_ctor_get(v_s_2895_, 0);
lean_dec(v_unused_2926_);
v___x_2910_ = v_s_2895_;
v_isShared_2911_ = v_isSharedCheck_2920_;
goto v_resetjp_2909_;
}
else
{
lean_dec(v_s_2895_);
v___x_2910_ = lean_box(0);
v_isShared_2911_ = v_isSharedCheck_2920_;
goto v_resetjp_2909_;
}
v_resetjp_2909_:
{
lean_object* v_tk_2912_; lean_object* v___x_2913_; lean_object* v___x_2915_; 
v_tk_2912_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2898_);
lean_inc(v_pos_2900_);
v___x_2913_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2913_, 0, v_startPos_2894_);
lean_ctor_set(v___x_2913_, 1, v_pos_2900_);
lean_ctor_set(v___x_2913_, 2, v_tk_2912_);
if (v_isShared_2905_ == 0)
{
lean_ctor_set(v___x_2904_, 0, v___x_2913_);
v___x_2915_ = v___x_2904_;
goto v_reusejp_2914_;
}
else
{
lean_object* v_reuseFailAlloc_2919_; 
v_reuseFailAlloc_2919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2919_, 0, v___x_2913_);
lean_ctor_set(v_reuseFailAlloc_2919_, 1, v_parserCache_2902_);
v___x_2915_ = v_reuseFailAlloc_2919_;
goto v_reusejp_2914_;
}
v_reusejp_2914_:
{
lean_object* v___x_2917_; 
if (v_isShared_2911_ == 0)
{
lean_ctor_set(v___x_2910_, 3, v___x_2915_);
v___x_2917_ = v___x_2910_;
goto v_reusejp_2916_;
}
else
{
lean_object* v_reuseFailAlloc_2918_; 
v_reuseFailAlloc_2918_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2918_, 0, v_stxStack_2898_);
lean_ctor_set(v_reuseFailAlloc_2918_, 1, v_lhsPrec_2899_);
lean_ctor_set(v_reuseFailAlloc_2918_, 2, v_pos_2900_);
lean_ctor_set(v_reuseFailAlloc_2918_, 3, v___x_2915_);
lean_ctor_set(v_reuseFailAlloc_2918_, 4, v_errorMsg_2897_);
lean_ctor_set(v_reuseFailAlloc_2918_, 5, v_recoveredErrors_2901_);
v___x_2917_ = v_reuseFailAlloc_2918_;
goto v_reusejp_2916_;
}
v_reusejp_2916_:
{
return v___x_2917_;
}
}
}
}
else
{
lean_del_object(v___x_2904_);
lean_dec_ref(v_parserCache_2902_);
lean_dec(v_startPos_2894_);
return v_s_2895_;
}
}
}
else
{
lean_dec_ref(v_cache_2896_);
lean_dec(v_startPos_2894_);
return v_s_2895_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenFn(lean_object* v_expected_2929_, lean_object* v_c_2930_, lean_object* v_s_2931_){
_start:
{
lean_object* v_pos_2932_; lean_object* v_cache_2933_; lean_object* v_toInputContext_2934_; uint8_t v___x_2935_; 
v_pos_2932_ = lean_ctor_get(v_s_2931_, 2);
v_cache_2933_ = lean_ctor_get(v_s_2931_, 3);
v_toInputContext_2934_ = lean_ctor_get(v_c_2930_, 0);
v___x_2935_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2934_, v_pos_2932_);
if (v___x_2935_ == 0)
{
lean_object* v_tokenCache_2936_; lean_object* v_startPos_2937_; lean_object* v_stopPos_2938_; lean_object* v_token_2939_; uint8_t v_decide_2940_; 
lean_dec(v_expected_2929_);
v_tokenCache_2936_ = lean_ctor_get(v_cache_2933_, 0);
v_startPos_2937_ = lean_ctor_get(v_tokenCache_2936_, 0);
v_stopPos_2938_ = lean_ctor_get(v_tokenCache_2936_, 1);
v_token_2939_ = lean_ctor_get(v_tokenCache_2936_, 2);
v_decide_2940_ = lean_nat_dec_eq(v_startPos_2937_, v_pos_2932_);
if (v_decide_2940_ == 0)
{
lean_object* v_s_2941_; lean_object* v___x_2942_; 
lean_inc(v_pos_2932_);
v_s_2941_ = l___private_Lean_Parser_Basic_0__Lean_Parser_tokenFnAux(v_c_2930_, v_s_2931_);
v___x_2942_ = l___private_Lean_Parser_Basic_0__Lean_Parser_updateTokenCache(v_pos_2932_, v_s_2941_);
return v___x_2942_;
}
else
{
lean_object* v_s_2943_; lean_object* v___x_2944_; 
lean_inc(v_token_2939_);
lean_inc(v_stopPos_2938_);
lean_dec_ref(v_c_2930_);
v_s_2943_ = l_Lean_Parser_ParserState_pushSyntax(v_s_2931_, v_token_2939_);
v___x_2944_ = l_Lean_Parser_ParserState_setPos(v_s_2943_, v_stopPos_2938_);
return v___x_2944_;
}
}
else
{
lean_object* v___x_2945_; 
lean_dec_ref(v_c_2930_);
v___x_2945_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2931_, v_expected_2929_);
return v___x_2945_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_peekTokenAux(lean_object* v_c_2946_, lean_object* v_s_2947_){
_start:
{
lean_object* v_pos_2948_; lean_object* v_iniSz_2949_; lean_object* v___x_2950_; lean_object* v_s_2951_; lean_object* v_errorMsg_2952_; 
v_pos_2948_ = lean_ctor_get(v_s_2947_, 2);
lean_inc(v_pos_2948_);
v_iniSz_2949_ = l_Lean_Parser_ParserState_stackSize(v_s_2947_);
v___x_2950_ = lean_box(0);
v_s_2951_ = l_Lean_Parser_tokenFn(v___x_2950_, v_c_2946_, v_s_2947_);
v_errorMsg_2952_ = lean_ctor_get(v_s_2951_, 4);
lean_inc(v_errorMsg_2952_);
if (lean_obj_tag(v_errorMsg_2952_) == 1)
{
lean_object* v___x_2954_; uint8_t v_isShared_2955_; uint8_t v_isSharedCheck_2961_; 
v_isSharedCheck_2961_ = !lean_is_exclusive(v_errorMsg_2952_);
if (v_isSharedCheck_2961_ == 0)
{
lean_object* v_unused_2962_; 
v_unused_2962_ = lean_ctor_get(v_errorMsg_2952_, 0);
lean_dec(v_unused_2962_);
v___x_2954_ = v_errorMsg_2952_;
v_isShared_2955_ = v_isSharedCheck_2961_;
goto v_resetjp_2953_;
}
else
{
lean_dec(v_errorMsg_2952_);
v___x_2954_ = lean_box(0);
v_isShared_2955_ = v_isSharedCheck_2961_;
goto v_resetjp_2953_;
}
v_resetjp_2953_:
{
lean_object* v___x_2956_; lean_object* v___x_2958_; 
lean_inc_ref(v_s_2951_);
v___x_2956_ = l_Lean_Parser_ParserState_restore(v_s_2951_, v_iniSz_2949_, v_pos_2948_);
lean_dec(v_iniSz_2949_);
if (v_isShared_2955_ == 0)
{
lean_ctor_set_tag(v___x_2954_, 0);
lean_ctor_set(v___x_2954_, 0, v_s_2951_);
v___x_2958_ = v___x_2954_;
goto v_reusejp_2957_;
}
else
{
lean_object* v_reuseFailAlloc_2960_; 
v_reuseFailAlloc_2960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2960_, 0, v_s_2951_);
v___x_2958_ = v_reuseFailAlloc_2960_;
goto v_reusejp_2957_;
}
v_reusejp_2957_:
{
lean_object* v___x_2959_; 
v___x_2959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2959_, 0, v___x_2956_);
lean_ctor_set(v___x_2959_, 1, v___x_2958_);
return v___x_2959_;
}
}
}
else
{
lean_object* v_stxStack_2963_; lean_object* v_stx_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___x_2967_; 
lean_dec(v_errorMsg_2952_);
v_stxStack_2963_ = lean_ctor_get(v_s_2951_, 0);
v_stx_2964_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2963_);
v___x_2965_ = l_Lean_Parser_ParserState_restore(v_s_2951_, v_iniSz_2949_, v_pos_2948_);
lean_dec(v_iniSz_2949_);
v___x_2966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2966_, 0, v_stx_2964_);
v___x_2967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2967_, 0, v___x_2965_);
lean_ctor_set(v___x_2967_, 1, v___x_2966_);
return v___x_2967_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_peekToken(lean_object* v_c_2968_, lean_object* v_s_2969_){
_start:
{
lean_object* v_cache_2970_; lean_object* v_tokenCache_2971_; lean_object* v___x_2973_; uint8_t v_isShared_2974_; uint8_t v_isSharedCheck_2984_; 
v_cache_2970_ = lean_ctor_get(v_s_2969_, 3);
lean_inc_ref(v_cache_2970_);
v_tokenCache_2971_ = lean_ctor_get(v_cache_2970_, 0);
v_isSharedCheck_2984_ = !lean_is_exclusive(v_cache_2970_);
if (v_isSharedCheck_2984_ == 0)
{
lean_object* v_unused_2985_; 
v_unused_2985_ = lean_ctor_get(v_cache_2970_, 1);
lean_dec(v_unused_2985_);
v___x_2973_ = v_cache_2970_;
v_isShared_2974_ = v_isSharedCheck_2984_;
goto v_resetjp_2972_;
}
else
{
lean_inc(v_tokenCache_2971_);
lean_dec(v_cache_2970_);
v___x_2973_ = lean_box(0);
v_isShared_2974_ = v_isSharedCheck_2984_;
goto v_resetjp_2972_;
}
v_resetjp_2972_:
{
lean_object* v_pos_2975_; lean_object* v_startPos_2976_; lean_object* v_token_2977_; uint8_t v_decide_2978_; 
v_pos_2975_ = lean_ctor_get(v_s_2969_, 2);
v_startPos_2976_ = lean_ctor_get(v_tokenCache_2971_, 0);
lean_inc(v_startPos_2976_);
v_token_2977_ = lean_ctor_get(v_tokenCache_2971_, 2);
lean_inc(v_token_2977_);
lean_dec_ref(v_tokenCache_2971_);
v_decide_2978_ = lean_nat_dec_eq(v_startPos_2976_, v_pos_2975_);
lean_dec(v_startPos_2976_);
if (v_decide_2978_ == 0)
{
lean_object* v___x_2979_; 
lean_dec(v_token_2977_);
lean_del_object(v___x_2973_);
v___x_2979_ = l_Lean_Parser_peekTokenAux(v_c_2968_, v_s_2969_);
return v___x_2979_;
}
else
{
lean_object* v___x_2980_; lean_object* v___x_2982_; 
lean_dec_ref(v_c_2968_);
v___x_2980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2980_, 0, v_token_2977_);
if (v_isShared_2974_ == 0)
{
lean_ctor_set(v___x_2973_, 1, v___x_2980_);
lean_ctor_set(v___x_2973_, 0, v_s_2969_);
v___x_2982_ = v___x_2973_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2983_; 
v_reuseFailAlloc_2983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2983_, 0, v_s_2969_);
lean_ctor_set(v_reuseFailAlloc_2983_, 1, v___x_2980_);
v___x_2982_ = v_reuseFailAlloc_2983_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
return v___x_2982_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawIdentFn(uint8_t v_includeWhitespace_2986_, lean_object* v_c_2987_, lean_object* v_s_2988_){
_start:
{
lean_object* v_pos_2989_; lean_object* v_toInputContext_2990_; uint8_t v___x_2991_; 
v_pos_2989_ = lean_ctor_get(v_s_2988_, 2);
v_toInputContext_2990_ = lean_ctor_get(v_c_2987_, 0);
v___x_2991_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2990_, v_pos_2989_);
if (v___x_2991_ == 0)
{
lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; 
lean_inc(v_pos_2989_);
v___x_2992_ = lean_box(0);
v___x_2993_ = lean_box(0);
v___x_2994_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_pos_2989_, v___x_2992_, v_includeWhitespace_2986_, v___x_2993_, v_c_2987_, v_s_2988_);
return v___x_2994_;
}
else
{
lean_object* v___x_2995_; lean_object* v___x_2996_; 
lean_dec_ref(v_c_2987_);
v___x_2995_ = lean_box(0);
v___x_2996_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2988_, v___x_2995_);
return v___x_2996_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawIdentFn___boxed(lean_object* v_includeWhitespace_2997_, lean_object* v_c_2998_, lean_object* v_s_2999_){
_start:
{
uint8_t v_includeWhitespace_boxed_3000_; lean_object* v_res_3001_; 
v_includeWhitespace_boxed_3000_ = lean_unbox(v_includeWhitespace_2997_);
v_res_3001_ = l_Lean_Parser_rawIdentFn(v_includeWhitespace_boxed_3000_, v_c_2998_, v_s_2999_);
return v_res_3001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_satisfySymbolFn(lean_object* v_p_3002_, lean_object* v_expected_3003_, lean_object* v_c_3004_, lean_object* v_s_3005_){
_start:
{
lean_object* v_pos_3006_; lean_object* v_s_3007_; lean_object* v_stxStack_3008_; lean_object* v_errorMsg_3009_; lean_object* v___x_3010_; uint8_t v___x_3011_; 
v_pos_3006_ = lean_ctor_get(v_s_3005_, 2);
lean_inc(v_pos_3006_);
lean_inc(v_expected_3003_);
v_s_3007_ = l_Lean_Parser_tokenFn(v_expected_3003_, v_c_3004_, v_s_3005_);
v_stxStack_3008_ = lean_ctor_get(v_s_3007_, 0);
v_errorMsg_3009_ = lean_ctor_get(v_s_3007_, 4);
v___x_3010_ = lean_box(0);
v___x_3011_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3009_, v___x_3010_);
if (v___x_3011_ == 0)
{
lean_dec(v_pos_3006_);
lean_dec(v_expected_3003_);
lean_dec_ref(v_p_3002_);
return v_s_3007_;
}
else
{
lean_object* v___x_3012_; 
v___x_3012_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3008_);
if (lean_obj_tag(v___x_3012_) == 2)
{
lean_object* v_val_3013_; lean_object* v___x_3014_; uint8_t v___x_3015_; 
v_val_3013_ = lean_ctor_get(v___x_3012_, 1);
lean_inc_ref(v_val_3013_);
lean_dec_ref_known(v___x_3012_, 2);
v___x_3014_ = lean_apply_1(v_p_3002_, v_val_3013_);
v___x_3015_ = lean_unbox(v___x_3014_);
if (v___x_3015_ == 0)
{
lean_object* v___x_3016_; 
v___x_3016_ = l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(v_s_3007_, v_expected_3003_, v_pos_3006_);
return v___x_3016_;
}
else
{
lean_dec(v_pos_3006_);
lean_dec(v_expected_3003_);
return v_s_3007_;
}
}
else
{
lean_object* v___x_3017_; 
lean_dec(v___x_3012_);
lean_dec_ref(v_p_3002_);
v___x_3017_ = l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(v_s_3007_, v_expected_3003_, v_pos_3006_);
return v___x_3017_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_symbolFnAux___lam__0(lean_object* v_sym_3018_, lean_object* v_s_3019_){
_start:
{
uint8_t v___x_3020_; 
v___x_3020_ = lean_string_dec_eq(v_s_3019_, v_sym_3018_);
return v___x_3020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFnAux___lam__0___boxed(lean_object* v_sym_3021_, lean_object* v_s_3022_){
_start:
{
uint8_t v_res_3023_; lean_object* v_r_3024_; 
v_res_3023_ = l_Lean_Parser_symbolFnAux___lam__0(v_sym_3021_, v_s_3022_);
lean_dec_ref(v_s_3022_);
lean_dec_ref(v_sym_3021_);
v_r_3024_ = lean_box(v_res_3023_);
return v_r_3024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFnAux(lean_object* v_sym_3025_, lean_object* v_errorMsg_3026_, lean_object* v_a_3027_, lean_object* v_a_3028_){
_start:
{
lean_object* v___f_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; 
v___f_3029_ = lean_alloc_closure((void*)(l_Lean_Parser_symbolFnAux___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3029_, 0, v_sym_3025_);
v___x_3030_ = lean_box(0);
v___x_3031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3031_, 0, v_errorMsg_3026_);
lean_ctor_set(v___x_3031_, 1, v___x_3030_);
v___x_3032_ = l_Lean_Parser_satisfySymbolFn(v___f_3029_, v___x_3031_, v_a_3027_, v_a_3028_);
return v___x_3032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolInfo___lam__0(lean_object* v_sym_3033_, lean_object* v_tks_3034_){
_start:
{
lean_object* v___x_3035_; 
v___x_3035_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3035_, 0, v_sym_3033_);
lean_ctor_set(v___x_3035_, 1, v_tks_3034_);
return v___x_3035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolInfo(lean_object* v_sym_3036_){
_start:
{
lean_object* v___f_3037_; lean_object* v___f_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; 
lean_inc_ref(v_sym_3036_);
v___f_3037_ = lean_alloc_closure((void*)(l_Lean_Parser_symbolInfo___lam__0), 2, 1);
lean_closure_set(v___f_3037_, 0, v_sym_3036_);
v___f_3038_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
v___x_3039_ = lean_box(0);
v___x_3040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3040_, 0, v_sym_3036_);
lean_ctor_set(v___x_3040_, 1, v___x_3039_);
v___x_3041_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3041_, 0, v___x_3040_);
v___x_3042_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3042_, 0, v___f_3037_);
lean_ctor_set(v___x_3042_, 1, v___f_3038_);
lean_ctor_set(v___x_3042_, 2, v___x_3041_);
return v___x_3042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFn(lean_object* v_sym_3043_, lean_object* v_a_3044_, lean_object* v_a_3045_){
_start:
{
lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3046_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3047_ = lean_string_append(v___x_3046_, v_sym_3043_);
v___x_3048_ = lean_string_append(v___x_3047_, v___x_3046_);
v___x_3049_ = l_Lean_Parser_symbolFnAux(v_sym_3043_, v___x_3048_, v_a_3044_, v_a_3045_);
return v___x_3049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolNoAntiquot(lean_object* v_sym_3050_){
_start:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v_str_3055_; lean_object* v_startInclusive_3056_; lean_object* v_endExclusive_3057_; lean_object* v_sym_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3051_ = lean_unsigned_to_nat(0u);
v___x_3052_ = lean_string_utf8_byte_size(v_sym_3050_);
v___x_3053_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3053_, 0, v_sym_3050_);
lean_ctor_set(v___x_3053_, 1, v___x_3051_);
lean_ctor_set(v___x_3053_, 2, v___x_3052_);
v___x_3054_ = l_String_Slice_trimAscii(v___x_3053_);
v_str_3055_ = lean_ctor_get(v___x_3054_, 0);
lean_inc_ref(v_str_3055_);
v_startInclusive_3056_ = lean_ctor_get(v___x_3054_, 1);
lean_inc(v_startInclusive_3056_);
v_endExclusive_3057_ = lean_ctor_get(v___x_3054_, 2);
lean_inc(v_endExclusive_3057_);
lean_dec_ref(v___x_3054_);
v_sym_3058_ = lean_string_utf8_extract_fast(v_str_3055_, v_startInclusive_3056_, v_endExclusive_3057_);
lean_dec(v_endExclusive_3057_);
lean_dec(v_startInclusive_3056_);
lean_dec_ref(v_str_3055_);
lean_inc_ref(v_sym_3058_);
v___x_3059_ = l_Lean_Parser_symbolInfo(v_sym_3058_);
v___x_3060_ = lean_alloc_closure((void*)(l_Lean_Parser_symbolFn), 3, 1);
lean_closure_set(v___x_3060_, 0, v_sym_3058_);
v___x_3061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3061_, 0, v___x_3059_);
lean_ctor_set(v___x_3061_, 1, v___x_3060_);
return v___x_3061_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolFnAux(lean_object* v_sym_3062_, lean_object* v_errorMsg_3063_, lean_object* v_c_3064_, lean_object* v_s_3065_){
_start:
{
lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v_s_3068_; lean_object* v_stxStack_3072_; lean_object* v_errorMsg_3073_; lean_object* v___x_3074_; uint8_t v___x_3075_; 
v___x_3066_ = lean_box(0);
lean_inc_ref(v_errorMsg_3063_);
v___x_3067_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3067_, 0, v_errorMsg_3063_);
lean_ctor_set(v___x_3067_, 1, v___x_3066_);
v_s_3068_ = l_Lean_Parser_tokenFn(v___x_3067_, v_c_3064_, v_s_3065_);
v_stxStack_3072_ = lean_ctor_get(v_s_3068_, 0);
v_errorMsg_3073_ = lean_ctor_get(v_s_3068_, 4);
v___x_3074_ = lean_box(0);
v___x_3075_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3073_, v___x_3074_);
if (v___x_3075_ == 0)
{
lean_dec_ref(v_errorMsg_3063_);
lean_dec_ref(v_sym_3062_);
return v_s_3068_;
}
else
{
lean_object* v___x_3076_; 
v___x_3076_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3072_);
switch(lean_obj_tag(v___x_3076_))
{
case 2:
{
lean_object* v_val_3077_; uint8_t v___x_3078_; 
v_val_3077_ = lean_ctor_get(v___x_3076_, 1);
lean_inc_ref(v_val_3077_);
lean_dec_ref_known(v___x_3076_, 2);
v___x_3078_ = lean_string_dec_eq(v_sym_3062_, v_val_3077_);
lean_dec_ref(v_val_3077_);
lean_dec_ref(v_sym_3062_);
if (v___x_3078_ == 0)
{
goto v___jp_3069_;
}
else
{
lean_dec_ref(v_errorMsg_3063_);
return v_s_3068_;
}
}
case 3:
{
lean_object* v_rawVal_3079_; lean_object* v_info_3080_; lean_object* v_str_3081_; lean_object* v_startPos_3082_; lean_object* v_stopPos_3083_; lean_object* v___x_3084_; uint8_t v___x_3085_; 
v_rawVal_3079_ = lean_ctor_get(v___x_3076_, 1);
lean_inc_ref(v_rawVal_3079_);
v_info_3080_ = lean_ctor_get(v___x_3076_, 0);
lean_inc(v_info_3080_);
lean_dec_ref_known(v___x_3076_, 4);
v_str_3081_ = lean_ctor_get(v_rawVal_3079_, 0);
lean_inc_ref(v_str_3081_);
v_startPos_3082_ = lean_ctor_get(v_rawVal_3079_, 1);
lean_inc(v_startPos_3082_);
v_stopPos_3083_ = lean_ctor_get(v_rawVal_3079_, 2);
lean_inc(v_stopPos_3083_);
lean_dec_ref(v_rawVal_3079_);
v___x_3084_ = lean_string_utf8_extract(v_str_3081_, v_startPos_3082_, v_stopPos_3083_);
lean_dec(v_stopPos_3083_);
lean_dec(v_startPos_3082_);
lean_dec_ref(v_str_3081_);
v___x_3085_ = lean_string_dec_eq(v_sym_3062_, v___x_3084_);
lean_dec_ref(v___x_3084_);
if (v___x_3085_ == 0)
{
lean_dec(v_info_3080_);
lean_dec_ref(v_sym_3062_);
goto v___jp_3069_;
}
else
{
lean_object* v_s_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; 
lean_dec_ref(v_errorMsg_3063_);
v_s_3086_ = l_Lean_Parser_ParserState_popSyntax(v_s_3068_);
v___x_3087_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3087_, 0, v_info_3080_);
lean_ctor_set(v___x_3087_, 1, v_sym_3062_);
v___x_3088_ = l_Lean_Parser_ParserState_pushSyntax(v_s_3086_, v___x_3087_);
return v___x_3088_;
}
}
default: 
{
lean_dec(v___x_3076_);
lean_dec_ref(v_sym_3062_);
goto v___jp_3069_;
}
}
}
v___jp_3069_:
{
lean_object* v___x_3070_; lean_object* v___x_3071_; 
v___x_3070_ = lean_unsigned_to_nat(0u);
v___x_3071_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3068_, v_errorMsg_3063_, v___x_3070_);
return v___x_3071_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolFn(lean_object* v_sym_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_){
_start:
{
lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; 
v___x_3092_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3093_ = lean_string_append(v___x_3092_, v_sym_3089_);
v___x_3094_ = lean_string_append(v___x_3093_, v___x_3092_);
v___x_3095_ = l_Lean_Parser_nonReservedSymbolFnAux(v_sym_3089_, v___x_3094_, v_a_3090_, v_a_3091_);
return v___x_3095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolInfo(lean_object* v_sym_3100_, uint8_t v_includeIdent_3101_){
_start:
{
lean_object* v___f_3102_; lean_object* v___f_3103_; 
v___f_3102_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__0));
v___f_3103_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
if (v_includeIdent_3101_ == 0)
{
lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; 
v___x_3104_ = lean_box(0);
v___x_3105_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3105_, 0, v_sym_3100_);
lean_ctor_set(v___x_3105_, 1, v___x_3104_);
v___x_3106_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3106_, 0, v___x_3105_);
v___x_3107_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3107_, 0, v___f_3102_);
lean_ctor_set(v___x_3107_, 1, v___f_3103_);
lean_ctor_set(v___x_3107_, 2, v___x_3106_);
return v___x_3107_;
}
else
{
lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; 
v___x_3108_ = ((lean_object*)(l_Lean_Parser_nonReservedSymbolInfo___closed__1));
v___x_3109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3109_, 0, v_sym_3100_);
lean_ctor_set(v___x_3109_, 1, v___x_3108_);
v___x_3110_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3110_, 0, v___x_3109_);
v___x_3111_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3111_, 0, v___f_3102_);
lean_ctor_set(v___x_3111_, 1, v___f_3103_);
lean_ctor_set(v___x_3111_, 2, v___x_3110_);
return v___x_3111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolInfo___boxed(lean_object* v_sym_3112_, lean_object* v_includeIdent_3113_){
_start:
{
uint8_t v_includeIdent_boxed_3114_; lean_object* v_res_3115_; 
v_includeIdent_boxed_3114_ = lean_unbox(v_includeIdent_3113_);
v_res_3115_ = l_Lean_Parser_nonReservedSymbolInfo(v_sym_3112_, v_includeIdent_boxed_3114_);
return v_res_3115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolNoAntiquot(lean_object* v_sym_3116_, uint8_t v_includeIdent_3117_){
_start:
{
lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v_str_3122_; lean_object* v_startInclusive_3123_; lean_object* v_endExclusive_3124_; lean_object* v_sym_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; 
v___x_3118_ = lean_unsigned_to_nat(0u);
v___x_3119_ = lean_string_utf8_byte_size(v_sym_3116_);
v___x_3120_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3120_, 0, v_sym_3116_);
lean_ctor_set(v___x_3120_, 1, v___x_3118_);
lean_ctor_set(v___x_3120_, 2, v___x_3119_);
v___x_3121_ = l_String_Slice_trimAscii(v___x_3120_);
v_str_3122_ = lean_ctor_get(v___x_3121_, 0);
lean_inc_ref(v_str_3122_);
v_startInclusive_3123_ = lean_ctor_get(v___x_3121_, 1);
lean_inc(v_startInclusive_3123_);
v_endExclusive_3124_ = lean_ctor_get(v___x_3121_, 2);
lean_inc(v_endExclusive_3124_);
lean_dec_ref(v___x_3121_);
v_sym_3125_ = lean_string_utf8_extract_fast(v_str_3122_, v_startInclusive_3123_, v_endExclusive_3124_);
lean_dec(v_endExclusive_3124_);
lean_dec(v_startInclusive_3123_);
lean_dec_ref(v_str_3122_);
lean_inc_ref(v_sym_3125_);
v___x_3126_ = l_Lean_Parser_nonReservedSymbolInfo(v_sym_3125_, v_includeIdent_3117_);
v___x_3127_ = lean_alloc_closure((void*)(l_Lean_Parser_nonReservedSymbolFn), 3, 1);
lean_closure_set(v___x_3127_, 0, v_sym_3125_);
v___x_3128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3128_, 0, v___x_3126_);
lean_ctor_set(v___x_3128_, 1, v___x_3127_);
return v___x_3128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolNoAntiquot___boxed(lean_object* v_sym_3129_, lean_object* v_includeIdent_3130_){
_start:
{
uint8_t v_includeIdent_boxed_3131_; lean_object* v_res_3132_; 
v_includeIdent_boxed_3131_ = lean_unbox(v_includeIdent_3130_);
v_res_3132_ = l_Lean_Parser_nonReservedSymbolNoAntiquot(v_sym_3129_, v_includeIdent_boxed_3131_);
return v_res_3132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse(lean_object* v_sym_3133_, lean_object* v_errorMsg_3134_, lean_object* v_j_3135_, lean_object* v_c_3136_, lean_object* v_s_3137_){
_start:
{
uint8_t v___x_3138_; 
v___x_3138_ = lean_string_utf8_at_end(v_sym_3133_, v_j_3135_);
if (v___x_3138_ == 0)
{
lean_object* v_pos_3139_; lean_object* v_toInputContext_3140_; uint8_t v___x_3141_; 
v_pos_3139_ = lean_ctor_get(v_s_3137_, 2);
v_toInputContext_3140_ = lean_ctor_get(v_c_3136_, 0);
v___x_3141_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_3140_, v_pos_3139_);
if (v___x_3141_ == 0)
{
lean_object* v_inputString_3142_; uint32_t v___x_3143_; uint32_t v___x_3144_; uint8_t v___x_3145_; 
v_inputString_3142_ = lean_ctor_get(v_toInputContext_3140_, 0);
v___x_3143_ = lean_string_utf8_get_fast(v_sym_3133_, v_j_3135_);
v___x_3144_ = lean_string_utf8_get_fast(v_inputString_3142_, v_pos_3139_);
v___x_3145_ = lean_uint32_dec_eq(v___x_3143_, v___x_3144_);
if (v___x_3145_ == 0)
{
lean_object* v___x_3146_; 
lean_dec(v_j_3135_);
v___x_3146_ = l_Lean_Parser_ParserState_mkError(v_s_3137_, v_errorMsg_3134_);
return v___x_3146_;
}
else
{
lean_object* v___x_3147_; lean_object* v___x_3148_; 
lean_inc(v_pos_3139_);
v___x_3147_ = lean_string_utf8_next_fast(v_sym_3133_, v_j_3135_);
lean_dec(v_j_3135_);
v___x_3148_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_3137_, v_c_3136_, v_pos_3139_);
lean_dec(v_pos_3139_);
v_j_3135_ = v___x_3147_;
v_s_3137_ = v___x_3148_;
goto _start;
}
}
else
{
lean_object* v___x_3150_; 
lean_dec(v_j_3135_);
v___x_3150_ = l_Lean_Parser_ParserState_mkError(v_s_3137_, v_errorMsg_3134_);
return v___x_3150_;
}
}
else
{
lean_dec(v_j_3135_);
lean_dec_ref(v_errorMsg_3134_);
return v_s_3137_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse___boxed(lean_object* v_sym_3151_, lean_object* v_errorMsg_3152_, lean_object* v_j_3153_, lean_object* v_c_3154_, lean_object* v_s_3155_){
_start:
{
lean_object* v_res_3156_; 
v_res_3156_ = l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse(v_sym_3151_, v_errorMsg_3152_, v_j_3153_, v_c_3154_, v_s_3155_);
lean_dec_ref(v_c_3154_);
lean_dec_ref(v_sym_3151_);
return v_res_3156_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strAux(lean_object* v_sym_3157_, lean_object* v_errorMsg_3158_, lean_object* v_j_3159_, lean_object* v_c_3160_, lean_object* v_s_3161_){
_start:
{
lean_object* v___x_3162_; 
v___x_3162_ = l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse(v_sym_3157_, v_errorMsg_3158_, v_j_3159_, v_c_3160_, v_s_3161_);
return v___x_3162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strAux___boxed(lean_object* v_sym_3163_, lean_object* v_errorMsg_3164_, lean_object* v_j_3165_, lean_object* v_c_3166_, lean_object* v_s_3167_){
_start:
{
lean_object* v_res_3168_; 
v_res_3168_ = l_Lean_Parser_strAux(v_sym_3163_, v_errorMsg_3164_, v_j_3165_, v_c_3166_, v_s_3167_);
lean_dec_ref(v_c_3166_);
lean_dec_ref(v_sym_3163_);
return v_res_3168_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(lean_object* v_as_3169_, lean_object* v_i_3170_){
_start:
{
lean_object* v_zero_3171_; uint8_t v_isZero_3172_; 
v_zero_3171_ = lean_unsigned_to_nat(0u);
v_isZero_3172_ = lean_nat_dec_eq(v_i_3170_, v_zero_3171_);
if (v_isZero_3172_ == 1)
{
lean_object* v___x_3173_; 
lean_dec(v_i_3170_);
v___x_3173_ = lean_box(0);
return v___x_3173_;
}
else
{
lean_object* v_one_3174_; lean_object* v_n_3175_; lean_object* v___x_3176_; uint8_t v___x_3177_; 
v_one_3174_ = lean_unsigned_to_nat(1u);
v_n_3175_ = lean_nat_sub(v_i_3170_, v_one_3174_);
lean_dec(v_i_3170_);
v___x_3176_ = l_Subarray_get___redArg(v_as_3169_, v_n_3175_);
v___x_3177_ = l_Lean_Syntax_isNone(v___x_3176_);
if (v___x_3177_ == 0)
{
lean_object* v___x_3178_; 
lean_dec(v_n_3175_);
v___x_3178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3178_, 0, v___x_3176_);
return v___x_3178_;
}
else
{
lean_dec(v___x_3176_);
v_i_3170_ = v_n_3175_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg___boxed(lean_object* v_as_3180_, lean_object* v_i_3181_){
_start:
{
lean_object* v_res_3182_; 
v_res_3182_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(v_as_3180_, v_i_3181_);
lean_dec_ref(v_as_3180_);
return v_res_3182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone(lean_object* v_stack_3183_){
_start:
{
lean_object* v___x_3184_; lean_object* v_start_3185_; lean_object* v_stop_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; 
v___x_3184_ = l_Lean_Parser_SyntaxStack_toSubarray(v_stack_3183_);
v_start_3185_ = lean_ctor_get(v___x_3184_, 1);
v_stop_3186_ = lean_ctor_get(v___x_3184_, 2);
v___x_3187_ = lean_nat_sub(v_stop_3186_, v_start_3185_);
v___x_3188_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(v___x_3184_, v___x_3187_);
lean_dec_ref(v___x_3184_);
if (!lean_is_scalar(v___x_3188_))
{
lean_object* v_val_3190_; 
v_val_3190_ = lean_ctor_get(v___x_3188_, 0);
lean_inc(v_val_3190_);
lean_dec_ref_known(v___x_3188_, 1);
return v_val_3190_;
}
else
{
lean_object* v___x_3189_; 
v___x_3189_ = lean_box(0);
return v___x_3189_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0(lean_object* v_as_3191_, lean_object* v_i_3192_, lean_object* v_a_3193_){
_start:
{
lean_object* v___x_3194_; 
v___x_3194_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(v_as_3191_, v_i_3192_);
return v___x_3194_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___boxed(lean_object* v_as_3195_, lean_object* v_i_3196_, lean_object* v_a_3197_){
_start:
{
lean_object* v_res_3198_; 
v_res_3198_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0(v_as_3195_, v_i_3196_, v_a_3197_);
lean_dec_ref(v_as_3195_);
return v_res_3198_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailWs(lean_object* v_prev_3199_){
_start:
{
lean_object* v___x_3200_; 
v___x_3200_ = l_Lean_Syntax_getTailInfo(v_prev_3199_);
if (lean_obj_tag(v___x_3200_) == 0)
{
lean_object* v_trailing_3201_; lean_object* v_startPos_3202_; lean_object* v_stopPos_3203_; uint8_t v___x_3204_; 
v_trailing_3201_ = lean_ctor_get(v___x_3200_, 2);
lean_inc_ref(v_trailing_3201_);
lean_dec_ref_known(v___x_3200_, 4);
v_startPos_3202_ = lean_ctor_get(v_trailing_3201_, 1);
lean_inc(v_startPos_3202_);
v_stopPos_3203_ = lean_ctor_get(v_trailing_3201_, 2);
lean_inc(v_stopPos_3203_);
lean_dec_ref(v_trailing_3201_);
v___x_3204_ = lean_nat_dec_lt(v_startPos_3202_, v_stopPos_3203_);
lean_dec(v_stopPos_3203_);
lean_dec(v_startPos_3202_);
return v___x_3204_;
}
else
{
uint8_t v___x_3205_; 
lean_dec(v___x_3200_);
v___x_3205_ = 0;
return v___x_3205_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailWs___boxed(lean_object* v_prev_3206_){
_start:
{
uint8_t v_res_3207_; lean_object* v_r_3208_; 
v_res_3207_ = l_Lean_Parser_checkTailWs(v_prev_3206_);
lean_dec(v_prev_3206_);
v_r_3208_ = lean_box(v_res_3207_);
return v_r_3208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn___redArg(lean_object* v_errorMsg_3209_, lean_object* v_s_3210_){
_start:
{
lean_object* v_stxStack_3211_; lean_object* v_prev_3212_; uint8_t v___x_3213_; 
v_stxStack_3211_ = lean_ctor_get(v_s_3210_, 0);
lean_inc_ref(v_stxStack_3211_);
v_prev_3212_ = l___private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone(v_stxStack_3211_);
v___x_3213_ = l_Lean_Parser_checkTailWs(v_prev_3212_);
lean_dec(v_prev_3212_);
if (v___x_3213_ == 0)
{
lean_object* v___x_3214_; 
v___x_3214_ = l_Lean_Parser_ParserState_mkError(v_s_3210_, v_errorMsg_3209_);
return v___x_3214_;
}
else
{
lean_dec_ref(v_errorMsg_3209_);
return v_s_3210_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn(lean_object* v_errorMsg_3215_, lean_object* v_x_3216_, lean_object* v_s_3217_){
_start:
{
lean_object* v___x_3218_; 
v___x_3218_ = l_Lean_Parser_checkWsBeforeFn___redArg(v_errorMsg_3215_, v_s_3217_);
return v___x_3218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn___boxed(lean_object* v_errorMsg_3219_, lean_object* v_x_3220_, lean_object* v_s_3221_){
_start:
{
lean_object* v_res_3222_; 
v_res_3222_ = l_Lean_Parser_checkWsBeforeFn(v_errorMsg_3219_, v_x_3220_, v_s_3221_);
lean_dec_ref(v_x_3220_);
return v_res_3222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBefore(lean_object* v_errorMsg_3223_){
_start:
{
lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; 
v___x_3224_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3225_ = lean_alloc_closure((void*)(l_Lean_Parser_checkWsBeforeFn___boxed), 3, 1);
lean_closure_set(v___x_3225_, 0, v_errorMsg_3223_);
v___x_3226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3226_, 0, v___x_3224_);
lean_ctor_set(v___x_3226_, 1, v___x_3225_);
return v___x_3226_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1(){
_start:
{
lean_object* v___x_3234_; lean_object* v___x_3235_; 
v___x_3234_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__1));
v___x_3235_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_3234_, v___x_3235_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___boxed(lean_object* v_a_3238_){
_start:
{
lean_object* v_res_3239_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1();
v_res_3239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3239_, 0, _res.v0);
}
return v_res_3239_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_checkTailLinebreak_spec__0(lean_object* v_msg_3240_){
_start:
{
lean_object* v___x_3241_; lean_object* v___x_3242_; 
v___x_3241_ = l_String_instInhabitedSlice;
v___x_3242_ = lean_panic_fn_borrowed(v___x_3241_, v_msg_3240_);
return v___x_3242_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(lean_object* v_s_3243_, lean_object* v_a_3244_, uint8_t v_b_3245_){
_start:
{
lean_object* v_str_3246_; lean_object* v_startInclusive_3247_; lean_object* v_endExclusive_3248_; lean_object* v___x_3249_; uint8_t v_decide_3250_; 
v_str_3246_ = lean_ctor_get(v_s_3243_, 0);
v_startInclusive_3247_ = lean_ctor_get(v_s_3243_, 1);
v_endExclusive_3248_ = lean_ctor_get(v_s_3243_, 2);
v___x_3249_ = lean_nat_sub(v_endExclusive_3248_, v_startInclusive_3247_);
v_decide_3250_ = lean_nat_dec_eq(v_a_3244_, v___x_3249_);
lean_dec(v___x_3249_);
if (v_decide_3250_ == 0)
{
uint32_t v___x_3251_; lean_object* v___x_3252_; uint32_t v___x_3253_; uint8_t v___x_3254_; 
v___x_3251_ = 10;
v___x_3252_ = lean_nat_add(v_startInclusive_3247_, v_a_3244_);
lean_dec(v_a_3244_);
v___x_3253_ = lean_string_utf8_get_fast(v_str_3246_, v___x_3252_);
v___x_3254_ = lean_uint32_dec_eq(v___x_3253_, v___x_3251_);
if (v___x_3254_ == 0)
{
lean_object* v___x_3255_; lean_object* v___x_3256_; 
v___x_3255_ = lean_string_utf8_next_fast(v_str_3246_, v___x_3252_);
lean_dec(v___x_3252_);
v___x_3256_ = lean_nat_sub(v___x_3255_, v_startInclusive_3247_);
v_a_3244_ = v___x_3256_;
v_b_3245_ = v___x_3254_;
goto _start;
}
else
{
lean_dec(v___x_3252_);
return v___x_3254_;
}
}
else
{
lean_dec(v_a_3244_);
return v_b_3245_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg___boxed(lean_object* v_s_3258_, lean_object* v_a_3259_, lean_object* v_b_3260_){
_start:
{
uint8_t v_b_boxed_3261_; uint8_t v_res_3262_; lean_object* v_r_3263_; 
v_b_boxed_3261_ = lean_unbox(v_b_3260_);
v_res_3262_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(v_s_3258_, v_a_3259_, v_b_boxed_3261_);
lean_dec_ref(v_s_3258_);
v_r_3263_ = lean_box(v_res_3262_);
return v_r_3263_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(lean_object* v_s_3264_){
_start:
{
lean_object* v_searcher_3265_; uint8_t v___x_3266_; uint8_t v___x_3267_; 
v_searcher_3265_ = lean_unsigned_to_nat(0u);
v___x_3266_ = 0;
v___x_3267_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(v_s_3264_, v_searcher_3265_, v___x_3266_);
return v___x_3267_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1___boxed(lean_object* v_s_3268_){
_start:
{
uint8_t v_res_3269_; lean_object* v_r_3270_; 
v_res_3269_ = l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(v_s_3268_);
lean_dec_ref(v_s_3268_);
v_r_3270_ = lean_box(v_res_3269_);
return v_r_3270_;
}
}
static lean_object* _init_l_Lean_Parser_checkTailLinebreak___closed__3(void){
_start:
{
lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; 
v___x_3274_ = ((lean_object*)(l_Lean_Parser_checkTailLinebreak___closed__2));
v___x_3275_ = lean_unsigned_to_nat(14u);
v___x_3276_ = lean_unsigned_to_nat(22u);
v___x_3277_ = ((lean_object*)(l_Lean_Parser_checkTailLinebreak___closed__1));
v___x_3278_ = ((lean_object*)(l_Lean_Parser_checkTailLinebreak___closed__0));
v___x_3279_ = l_mkPanicMessageWithDecl(v___x_3278_, v___x_3277_, v___x_3276_, v___x_3275_, v___x_3274_);
return v___x_3279_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailLinebreak(lean_object* v_prev_3280_){
_start:
{
lean_object* v___x_3285_; 
v___x_3285_ = l_Lean_Syntax_getTailInfo(v_prev_3280_);
if (lean_obj_tag(v___x_3285_) == 0)
{
lean_object* v_trailing_3286_; lean_object* v_str_3287_; lean_object* v_startPos_3288_; lean_object* v_stopPos_3289_; lean_object* v___x_3291_; uint8_t v_isShared_3292_; uint8_t v_isSharedCheck_3300_; 
v_trailing_3286_ = lean_ctor_get(v___x_3285_, 2);
lean_inc_ref(v_trailing_3286_);
lean_dec_ref_known(v___x_3285_, 4);
v_str_3287_ = lean_ctor_get(v_trailing_3286_, 0);
v_startPos_3288_ = lean_ctor_get(v_trailing_3286_, 1);
v_stopPos_3289_ = lean_ctor_get(v_trailing_3286_, 2);
v_isSharedCheck_3300_ = !lean_is_exclusive(v_trailing_3286_);
if (v_isSharedCheck_3300_ == 0)
{
v___x_3291_ = v_trailing_3286_;
v_isShared_3292_ = v_isSharedCheck_3300_;
goto v_resetjp_3290_;
}
else
{
lean_inc(v_stopPos_3289_);
lean_inc(v_startPos_3288_);
lean_inc(v_str_3287_);
lean_dec(v_trailing_3286_);
v___x_3291_ = lean_box(0);
v_isShared_3292_ = v_isSharedCheck_3300_;
goto v_resetjp_3290_;
}
v_resetjp_3290_:
{
uint8_t v___x_3293_; 
v___x_3293_ = lean_string_is_valid_pos(v_str_3287_, v_startPos_3288_);
if (v___x_3293_ == 0)
{
lean_del_object(v___x_3291_);
lean_dec(v_stopPos_3289_);
lean_dec(v_startPos_3288_);
lean_dec_ref(v_str_3287_);
goto v___jp_3281_;
}
else
{
uint8_t v___x_3294_; 
v___x_3294_ = lean_string_is_valid_pos(v_str_3287_, v_stopPos_3289_);
if (v___x_3294_ == 0)
{
lean_del_object(v___x_3291_);
lean_dec(v_stopPos_3289_);
lean_dec(v_startPos_3288_);
lean_dec_ref(v_str_3287_);
goto v___jp_3281_;
}
else
{
uint8_t v___x_3295_; 
v___x_3295_ = lean_nat_dec_le(v_startPos_3288_, v_stopPos_3289_);
if (v___x_3295_ == 0)
{
lean_del_object(v___x_3291_);
lean_dec(v_stopPos_3289_);
lean_dec(v_startPos_3288_);
lean_dec_ref(v_str_3287_);
goto v___jp_3281_;
}
else
{
lean_object* v___x_3297_; 
if (v_isShared_3292_ == 0)
{
v___x_3297_ = v___x_3291_;
goto v_reusejp_3296_;
}
else
{
lean_object* v_reuseFailAlloc_3299_; 
v_reuseFailAlloc_3299_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3299_, 0, v_str_3287_);
lean_ctor_set(v_reuseFailAlloc_3299_, 1, v_startPos_3288_);
lean_ctor_set(v_reuseFailAlloc_3299_, 2, v_stopPos_3289_);
v___x_3297_ = v_reuseFailAlloc_3299_;
goto v_reusejp_3296_;
}
v_reusejp_3296_:
{
uint8_t v___x_3298_; 
v___x_3298_ = l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(v___x_3297_);
lean_dec_ref(v___x_3297_);
return v___x_3298_;
}
}
}
}
}
}
else
{
uint8_t v___x_3301_; 
lean_dec(v___x_3285_);
v___x_3301_ = 0;
return v___x_3301_;
}
v___jp_3281_:
{
lean_object* v___x_3282_; lean_object* v___x_3283_; uint8_t v___x_3284_; 
v___x_3282_ = lean_obj_once(&l_Lean_Parser_checkTailLinebreak___closed__3, &l_Lean_Parser_checkTailLinebreak___closed__3_once, _init_l_Lean_Parser_checkTailLinebreak___closed__3);
v___x_3283_ = l_panic___at___00Lean_Parser_checkTailLinebreak_spec__0(v___x_3282_);
v___x_3284_ = l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(v___x_3283_);
lean_dec_ref(v___x_3283_);
return v___x_3284_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailLinebreak___boxed(lean_object* v_prev_3302_){
_start:
{
uint8_t v_res_3303_; lean_object* v_r_3304_; 
v_res_3303_ = l_Lean_Parser_checkTailLinebreak(v_prev_3302_);
lean_dec(v_prev_3302_);
v_r_3304_ = lean_box(v_res_3303_);
return v_r_3304_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1(lean_object* v_s_3305_, lean_object* v_inst_3306_, lean_object* v_R_3307_, lean_object* v_a_3308_, uint8_t v_b_3309_, lean_object* v_c_3310_){
_start:
{
uint8_t v___x_3311_; 
v___x_3311_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(v_s_3305_, v_a_3308_, v_b_3309_);
return v___x_3311_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___boxed(lean_object* v_s_3312_, lean_object* v_inst_3313_, lean_object* v_R_3314_, lean_object* v_a_3315_, lean_object* v_b_3316_, lean_object* v_c_3317_){
_start:
{
uint8_t v_b_boxed_3318_; uint8_t v_res_3319_; lean_object* v_r_3320_; 
v_b_boxed_3318_ = lean_unbox(v_b_3316_);
v_res_3319_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1(v_s_3312_, v_inst_3313_, v_R_3314_, v_a_3315_, v_b_boxed_3318_, v_c_3317_);
lean_dec_ref(v_s_3312_);
v_r_3320_ = lean_box(v_res_3319_);
return v_r_3320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn___redArg(lean_object* v_errorMsg_3321_, lean_object* v_s_3322_){
_start:
{
lean_object* v_stxStack_3323_; lean_object* v_prev_3324_; uint8_t v___x_3325_; 
v_stxStack_3323_ = lean_ctor_get(v_s_3322_, 0);
v_prev_3324_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3323_);
v___x_3325_ = l_Lean_Parser_checkTailLinebreak(v_prev_3324_);
lean_dec(v_prev_3324_);
if (v___x_3325_ == 0)
{
lean_object* v___x_3326_; 
v___x_3326_ = l_Lean_Parser_ParserState_mkError(v_s_3322_, v_errorMsg_3321_);
return v___x_3326_;
}
else
{
lean_dec_ref(v_errorMsg_3321_);
return v_s_3322_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn(lean_object* v_errorMsg_3327_, lean_object* v_x_3328_, lean_object* v_s_3329_){
_start:
{
lean_object* v___x_3330_; 
v___x_3330_ = l_Lean_Parser_checkLinebreakBeforeFn___redArg(v_errorMsg_3327_, v_s_3329_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn___boxed(lean_object* v_errorMsg_3331_, lean_object* v_x_3332_, lean_object* v_s_3333_){
_start:
{
lean_object* v_res_3334_; 
v_res_3334_ = l_Lean_Parser_checkLinebreakBeforeFn(v_errorMsg_3331_, v_x_3332_, v_s_3333_);
lean_dec_ref(v_x_3332_);
return v_res_3334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBefore(lean_object* v_errorMsg_3335_){
_start:
{
lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; 
v___x_3336_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3337_ = lean_alloc_closure((void*)(l_Lean_Parser_checkLinebreakBeforeFn___boxed), 3, 1);
lean_closure_set(v___x_3337_, 0, v_errorMsg_3335_);
v___x_3338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3338_, 0, v___x_3336_);
lean_ctor_set(v___x_3338_, 1, v___x_3337_);
return v___x_3338_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1(){
_start:
{
lean_object* v___x_3346_; lean_object* v___x_3347_; 
v___x_3346_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__1));
v___x_3347_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_3346_, v___x_3347_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___boxed(lean_object* v_a_3350_){
_start:
{
lean_object* v_res_3351_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1();
v_res_3351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3351_, 0, _res.v0);
}
return v_res_3351_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailNoWs(lean_object* v_prev_3352_){
_start:
{
lean_object* v___x_3353_; 
v___x_3353_ = l_Lean_Syntax_getTailInfo(v_prev_3352_);
if (lean_obj_tag(v___x_3353_) == 0)
{
lean_object* v_trailing_3354_; lean_object* v_startPos_3355_; lean_object* v_stopPos_3356_; uint8_t v_decide_3357_; 
v_trailing_3354_ = lean_ctor_get(v___x_3353_, 2);
lean_inc_ref(v_trailing_3354_);
lean_dec_ref_known(v___x_3353_, 4);
v_startPos_3355_ = lean_ctor_get(v_trailing_3354_, 1);
lean_inc(v_startPos_3355_);
v_stopPos_3356_ = lean_ctor_get(v_trailing_3354_, 2);
lean_inc(v_stopPos_3356_);
lean_dec_ref(v_trailing_3354_);
v_decide_3357_ = lean_nat_dec_eq(v_stopPos_3356_, v_startPos_3355_);
lean_dec(v_startPos_3355_);
lean_dec(v_stopPos_3356_);
return v_decide_3357_;
}
else
{
uint8_t v___x_3358_; 
lean_dec(v___x_3353_);
v___x_3358_ = 0;
return v___x_3358_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailNoWs___boxed(lean_object* v_prev_3359_){
_start:
{
uint8_t v_res_3360_; lean_object* v_r_3361_; 
v_res_3360_ = l_Lean_Parser_checkTailNoWs(v_prev_3359_);
lean_dec(v_prev_3359_);
v_r_3361_ = lean_box(v_res_3360_);
return v_r_3361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn___redArg(lean_object* v_errorMsg_3362_, lean_object* v_s_3363_){
_start:
{
lean_object* v_stxStack_3364_; lean_object* v_prev_3365_; uint8_t v___x_3366_; 
v_stxStack_3364_ = lean_ctor_get(v_s_3363_, 0);
lean_inc_ref(v_stxStack_3364_);
v_prev_3365_ = l___private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone(v_stxStack_3364_);
v___x_3366_ = l_Lean_Parser_checkTailNoWs(v_prev_3365_);
lean_dec(v_prev_3365_);
if (v___x_3366_ == 0)
{
lean_object* v___x_3367_; 
v___x_3367_ = l_Lean_Parser_ParserState_mkError(v_s_3363_, v_errorMsg_3362_);
return v___x_3367_;
}
else
{
lean_dec_ref(v_errorMsg_3362_);
return v_s_3363_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn(lean_object* v_errorMsg_3368_, lean_object* v_x_3369_, lean_object* v_s_3370_){
_start:
{
lean_object* v___x_3371_; 
v___x_3371_ = l_Lean_Parser_checkNoWsBeforeFn___redArg(v_errorMsg_3368_, v_s_3370_);
return v___x_3371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn___boxed(lean_object* v_errorMsg_3372_, lean_object* v_x_3373_, lean_object* v_s_3374_){
_start:
{
lean_object* v_res_3375_; 
v_res_3375_ = l_Lean_Parser_checkNoWsBeforeFn(v_errorMsg_3372_, v_x_3373_, v_s_3374_);
lean_dec_ref(v_x_3373_);
return v_res_3375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBefore(lean_object* v_errorMsg_3376_){
_start:
{
lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; 
v___x_3377_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3378_ = lean_alloc_closure((void*)(l_Lean_Parser_checkNoWsBeforeFn___boxed), 3, 1);
lean_closure_set(v___x_3378_, 0, v_errorMsg_3376_);
v___x_3379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3379_, 0, v___x_3377_);
lean_ctor_set(v___x_3379_, 1, v___x_3378_);
return v___x_3379_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1(){
_start:
{
lean_object* v___x_3387_; lean_object* v___x_3388_; 
v___x_3387_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__1));
v___x_3388_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_3387_, v___x_3388_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___boxed(lean_object* v_a_3391_){
_start:
{
lean_object* v_res_3392_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1();
v_res_3392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3392_, 0, _res.v0);
}
return v_res_3392_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_unicodeSymbolFnAux___lam__0(lean_object* v_sym_3393_, lean_object* v_asciiSym_3394_, lean_object* v_s_3395_){
_start:
{
uint8_t v___x_3396_; 
v___x_3396_ = lean_string_dec_eq(v_s_3395_, v_sym_3393_);
if (v___x_3396_ == 0)
{
uint8_t v___x_3397_; 
v___x_3397_ = lean_string_dec_eq(v_s_3395_, v_asciiSym_3394_);
return v___x_3397_;
}
else
{
return v___x_3396_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFnAux___lam__0___boxed(lean_object* v_sym_3398_, lean_object* v_asciiSym_3399_, lean_object* v_s_3400_){
_start:
{
uint8_t v_res_3401_; lean_object* v_r_3402_; 
v_res_3401_ = l_Lean_Parser_unicodeSymbolFnAux___lam__0(v_sym_3398_, v_asciiSym_3399_, v_s_3400_);
lean_dec_ref(v_s_3400_);
lean_dec_ref(v_asciiSym_3399_);
lean_dec_ref(v_sym_3398_);
v_r_3402_ = lean_box(v_res_3401_);
return v_r_3402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFnAux(lean_object* v_sym_3403_, lean_object* v_asciiSym_3404_, lean_object* v_expected_3405_, lean_object* v_a_3406_, lean_object* v_a_3407_){
_start:
{
lean_object* v___f_3408_; lean_object* v___x_3409_; 
v___f_3408_ = lean_alloc_closure((void*)(l_Lean_Parser_unicodeSymbolFnAux___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3408_, 0, v_sym_3403_);
lean_closure_set(v___f_3408_, 1, v_asciiSym_3404_);
v___x_3409_ = l_Lean_Parser_satisfySymbolFn(v___f_3408_, v_expected_3405_, v_a_3406_, v_a_3407_);
return v___x_3409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolInfo___lam__0(lean_object* v_asciiSym_3410_, lean_object* v_sym_3411_, lean_object* v_tks_3412_){
_start:
{
lean_object* v___x_3413_; lean_object* v___x_3414_; 
v___x_3413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3413_, 0, v_asciiSym_3410_);
lean_ctor_set(v___x_3413_, 1, v_tks_3412_);
v___x_3414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3414_, 0, v_sym_3411_);
lean_ctor_set(v___x_3414_, 1, v___x_3413_);
return v___x_3414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolInfo(lean_object* v_sym_3415_, lean_object* v_asciiSym_3416_){
_start:
{
lean_object* v___f_3417_; lean_object* v___f_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; 
lean_inc_ref(v_sym_3415_);
lean_inc_ref(v_asciiSym_3416_);
v___f_3417_ = lean_alloc_closure((void*)(l_Lean_Parser_unicodeSymbolInfo___lam__0), 3, 2);
lean_closure_set(v___f_3417_, 0, v_asciiSym_3416_);
lean_closure_set(v___f_3417_, 1, v_sym_3415_);
v___f_3418_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
v___x_3419_ = lean_box(0);
v___x_3420_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3420_, 0, v_asciiSym_3416_);
lean_ctor_set(v___x_3420_, 1, v___x_3419_);
v___x_3421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3421_, 0, v_sym_3415_);
lean_ctor_set(v___x_3421_, 1, v___x_3420_);
v___x_3422_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3422_, 0, v___x_3421_);
v___x_3423_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3423_, 0, v___f_3417_);
lean_ctor_set(v___x_3423_, 1, v___f_3418_);
lean_ctor_set(v___x_3423_, 2, v___x_3422_);
return v___x_3423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFn(lean_object* v_sym_3425_, lean_object* v_asciiSym_3426_, lean_object* v_a_3427_, lean_object* v_a_3428_){
_start:
{
lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; 
v___x_3429_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3430_ = lean_string_append(v___x_3429_, v_sym_3425_);
v___x_3431_ = ((lean_object*)(l_Lean_Parser_unicodeSymbolFn___closed__0));
v___x_3432_ = lean_string_append(v___x_3430_, v___x_3431_);
v___x_3433_ = lean_string_append(v___x_3432_, v_asciiSym_3426_);
v___x_3434_ = lean_string_append(v___x_3433_, v___x_3429_);
v___x_3435_ = lean_box(0);
v___x_3436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3436_, 0, v___x_3434_);
lean_ctor_set(v___x_3436_, 1, v___x_3435_);
v___x_3437_ = l_Lean_Parser_unicodeSymbolFnAux(v_sym_3425_, v_asciiSym_3426_, v___x_3436_, v_a_3427_, v_a_3428_);
return v___x_3437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(lean_object* v_sym_3438_, lean_object* v_asciiSym_3439_){
_start:
{
lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v_str_3444_; lean_object* v_startInclusive_3445_; lean_object* v_endExclusive_3446_; lean_object* v___x_3448_; uint8_t v_isShared_3449_; uint8_t v_isSharedCheck_3463_; 
v___x_3440_ = lean_unsigned_to_nat(0u);
v___x_3441_ = lean_string_utf8_byte_size(v_sym_3438_);
v___x_3442_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3442_, 0, v_sym_3438_);
lean_ctor_set(v___x_3442_, 1, v___x_3440_);
lean_ctor_set(v___x_3442_, 2, v___x_3441_);
v___x_3443_ = l_String_Slice_trimAscii(v___x_3442_);
v_str_3444_ = lean_ctor_get(v___x_3443_, 0);
v_startInclusive_3445_ = lean_ctor_get(v___x_3443_, 1);
v_endExclusive_3446_ = lean_ctor_get(v___x_3443_, 2);
v_isSharedCheck_3463_ = !lean_is_exclusive(v___x_3443_);
if (v_isSharedCheck_3463_ == 0)
{
v___x_3448_ = v___x_3443_;
v_isShared_3449_ = v_isSharedCheck_3463_;
goto v_resetjp_3447_;
}
else
{
lean_inc(v_endExclusive_3446_);
lean_inc(v_startInclusive_3445_);
lean_inc(v_str_3444_);
lean_dec(v___x_3443_);
v___x_3448_ = lean_box(0);
v_isShared_3449_ = v_isSharedCheck_3463_;
goto v_resetjp_3447_;
}
v_resetjp_3447_:
{
lean_object* v___x_3450_; lean_object* v___x_3452_; 
v___x_3450_ = lean_string_utf8_byte_size(v_asciiSym_3439_);
if (v_isShared_3449_ == 0)
{
lean_ctor_set(v___x_3448_, 2, v___x_3450_);
lean_ctor_set(v___x_3448_, 1, v___x_3440_);
lean_ctor_set(v___x_3448_, 0, v_asciiSym_3439_);
v___x_3452_ = v___x_3448_;
goto v_reusejp_3451_;
}
else
{
lean_object* v_reuseFailAlloc_3462_; 
v_reuseFailAlloc_3462_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3462_, 0, v_asciiSym_3439_);
lean_ctor_set(v_reuseFailAlloc_3462_, 1, v___x_3440_);
lean_ctor_set(v_reuseFailAlloc_3462_, 2, v___x_3450_);
v___x_3452_ = v_reuseFailAlloc_3462_;
goto v_reusejp_3451_;
}
v_reusejp_3451_:
{
lean_object* v___x_3453_; lean_object* v_str_3454_; lean_object* v_startInclusive_3455_; lean_object* v_endExclusive_3456_; lean_object* v_sym_3457_; lean_object* v_asciiSym_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; 
v___x_3453_ = l_String_Slice_trimAscii(v___x_3452_);
v_str_3454_ = lean_ctor_get(v___x_3453_, 0);
lean_inc_ref(v_str_3454_);
v_startInclusive_3455_ = lean_ctor_get(v___x_3453_, 1);
lean_inc(v_startInclusive_3455_);
v_endExclusive_3456_ = lean_ctor_get(v___x_3453_, 2);
lean_inc(v_endExclusive_3456_);
lean_dec_ref(v___x_3453_);
v_sym_3457_ = lean_string_utf8_extract_fast(v_str_3444_, v_startInclusive_3445_, v_endExclusive_3446_);
lean_dec(v_endExclusive_3446_);
lean_dec(v_startInclusive_3445_);
lean_dec_ref(v_str_3444_);
v_asciiSym_3458_ = lean_string_utf8_extract_fast(v_str_3454_, v_startInclusive_3455_, v_endExclusive_3456_);
lean_dec(v_endExclusive_3456_);
lean_dec(v_startInclusive_3455_);
lean_dec_ref(v_str_3454_);
lean_inc_ref(v_asciiSym_3458_);
lean_inc_ref(v_sym_3457_);
v___x_3459_ = l_Lean_Parser_unicodeSymbolInfo(v_sym_3457_, v_asciiSym_3458_);
v___x_3460_ = lean_alloc_closure((void*)(l_Lean_Parser_unicodeSymbolFn), 4, 2);
lean_closure_set(v___x_3460_, 0, v_sym_3457_);
lean_closure_set(v___x_3460_, 1, v_asciiSym_3458_);
v___x_3461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3461_, 0, v___x_3459_);
lean_ctor_set(v___x_3461_, 1, v___x_3460_);
return v___x_3461_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot(lean_object* v_sym_3464_, lean_object* v_asciiSym_3465_, uint8_t v_preserveForPP_3466_){
_start:
{
lean_object* v___x_3467_; 
v___x_3467_ = l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(v_sym_3464_, v_asciiSym_3465_);
return v___x_3467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot___boxed(lean_object* v_sym_3468_, lean_object* v_asciiSym_3469_, lean_object* v_preserveForPP_3470_){
_start:
{
uint8_t v_preserveForPP_boxed_3471_; lean_object* v_res_3472_; 
v_preserveForPP_boxed_3471_ = lean_unbox(v_preserveForPP_3470_);
v_res_3472_ = l_Lean_Parser_unicodeSymbolNoAntiquot(v_sym_3468_, v_asciiSym_3469_, v_preserveForPP_boxed_3471_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAtomicInfo(lean_object* v_k_3473_){
_start:
{
lean_object* v___f_3474_; lean_object* v___f_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; 
v___f_3474_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__0));
v___f_3475_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
v___x_3476_ = lean_box(0);
v___x_3477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3477_, 0, v_k_3473_);
lean_ctor_set(v___x_3477_, 1, v___x_3476_);
v___x_3478_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3478_, 0, v___x_3477_);
v___x_3479_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3479_, 0, v___f_3474_);
lean_ctor_set(v___x_3479_, 1, v___f_3475_);
lean_ctor_set(v___x_3479_, 2, v___x_3478_);
return v___x_3479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_expectTokenFn(lean_object* v_k_3480_, lean_object* v_desc_3481_, lean_object* v_c_3482_, lean_object* v_s_3483_){
_start:
{
lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v_s_3486_; lean_object* v_stxStack_3487_; lean_object* v_errorMsg_3488_; lean_object* v___x_3489_; uint8_t v___x_3490_; 
v___x_3484_ = lean_box(0);
lean_inc_ref(v_desc_3481_);
v___x_3485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3485_, 0, v_desc_3481_);
lean_ctor_set(v___x_3485_, 1, v___x_3484_);
v_s_3486_ = l_Lean_Parser_tokenFn(v___x_3485_, v_c_3482_, v_s_3483_);
v_stxStack_3487_ = lean_ctor_get(v_s_3486_, 0);
v_errorMsg_3488_ = lean_ctor_get(v_s_3486_, 4);
v___x_3489_ = lean_box(0);
v___x_3490_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3488_, v___x_3489_);
if (v___x_3490_ == 0)
{
lean_dec_ref(v_desc_3481_);
return v_s_3486_;
}
else
{
lean_object* v___x_3491_; uint8_t v___x_3492_; 
v___x_3491_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3487_);
v___x_3492_ = l_Lean_Syntax_isOfKind(v___x_3491_, v_k_3480_);
if (v___x_3492_ == 0)
{
lean_object* v___x_3493_; lean_object* v___x_3494_; 
v___x_3493_ = lean_unsigned_to_nat(0u);
v___x_3494_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3486_, v_desc_3481_, v___x_3493_);
return v___x_3494_;
}
else
{
lean_dec_ref(v_desc_3481_);
return v_s_3486_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_expectTokenFn___boxed(lean_object* v_k_3495_, lean_object* v_desc_3496_, lean_object* v_c_3497_, lean_object* v_s_3498_){
_start:
{
lean_object* v_res_3499_; 
v_res_3499_ = l_Lean_Parser_expectTokenFn(v_k_3495_, v_desc_3496_, v_c_3497_, v_s_3498_);
lean_dec(v_k_3495_);
return v_res_3499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_numLitFn(lean_object* v_a_3500_, lean_object* v_a_3501_){
_start:
{
lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; 
v___x_3502_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_3503_ = ((lean_object*)(l_Lean_Parser_numberFnAux___closed__0));
v___x_3504_ = l_Lean_Parser_expectTokenFn(v___x_3502_, v___x_3503_, v_a_3500_, v_a_3501_);
return v___x_3504_;
}
}
static lean_object* _init_l_Lean_Parser_numLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3505_; lean_object* v___x_3506_; 
v___x_3505_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__0));
v___x_3506_ = l_Lean_Parser_mkAtomicInfo(v___x_3505_);
return v___x_3506_;
}
}
static lean_object* _init_l_Lean_Parser_numLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; 
v___x_3507_ = lean_alloc_closure((void*)(l_Lean_Parser_numLitFn), 2, 0);
v___x_3508_ = lean_obj_once(&l_Lean_Parser_numLitNoAntiquot___closed__0, &l_Lean_Parser_numLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_numLitNoAntiquot___closed__0);
v___x_3509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3509_, 0, v___x_3508_);
lean_ctor_set(v___x_3509_, 1, v___x_3507_);
return v___x_3509_;
}
}
static lean_object* _init_l_Lean_Parser_numLitNoAntiquot(void){
_start:
{
lean_object* v___x_3510_; 
v___x_3510_ = lean_obj_once(&l_Lean_Parser_numLitNoAntiquot___closed__1, &l_Lean_Parser_numLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_numLitNoAntiquot___closed__1);
return v___x_3510_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexnumFn(lean_object* v_ctx_3514_, lean_object* v_s_3515_){
_start:
{
lean_object* v_pos_3516_; uint8_t v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; 
v_pos_3516_ = lean_ctor_get(v_s_3515_, 2);
lean_inc(v_pos_3516_);
v___x_3517_ = 1;
v___x_3518_ = ((lean_object*)(l_Lean_Parser_hexnumFn___closed__1));
v___x_3519_ = l_Lean_Parser_hexNumberFn(v_pos_3516_, v___x_3517_, v___x_3518_, v_ctx_3514_, v_s_3515_);
return v___x_3519_;
}
}
static lean_object* _init_l_Lean_Parser_hexnumNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3520_; lean_object* v___x_3521_; 
v___x_3520_ = ((lean_object*)(l_Lean_Parser_hexnumFn___closed__0));
v___x_3521_ = l_Lean_Parser_mkAtomicInfo(v___x_3520_);
return v___x_3521_;
}
}
static lean_object* _init_l_Lean_Parser_hexnumNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; 
v___x_3522_ = lean_alloc_closure((void*)(l_Lean_Parser_hexnumFn), 2, 0);
v___x_3523_ = lean_obj_once(&l_Lean_Parser_hexnumNoAntiquot___closed__0, &l_Lean_Parser_hexnumNoAntiquot___closed__0_once, _init_l_Lean_Parser_hexnumNoAntiquot___closed__0);
v___x_3524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3524_, 0, v___x_3523_);
lean_ctor_set(v___x_3524_, 1, v___x_3522_);
return v___x_3524_;
}
}
static lean_object* _init_l_Lean_Parser_hexnumNoAntiquot(void){
_start:
{
lean_object* v___x_3525_; 
v___x_3525_ = lean_obj_once(&l_Lean_Parser_hexnumNoAntiquot___closed__1, &l_Lean_Parser_hexnumNoAntiquot___closed__1_once, _init_l_Lean_Parser_hexnumNoAntiquot___closed__1);
return v___x_3525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_scientificLitFn(lean_object* v_a_3527_, lean_object* v_a_3528_){
_start:
{
lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; 
v___x_3529_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__1));
v___x_3530_ = ((lean_object*)(l_Lean_Parser_scientificLitFn___closed__0));
v___x_3531_ = l_Lean_Parser_expectTokenFn(v___x_3529_, v___x_3530_, v_a_3527_, v_a_3528_);
return v___x_3531_;
}
}
static lean_object* _init_l_Lean_Parser_scientificLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3532_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__0));
v___x_3533_ = l_Lean_Parser_mkAtomicInfo(v___x_3532_);
return v___x_3533_;
}
}
static lean_object* _init_l_Lean_Parser_scientificLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; 
v___x_3534_ = lean_alloc_closure((void*)(l_Lean_Parser_scientificLitFn), 2, 0);
v___x_3535_ = lean_obj_once(&l_Lean_Parser_scientificLitNoAntiquot___closed__0, &l_Lean_Parser_scientificLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_scientificLitNoAntiquot___closed__0);
v___x_3536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3536_, 0, v___x_3535_);
lean_ctor_set(v___x_3536_, 1, v___x_3534_);
return v___x_3536_;
}
}
static lean_object* _init_l_Lean_Parser_scientificLitNoAntiquot(void){
_start:
{
lean_object* v___x_3537_; 
v___x_3537_ = lean_obj_once(&l_Lean_Parser_scientificLitNoAntiquot___closed__1, &l_Lean_Parser_scientificLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_scientificLitNoAntiquot___closed__1);
return v___x_3537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFn(lean_object* v_a_3539_, lean_object* v_a_3540_){
_start:
{
lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; 
v___x_3541_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_3542_ = ((lean_object*)(l_Lean_Parser_strLitFn___closed__0));
v___x_3543_ = l_Lean_Parser_expectTokenFn(v___x_3541_, v___x_3542_, v_a_3539_, v_a_3540_);
return v___x_3543_;
}
}
static lean_object* _init_l_Lean_Parser_strLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3544_; lean_object* v___x_3545_; 
v___x_3544_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__0));
v___x_3545_ = l_Lean_Parser_mkAtomicInfo(v___x_3544_);
return v___x_3545_;
}
}
static lean_object* _init_l_Lean_Parser_strLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; 
v___x_3546_ = lean_alloc_closure((void*)(l_Lean_Parser_strLitFn), 2, 0);
v___x_3547_ = lean_obj_once(&l_Lean_Parser_strLitNoAntiquot___closed__0, &l_Lean_Parser_strLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_strLitNoAntiquot___closed__0);
v___x_3548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3548_, 0, v___x_3547_);
lean_ctor_set(v___x_3548_, 1, v___x_3546_);
return v___x_3548_;
}
}
static lean_object* _init_l_Lean_Parser_strLitNoAntiquot(void){
_start:
{
lean_object* v___x_3549_; 
v___x_3549_ = lean_obj_once(&l_Lean_Parser_strLitNoAntiquot___closed__1, &l_Lean_Parser_strLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_strLitNoAntiquot___closed__1);
return v___x_3549_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_charLitFn(lean_object* v_a_3551_, lean_object* v_a_3552_){
_start:
{
lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; 
v___x_3553_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__2));
v___x_3554_ = ((lean_object*)(l_Lean_Parser_charLitFn___closed__0));
v___x_3555_ = l_Lean_Parser_expectTokenFn(v___x_3553_, v___x_3554_, v_a_3551_, v_a_3552_);
return v___x_3555_;
}
}
static lean_object* _init_l_Lean_Parser_charLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3556_; lean_object* v___x_3557_; 
v___x_3556_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__1));
v___x_3557_ = l_Lean_Parser_mkAtomicInfo(v___x_3556_);
return v___x_3557_;
}
}
static lean_object* _init_l_Lean_Parser_charLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; 
v___x_3558_ = lean_alloc_closure((void*)(l_Lean_Parser_charLitFn), 2, 0);
v___x_3559_ = lean_obj_once(&l_Lean_Parser_charLitNoAntiquot___closed__0, &l_Lean_Parser_charLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_charLitNoAntiquot___closed__0);
v___x_3560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3560_, 0, v___x_3559_);
lean_ctor_set(v___x_3560_, 1, v___x_3558_);
return v___x_3560_;
}
}
static lean_object* _init_l_Lean_Parser_charLitNoAntiquot(void){
_start:
{
lean_object* v___x_3561_; 
v___x_3561_ = lean_obj_once(&l_Lean_Parser_charLitNoAntiquot___closed__1, &l_Lean_Parser_charLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_charLitNoAntiquot___closed__1);
return v___x_3561_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_byteStrLitFn(lean_object* v_a_3563_, lean_object* v_a_3564_){
_start:
{
lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; 
v___x_3565_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__3));
v___x_3566_ = ((lean_object*)(l_Lean_Parser_byteStrLitFn___closed__0));
v___x_3567_ = l_Lean_Parser_expectTokenFn(v___x_3565_, v___x_3566_, v_a_3563_, v_a_3564_);
return v___x_3567_;
}
}
static lean_object* _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3568_; lean_object* v___x_3569_; 
v___x_3568_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__2));
v___x_3569_ = l_Lean_Parser_mkAtomicInfo(v___x_3568_);
return v___x_3569_;
}
}
static lean_object* _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; 
v___x_3570_ = lean_alloc_closure((void*)(l_Lean_Parser_byteStrLitFn), 2, 0);
v___x_3571_ = lean_obj_once(&l_Lean_Parser_byteStrLitNoAntiquot___closed__0, &l_Lean_Parser_byteStrLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__0);
v___x_3572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3572_, 0, v___x_3571_);
lean_ctor_set(v___x_3572_, 1, v___x_3570_);
return v___x_3572_;
}
}
static lean_object* _init_l_Lean_Parser_byteStrLitNoAntiquot(void){
_start:
{
lean_object* v___x_3573_; 
v___x_3573_ = lean_obj_once(&l_Lean_Parser_byteStrLitNoAntiquot___closed__1, &l_Lean_Parser_byteStrLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__1);
return v___x_3573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nameLitFn(lean_object* v_a_3578_, lean_object* v_a_3579_){
_start:
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; 
v___x_3580_ = ((lean_object*)(l_Lean_Parser_nameLitFn___closed__1));
v___x_3581_ = ((lean_object*)(l_Lean_Parser_nameLitFn___closed__2));
v___x_3582_ = l_Lean_Parser_expectTokenFn(v___x_3580_, v___x_3581_, v_a_3578_, v_a_3579_);
return v___x_3582_;
}
}
static lean_object* _init_l_Lean_Parser_nameLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3583_; lean_object* v___x_3584_; 
v___x_3583_ = ((lean_object*)(l_Lean_Parser_nameLitFn___closed__0));
v___x_3584_ = l_Lean_Parser_mkAtomicInfo(v___x_3583_);
return v___x_3584_;
}
}
static lean_object* _init_l_Lean_Parser_nameLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3585_; lean_object* v___x_3586_; lean_object* v___x_3587_; 
v___x_3585_ = lean_alloc_closure((void*)(l_Lean_Parser_nameLitFn), 2, 0);
v___x_3586_ = lean_obj_once(&l_Lean_Parser_nameLitNoAntiquot___closed__0, &l_Lean_Parser_nameLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_nameLitNoAntiquot___closed__0);
v___x_3587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3587_, 0, v___x_3586_);
lean_ctor_set(v___x_3587_, 1, v___x_3585_);
return v___x_3587_;
}
}
static lean_object* _init_l_Lean_Parser_nameLitNoAntiquot(void){
_start:
{
lean_object* v___x_3588_; 
v___x_3588_ = lean_obj_once(&l_Lean_Parser_nameLitNoAntiquot___closed__1, &l_Lean_Parser_nameLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_nameLitNoAntiquot___closed__1);
return v___x_3588_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identFn(lean_object* v_c_3592_, lean_object* v_s_3593_){
_start:
{
lean_object* v_toCacheableParserContext_3594_; lean_object* v_forbiddenTks_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; uint8_t v___x_3598_; 
v_toCacheableParserContext_3594_ = lean_ctor_get(v_c_3592_, 2);
v_forbiddenTks_3595_ = lean_ctor_get(v_toCacheableParserContext_3594_, 3);
v___x_3596_ = lean_array_get_size(v_forbiddenTks_3595_);
v___x_3597_ = lean_unsigned_to_nat(0u);
v___x_3598_ = lean_nat_dec_eq(v___x_3596_, v___x_3597_);
if (v___x_3598_ == 0)
{
lean_object* v_pos_3599_; lean_object* v_iniSz_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v_s_3603_; lean_object* v_stxStack_3604_; lean_object* v_errorMsg_3605_; lean_object* v___x_3606_; uint8_t v___x_3607_; 
lean_inc_ref(v_forbiddenTks_3595_);
v_pos_3599_ = lean_ctor_get(v_s_3593_, 2);
lean_inc(v_pos_3599_);
v_iniSz_3600_ = l_Lean_Parser_ParserState_stackSize(v_s_3593_);
v___x_3601_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v___x_3602_ = ((lean_object*)(l_Lean_Parser_identFn___closed__1));
v_s_3603_ = l_Lean_Parser_expectTokenFn(v___x_3601_, v___x_3602_, v_c_3592_, v_s_3593_);
v_stxStack_3604_ = lean_ctor_get(v_s_3603_, 0);
v_errorMsg_3605_ = lean_ctor_get(v_s_3603_, 4);
v___x_3606_ = lean_box(0);
v___x_3607_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3605_, v___x_3606_);
if (v___x_3607_ == 0)
{
lean_dec(v_iniSz_3600_);
lean_dec(v_pos_3599_);
lean_dec_ref(v_forbiddenTks_3595_);
return v_s_3603_;
}
else
{
lean_object* v___x_3608_; 
v___x_3608_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3604_);
if (lean_obj_tag(v___x_3608_) == 3)
{
lean_object* v_rawVal_3609_; lean_object* v_str_3610_; lean_object* v_startPos_3611_; lean_object* v_stopPos_3612_; lean_object* v___x_3613_; uint8_t v___x_3614_; 
v_rawVal_3609_ = lean_ctor_get(v___x_3608_, 1);
lean_inc_ref(v_rawVal_3609_);
lean_dec_ref_known(v___x_3608_, 4);
v_str_3610_ = lean_ctor_get(v_rawVal_3609_, 0);
lean_inc_ref(v_str_3610_);
v_startPos_3611_ = lean_ctor_get(v_rawVal_3609_, 1);
lean_inc(v_startPos_3611_);
v_stopPos_3612_ = lean_ctor_get(v_rawVal_3609_, 2);
lean_inc(v_stopPos_3612_);
lean_dec_ref(v_rawVal_3609_);
v___x_3613_ = lean_string_utf8_extract(v_str_3610_, v_startPos_3611_, v_stopPos_3612_);
lean_dec(v_stopPos_3612_);
lean_dec(v_startPos_3611_);
lean_dec_ref(v_str_3610_);
v___x_3614_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_forbiddenTks_3595_, v___x_3613_);
lean_dec_ref(v___x_3613_);
lean_dec_ref(v_forbiddenTks_3595_);
if (v___x_3614_ == 0)
{
lean_dec(v_iniSz_3600_);
lean_dec(v_pos_3599_);
return v_s_3603_;
}
else
{
lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; 
v___x_3615_ = ((lean_object*)(l_Lean_Parser_mkTokenAndFixPos___closed__1));
v___x_3616_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3616_, 0, v_iniSz_3600_);
v___x_3617_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_3603_, v___x_3615_, v_pos_3599_, v___x_3616_);
lean_dec_ref_known(v___x_3616_, 1);
return v___x_3617_;
}
}
else
{
lean_dec(v___x_3608_);
lean_dec(v_iniSz_3600_);
lean_dec(v_pos_3599_);
lean_dec_ref(v_forbiddenTks_3595_);
return v_s_3603_;
}
}
}
else
{
lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3620_; 
v___x_3618_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v___x_3619_ = ((lean_object*)(l_Lean_Parser_identFn___closed__1));
v___x_3620_ = l_Lean_Parser_expectTokenFn(v___x_3618_, v___x_3619_, v_c_3592_, v_s_3593_);
return v___x_3620_;
}
}
}
static lean_object* _init_l_Lean_Parser_identNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3621_; lean_object* v___x_3622_; 
v___x_3621_ = ((lean_object*)(l_Lean_Parser_nonReservedSymbolInfo___closed__0));
v___x_3622_ = l_Lean_Parser_mkAtomicInfo(v___x_3621_);
return v___x_3622_;
}
}
static lean_object* _init_l_Lean_Parser_identNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; 
v___x_3623_ = lean_alloc_closure((void*)(l_Lean_Parser_identFn), 2, 0);
v___x_3624_ = lean_obj_once(&l_Lean_Parser_identNoAntiquot___closed__0, &l_Lean_Parser_identNoAntiquot___closed__0_once, _init_l_Lean_Parser_identNoAntiquot___closed__0);
v___x_3625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3625_, 0, v___x_3624_);
lean_ctor_set(v___x_3625_, 1, v___x_3623_);
return v___x_3625_;
}
}
static lean_object* _init_l_Lean_Parser_identNoAntiquot(void){
_start:
{
lean_object* v___x_3626_; 
v___x_3626_ = lean_obj_once(&l_Lean_Parser_identNoAntiquot___closed__1, &l_Lean_Parser_identNoAntiquot___closed__1_once, _init_l_Lean_Parser_identNoAntiquot___closed__1);
return v___x_3626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identEqFn(lean_object* v_id_3638_, lean_object* v_c_3639_, lean_object* v_s_3640_){
_start:
{
lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v_s_3643_; lean_object* v_stxStack_3644_; lean_object* v_errorMsg_3645_; lean_object* v___x_3646_; uint8_t v___x_3647_; 
v___x_3641_ = ((lean_object*)(l_Lean_Parser_identFn___closed__1));
v___x_3642_ = ((lean_object*)(l_Lean_Parser_identEqFn___closed__0));
v_s_3643_ = l_Lean_Parser_tokenFn(v___x_3642_, v_c_3639_, v_s_3640_);
v_stxStack_3644_ = lean_ctor_get(v_s_3643_, 0);
v_errorMsg_3645_ = lean_ctor_get(v_s_3643_, 4);
v___x_3646_ = lean_box(0);
v___x_3647_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3645_, v___x_3646_);
if (v___x_3647_ == 0)
{
lean_dec(v_id_3638_);
return v_s_3643_;
}
else
{
lean_object* v___x_3648_; 
v___x_3648_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3644_);
if (lean_obj_tag(v___x_3648_) == 3)
{
lean_object* v_val_3649_; uint8_t v___x_3650_; 
v_val_3649_ = lean_ctor_get(v___x_3648_, 2);
lean_inc(v_val_3649_);
lean_dec_ref_known(v___x_3648_, 4);
v___x_3650_ = lean_name_eq(v_val_3649_, v_id_3638_);
lean_dec(v_val_3649_);
if (v___x_3650_ == 0)
{
lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; 
v___x_3651_ = ((lean_object*)(l_Lean_Parser_identEqFn___closed__1));
v___x_3652_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_id_3638_, v___x_3647_);
v___x_3653_ = lean_string_append(v___x_3651_, v___x_3652_);
lean_dec_ref(v___x_3652_);
v___x_3654_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3655_ = lean_string_append(v___x_3653_, v___x_3654_);
v___x_3656_ = lean_unsigned_to_nat(0u);
v___x_3657_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3643_, v___x_3655_, v___x_3656_);
return v___x_3657_;
}
else
{
lean_dec(v_id_3638_);
return v_s_3643_;
}
}
else
{
lean_object* v___x_3658_; lean_object* v___x_3659_; 
lean_dec(v___x_3648_);
lean_dec(v_id_3638_);
v___x_3658_ = lean_unsigned_to_nat(0u);
v___x_3659_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3643_, v___x_3641_, v___x_3658_);
return v___x_3659_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identEq(lean_object* v_id_3660_){
_start:
{
lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; 
v___x_3661_ = lean_obj_once(&l_Lean_Parser_identNoAntiquot___closed__0, &l_Lean_Parser_identNoAntiquot___closed__0_once, _init_l_Lean_Parser_identNoAntiquot___closed__0);
v___x_3662_ = lean_alloc_closure((void*)(l_Lean_Parser_identEqFn), 3, 1);
lean_closure_set(v___x_3662_, 0, v_id_3660_);
v___x_3663_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3663_, 0, v___x_3661_);
lean_ctor_set(v___x_3663_, 1, v___x_3662_);
return v___x_3663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hygieneInfoFn(lean_object* v_c_3667_, lean_object* v_s_3668_){
_start:
{
lean_object* v_pos_3670_; lean_object* v_str_3671_; lean_object* v_trailing_3672_; lean_object* v_s_3673_; lean_object* v_stxStack_3685_; lean_object* v_pos_3686_; uint8_t v___x_3689_; 
v_stxStack_3685_ = lean_ctor_get(v_s_3668_, 0);
v_pos_3686_ = lean_ctor_get(v_s_3668_, 2);
v___x_3689_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stxStack_3685_);
if (v___x_3689_ == 0)
{
lean_object* v_prev_3690_; lean_object* v___x_3691_; 
v_prev_3690_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3685_);
v___x_3691_ = l_Lean_Syntax_getTailInfo(v_prev_3690_);
if (lean_obj_tag(v___x_3691_) == 0)
{
lean_object* v_leading_3692_; lean_object* v_pos_3693_; lean_object* v_trailing_3694_; lean_object* v_endPos_3695_; lean_object* v___x_3697_; uint8_t v_isShared_3698_; uint8_t v_isSharedCheck_3706_; 
v_leading_3692_ = lean_ctor_get(v___x_3691_, 0);
v_pos_3693_ = lean_ctor_get(v___x_3691_, 1);
v_trailing_3694_ = lean_ctor_get(v___x_3691_, 2);
v_endPos_3695_ = lean_ctor_get(v___x_3691_, 3);
v_isSharedCheck_3706_ = !lean_is_exclusive(v___x_3691_);
if (v_isSharedCheck_3706_ == 0)
{
v___x_3697_ = v___x_3691_;
v_isShared_3698_ = v_isSharedCheck_3706_;
goto v_resetjp_3696_;
}
else
{
lean_inc(v_endPos_3695_);
lean_inc(v_trailing_3694_);
lean_inc(v_pos_3693_);
lean_inc(v_leading_3692_);
lean_dec(v___x_3691_);
v___x_3697_ = lean_box(0);
v_isShared_3698_ = v_isSharedCheck_3706_;
goto v_resetjp_3696_;
}
v_resetjp_3696_:
{
lean_object* v_str_3699_; lean_object* v___x_3700_; lean_object* v___x_3702_; 
lean_inc_n(v_endPos_3695_, 2);
v_str_3699_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_3667_, v_endPos_3695_);
v___x_3700_ = l_Lean_Parser_ParserState_popSyntax(v_s_3668_);
lean_inc_ref(v_str_3699_);
if (v_isShared_3698_ == 0)
{
lean_ctor_set(v___x_3697_, 2, v_str_3699_);
v___x_3702_ = v___x_3697_;
goto v_reusejp_3701_;
}
else
{
lean_object* v_reuseFailAlloc_3705_; 
v_reuseFailAlloc_3705_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3705_, 0, v_leading_3692_);
lean_ctor_set(v_reuseFailAlloc_3705_, 1, v_pos_3693_);
lean_ctor_set(v_reuseFailAlloc_3705_, 2, v_str_3699_);
lean_ctor_set(v_reuseFailAlloc_3705_, 3, v_endPos_3695_);
v___x_3702_ = v_reuseFailAlloc_3705_;
goto v_reusejp_3701_;
}
v_reusejp_3701_:
{
lean_object* v___x_3703_; lean_object* v_s_3704_; 
v___x_3703_ = l_Lean_Syntax_setTailInfo(v_prev_3690_, v___x_3702_);
v_s_3704_ = l_Lean_Parser_ParserState_pushSyntax(v___x_3700_, v___x_3703_);
v_pos_3670_ = v_endPos_3695_;
v_str_3671_ = v_str_3699_;
v_trailing_3672_ = v_trailing_3694_;
v_s_3673_ = v_s_3704_;
goto v___jp_3669_;
}
}
}
else
{
lean_inc(v_pos_3686_);
lean_dec(v___x_3691_);
lean_dec(v_prev_3690_);
goto v___jp_3687_;
}
}
else
{
lean_inc(v_pos_3686_);
goto v___jp_3687_;
}
v___jp_3669_:
{
lean_object* v_info_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v_ident_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; 
lean_inc(v_pos_3670_);
lean_inc_ref(v_str_3671_);
v_info_3674_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_3674_, 0, v_str_3671_);
lean_ctor_set(v_info_3674_, 1, v_pos_3670_);
lean_ctor_set(v_info_3674_, 2, v_trailing_3672_);
lean_ctor_set(v_info_3674_, 3, v_pos_3670_);
v___x_3675_ = lean_box(0);
v___x_3676_ = lean_box(0);
v_ident_3677_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_ident_3677_, 0, v_info_3674_);
lean_ctor_set(v_ident_3677_, 1, v_str_3671_);
lean_ctor_set(v_ident_3677_, 2, v___x_3675_);
lean_ctor_set(v_ident_3677_, 3, v___x_3676_);
v___x_3678_ = ((lean_object*)(l_Lean_Parser_hygieneInfoFn___closed__1));
v___x_3679_ = lean_unsigned_to_nat(1u);
v___x_3680_ = lean_mk_empty_array_with_capacity(v___x_3679_);
v___x_3681_ = lean_array_push(v___x_3680_, v_ident_3677_);
v___x_3682_ = lean_box(2);
v___x_3683_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3683_, 0, v___x_3682_);
lean_ctor_set(v___x_3683_, 1, v___x_3678_);
lean_ctor_set(v___x_3683_, 2, v___x_3681_);
v___x_3684_ = l_Lean_Parser_ParserState_pushSyntax(v_s_3673_, v___x_3683_);
return v___x_3684_;
}
v___jp_3687_:
{
lean_object* v_str_3688_; 
lean_inc(v_pos_3686_);
v_str_3688_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_3667_, v_pos_3686_);
lean_inc_ref(v_str_3688_);
v_pos_3670_ = v_pos_3686_;
v_str_3671_ = v_str_3688_;
v_trailing_3672_ = v_str_3688_;
v_s_3673_ = v_s_3668_;
goto v___jp_3669_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hygieneInfoFn___boxed(lean_object* v_c_3707_, lean_object* v_s_3708_){
_start:
{
lean_object* v_res_3709_; 
v_res_3709_ = l_Lean_Parser_hygieneInfoFn(v_c_3707_, v_s_3708_);
lean_dec_ref(v_c_3707_);
return v_res_3709_;
}
}
static lean_object* _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___x_3712_; 
v___x_3710_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3711_ = ((lean_object*)(l_Lean_Parser_hygieneInfoFn___closed__1));
v___x_3712_ = l_Lean_Parser_nodeInfo(v___x_3711_, v___x_3710_);
return v___x_3712_;
}
}
static lean_object* _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; 
v___x_3713_ = lean_alloc_closure((void*)(l_Lean_Parser_hygieneInfoFn___boxed), 2, 0);
v___x_3714_ = lean_obj_once(&l_Lean_Parser_hygieneInfoNoAntiquot___closed__0, &l_Lean_Parser_hygieneInfoNoAntiquot___closed__0_once, _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__0);
v___x_3715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3715_, 0, v___x_3714_);
lean_ctor_set(v___x_3715_, 1, v___x_3713_);
return v___x_3715_;
}
}
static lean_object* _init_l_Lean_Parser_hygieneInfoNoAntiquot(void){
_start:
{
lean_object* v___x_3716_; 
v___x_3716_ = lean_obj_once(&l_Lean_Parser_hygieneInfoNoAntiquot___closed__1, &l_Lean_Parser_hygieneInfoNoAntiquot___closed__1_once, _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__1);
return v___x_3716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepTop(lean_object* v_s_3717_, lean_object* v_startStackSize_3718_){
_start:
{
lean_object* v_node_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; 
v_node_3719_ = l_Lean_Parser_SyntaxStack_back(v_s_3717_);
v___x_3720_ = l_Lean_Parser_SyntaxStack_shrink(v_s_3717_, v_startStackSize_3718_);
v___x_3721_ = l_Lean_Parser_SyntaxStack_push(v___x_3720_, v_node_3719_);
return v___x_3721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepTop___boxed(lean_object* v_s_3722_, lean_object* v_startStackSize_3723_){
_start:
{
lean_object* v_res_3724_; 
v_res_3724_ = l_Lean_Parser_ParserState_keepTop(v_s_3722_, v_startStackSize_3723_);
lean_dec(v_startStackSize_3723_);
return v_res_3724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepNewError(lean_object* v_s_3725_, lean_object* v_oldStackSize_3726_){
_start:
{
lean_object* v_stxStack_3727_; lean_object* v_lhsPrec_3728_; lean_object* v_pos_3729_; lean_object* v_cache_3730_; lean_object* v_errorMsg_3731_; lean_object* v_recoveredErrors_3732_; lean_object* v___x_3734_; uint8_t v_isShared_3735_; uint8_t v_isSharedCheck_3740_; 
v_stxStack_3727_ = lean_ctor_get(v_s_3725_, 0);
v_lhsPrec_3728_ = lean_ctor_get(v_s_3725_, 1);
v_pos_3729_ = lean_ctor_get(v_s_3725_, 2);
v_cache_3730_ = lean_ctor_get(v_s_3725_, 3);
v_errorMsg_3731_ = lean_ctor_get(v_s_3725_, 4);
v_recoveredErrors_3732_ = lean_ctor_get(v_s_3725_, 5);
v_isSharedCheck_3740_ = !lean_is_exclusive(v_s_3725_);
if (v_isSharedCheck_3740_ == 0)
{
v___x_3734_ = v_s_3725_;
v_isShared_3735_ = v_isSharedCheck_3740_;
goto v_resetjp_3733_;
}
else
{
lean_inc(v_recoveredErrors_3732_);
lean_inc(v_errorMsg_3731_);
lean_inc(v_cache_3730_);
lean_inc(v_pos_3729_);
lean_inc(v_lhsPrec_3728_);
lean_inc(v_stxStack_3727_);
lean_dec(v_s_3725_);
v___x_3734_ = lean_box(0);
v_isShared_3735_ = v_isSharedCheck_3740_;
goto v_resetjp_3733_;
}
v_resetjp_3733_:
{
lean_object* v___x_3736_; lean_object* v___x_3738_; 
v___x_3736_ = l_Lean_Parser_ParserState_keepTop(v_stxStack_3727_, v_oldStackSize_3726_);
if (v_isShared_3735_ == 0)
{
lean_ctor_set(v___x_3734_, 0, v___x_3736_);
v___x_3738_ = v___x_3734_;
goto v_reusejp_3737_;
}
else
{
lean_object* v_reuseFailAlloc_3739_; 
v_reuseFailAlloc_3739_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3739_, 0, v___x_3736_);
lean_ctor_set(v_reuseFailAlloc_3739_, 1, v_lhsPrec_3728_);
lean_ctor_set(v_reuseFailAlloc_3739_, 2, v_pos_3729_);
lean_ctor_set(v_reuseFailAlloc_3739_, 3, v_cache_3730_);
lean_ctor_set(v_reuseFailAlloc_3739_, 4, v_errorMsg_3731_);
lean_ctor_set(v_reuseFailAlloc_3739_, 5, v_recoveredErrors_3732_);
v___x_3738_ = v_reuseFailAlloc_3739_;
goto v_reusejp_3737_;
}
v_reusejp_3737_:
{
return v___x_3738_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepNewError___boxed(lean_object* v_s_3741_, lean_object* v_oldStackSize_3742_){
_start:
{
lean_object* v_res_3743_; 
v_res_3743_ = l_Lean_Parser_ParserState_keepNewError(v_s_3741_, v_oldStackSize_3742_);
lean_dec(v_oldStackSize_3742_);
return v_res_3743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepPrevError(lean_object* v_s_3744_, lean_object* v_oldStackSize_3745_, lean_object* v_oldStopPos_3746_, lean_object* v_oldError_3747_, lean_object* v_oldLhsPrec_3748_){
_start:
{
lean_object* v_stxStack_3749_; lean_object* v_cache_3750_; lean_object* v_recoveredErrors_3751_; lean_object* v___x_3753_; uint8_t v_isShared_3754_; uint8_t v_isSharedCheck_3759_; 
v_stxStack_3749_ = lean_ctor_get(v_s_3744_, 0);
v_cache_3750_ = lean_ctor_get(v_s_3744_, 3);
v_recoveredErrors_3751_ = lean_ctor_get(v_s_3744_, 5);
v_isSharedCheck_3759_ = !lean_is_exclusive(v_s_3744_);
if (v_isSharedCheck_3759_ == 0)
{
lean_object* v_unused_3760_; lean_object* v_unused_3761_; lean_object* v_unused_3762_; 
v_unused_3760_ = lean_ctor_get(v_s_3744_, 4);
lean_dec(v_unused_3760_);
v_unused_3761_ = lean_ctor_get(v_s_3744_, 2);
lean_dec(v_unused_3761_);
v_unused_3762_ = lean_ctor_get(v_s_3744_, 1);
lean_dec(v_unused_3762_);
v___x_3753_ = v_s_3744_;
v_isShared_3754_ = v_isSharedCheck_3759_;
goto v_resetjp_3752_;
}
else
{
lean_inc(v_recoveredErrors_3751_);
lean_inc(v_cache_3750_);
lean_inc(v_stxStack_3749_);
lean_dec(v_s_3744_);
v___x_3753_ = lean_box(0);
v_isShared_3754_ = v_isSharedCheck_3759_;
goto v_resetjp_3752_;
}
v_resetjp_3752_:
{
lean_object* v___x_3755_; lean_object* v___x_3757_; 
v___x_3755_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_3749_, v_oldStackSize_3745_);
if (v_isShared_3754_ == 0)
{
lean_ctor_set(v___x_3753_, 4, v_oldError_3747_);
lean_ctor_set(v___x_3753_, 2, v_oldStopPos_3746_);
lean_ctor_set(v___x_3753_, 1, v_oldLhsPrec_3748_);
lean_ctor_set(v___x_3753_, 0, v___x_3755_);
v___x_3757_ = v___x_3753_;
goto v_reusejp_3756_;
}
else
{
lean_object* v_reuseFailAlloc_3758_; 
v_reuseFailAlloc_3758_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3758_, 0, v___x_3755_);
lean_ctor_set(v_reuseFailAlloc_3758_, 1, v_oldLhsPrec_3748_);
lean_ctor_set(v_reuseFailAlloc_3758_, 2, v_oldStopPos_3746_);
lean_ctor_set(v_reuseFailAlloc_3758_, 3, v_cache_3750_);
lean_ctor_set(v_reuseFailAlloc_3758_, 4, v_oldError_3747_);
lean_ctor_set(v_reuseFailAlloc_3758_, 5, v_recoveredErrors_3751_);
v___x_3757_ = v_reuseFailAlloc_3758_;
goto v_reusejp_3756_;
}
v_reusejp_3756_:
{
return v___x_3757_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepPrevError___boxed(lean_object* v_s_3763_, lean_object* v_oldStackSize_3764_, lean_object* v_oldStopPos_3765_, lean_object* v_oldError_3766_, lean_object* v_oldLhsPrec_3767_){
_start:
{
lean_object* v_res_3768_; 
v_res_3768_ = l_Lean_Parser_ParserState_keepPrevError(v_s_3763_, v_oldStackSize_3764_, v_oldStopPos_3765_, v_oldError_3766_, v_oldLhsPrec_3767_);
lean_dec(v_oldStackSize_3764_);
return v_res_3768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mergeErrors(lean_object* v_s_3769_, lean_object* v_oldStackSize_3770_, lean_object* v_oldError_3771_){
_start:
{
lean_object* v_stxStack_3772_; lean_object* v_lhsPrec_3773_; lean_object* v_pos_3774_; lean_object* v_cache_3775_; lean_object* v_errorMsg_3776_; lean_object* v_recoveredErrors_3777_; lean_object* v___y_3779_; 
v_stxStack_3772_ = lean_ctor_get(v_s_3769_, 0);
v_lhsPrec_3773_ = lean_ctor_get(v_s_3769_, 1);
v_pos_3774_ = lean_ctor_get(v_s_3769_, 2);
v_cache_3775_ = lean_ctor_get(v_s_3769_, 3);
v_errorMsg_3776_ = lean_ctor_get(v_s_3769_, 4);
v_recoveredErrors_3777_ = lean_ctor_get(v_s_3769_, 5);
if (lean_obj_tag(v_errorMsg_3776_) == 1)
{
lean_object* v_val_3783_; uint8_t v___x_3784_; 
lean_inc_ref(v_errorMsg_3776_);
lean_inc_ref(v_recoveredErrors_3777_);
lean_inc_ref(v_cache_3775_);
lean_inc(v_pos_3774_);
lean_inc(v_lhsPrec_3773_);
lean_inc_ref(v_stxStack_3772_);
lean_dec_ref(v_s_3769_);
v_val_3783_ = lean_ctor_get(v_errorMsg_3776_, 0);
lean_inc(v_val_3783_);
lean_dec_ref_known(v_errorMsg_3776_, 1);
v___x_3784_ = l_Lean_Parser_instBEqError_beq(v_oldError_3771_, v_val_3783_);
if (v___x_3784_ == 0)
{
lean_object* v___x_3785_; 
v___x_3785_ = l_Lean_Parser_Error_merge(v_oldError_3771_, v_val_3783_);
v___y_3779_ = v___x_3785_;
goto v___jp_3778_;
}
else
{
lean_dec_ref(v_oldError_3771_);
v___y_3779_ = v_val_3783_;
goto v___jp_3778_;
}
}
else
{
lean_dec_ref(v_oldError_3771_);
return v_s_3769_;
}
v___jp_3778_:
{
lean_object* v___x_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; 
v___x_3780_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_3772_, v_oldStackSize_3770_);
v___x_3781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3781_, 0, v___y_3779_);
v___x_3782_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3782_, 0, v___x_3780_);
lean_ctor_set(v___x_3782_, 1, v_lhsPrec_3773_);
lean_ctor_set(v___x_3782_, 2, v_pos_3774_);
lean_ctor_set(v___x_3782_, 3, v_cache_3775_);
lean_ctor_set(v___x_3782_, 4, v___x_3781_);
lean_ctor_set(v___x_3782_, 5, v_recoveredErrors_3777_);
return v___x_3782_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mergeErrors___boxed(lean_object* v_s_3786_, lean_object* v_oldStackSize_3787_, lean_object* v_oldError_3788_){
_start:
{
lean_object* v_res_3789_; 
v_res_3789_ = l_Lean_Parser_ParserState_mergeErrors(v_s_3786_, v_oldStackSize_3787_, v_oldError_3788_);
lean_dec(v_oldStackSize_3787_);
return v_res_3789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepLatest(lean_object* v_s_3790_, lean_object* v_startStackSize_3791_){
_start:
{
lean_object* v_stxStack_3792_; lean_object* v_lhsPrec_3793_; lean_object* v_pos_3794_; lean_object* v_cache_3795_; lean_object* v_recoveredErrors_3796_; lean_object* v___x_3798_; uint8_t v_isShared_3799_; uint8_t v_isSharedCheck_3805_; 
v_stxStack_3792_ = lean_ctor_get(v_s_3790_, 0);
v_lhsPrec_3793_ = lean_ctor_get(v_s_3790_, 1);
v_pos_3794_ = lean_ctor_get(v_s_3790_, 2);
v_cache_3795_ = lean_ctor_get(v_s_3790_, 3);
v_recoveredErrors_3796_ = lean_ctor_get(v_s_3790_, 5);
v_isSharedCheck_3805_ = !lean_is_exclusive(v_s_3790_);
if (v_isSharedCheck_3805_ == 0)
{
lean_object* v_unused_3806_; 
v_unused_3806_ = lean_ctor_get(v_s_3790_, 4);
lean_dec(v_unused_3806_);
v___x_3798_ = v_s_3790_;
v_isShared_3799_ = v_isSharedCheck_3805_;
goto v_resetjp_3797_;
}
else
{
lean_inc(v_recoveredErrors_3796_);
lean_inc(v_cache_3795_);
lean_inc(v_pos_3794_);
lean_inc(v_lhsPrec_3793_);
lean_inc(v_stxStack_3792_);
lean_dec(v_s_3790_);
v___x_3798_ = lean_box(0);
v_isShared_3799_ = v_isSharedCheck_3805_;
goto v_resetjp_3797_;
}
v_resetjp_3797_:
{
lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3803_; 
v___x_3800_ = l_Lean_Parser_ParserState_keepTop(v_stxStack_3792_, v_startStackSize_3791_);
v___x_3801_ = lean_box(0);
if (v_isShared_3799_ == 0)
{
lean_ctor_set(v___x_3798_, 4, v___x_3801_);
lean_ctor_set(v___x_3798_, 0, v___x_3800_);
v___x_3803_ = v___x_3798_;
goto v_reusejp_3802_;
}
else
{
lean_object* v_reuseFailAlloc_3804_; 
v_reuseFailAlloc_3804_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3804_, 0, v___x_3800_);
lean_ctor_set(v_reuseFailAlloc_3804_, 1, v_lhsPrec_3793_);
lean_ctor_set(v_reuseFailAlloc_3804_, 2, v_pos_3794_);
lean_ctor_set(v_reuseFailAlloc_3804_, 3, v_cache_3795_);
lean_ctor_set(v_reuseFailAlloc_3804_, 4, v___x_3801_);
lean_ctor_set(v_reuseFailAlloc_3804_, 5, v_recoveredErrors_3796_);
v___x_3803_ = v_reuseFailAlloc_3804_;
goto v_reusejp_3802_;
}
v_reusejp_3802_:
{
return v___x_3803_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepLatest___boxed(lean_object* v_s_3807_, lean_object* v_startStackSize_3808_){
_start:
{
lean_object* v_res_3809_; 
v_res_3809_ = l_Lean_Parser_ParserState_keepLatest(v_s_3807_, v_startStackSize_3808_);
lean_dec(v_startStackSize_3808_);
return v_res_3809_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_replaceLongest(lean_object* v_s_3810_, lean_object* v_startStackSize_3811_){
_start:
{
lean_object* v___x_3812_; 
v___x_3812_ = l_Lean_Parser_ParserState_keepLatest(v_s_3810_, v_startStackSize_3811_);
return v___x_3812_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_replaceLongest___boxed(lean_object* v_s_3813_, lean_object* v_startStackSize_3814_){
_start:
{
lean_object* v_res_3815_; 
v_res_3815_ = l_Lean_Parser_ParserState_replaceLongest(v_s_3813_, v_startStackSize_3814_);
lean_dec(v_startStackSize_3814_);
return v_res_3815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_invalidLongestMatchParser(lean_object* v_s_3817_){
_start:
{
lean_object* v___x_3818_; lean_object* v___x_3819_; 
v___x_3818_ = ((lean_object*)(l_Lean_Parser_invalidLongestMatchParser___closed__0));
v___x_3819_ = l_Lean_Parser_ParserState_mkError(v_s_3817_, v___x_3818_);
return v___x_3819_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_runLongestMatchParser(lean_object* v_left_x3f_3820_, lean_object* v_startLhsPrec_3821_, lean_object* v_p_3822_, lean_object* v_c_3823_, lean_object* v_s_3824_){
_start:
{
lean_object* v___y_3826_; lean_object* v_s_3827_; lean_object* v_stxStack_3840_; lean_object* v_pos_3841_; lean_object* v_cache_3842_; lean_object* v_errorMsg_3843_; lean_object* v_recoveredErrors_3844_; lean_object* v___x_3846_; uint8_t v_isShared_3847_; uint8_t v_isSharedCheck_3857_; 
v_stxStack_3840_ = lean_ctor_get(v_s_3824_, 0);
v_pos_3841_ = lean_ctor_get(v_s_3824_, 2);
v_cache_3842_ = lean_ctor_get(v_s_3824_, 3);
v_errorMsg_3843_ = lean_ctor_get(v_s_3824_, 4);
v_recoveredErrors_3844_ = lean_ctor_get(v_s_3824_, 5);
v_isSharedCheck_3857_ = !lean_is_exclusive(v_s_3824_);
if (v_isSharedCheck_3857_ == 0)
{
lean_object* v_unused_3858_; 
v_unused_3858_ = lean_ctor_get(v_s_3824_, 1);
lean_dec(v_unused_3858_);
v___x_3846_ = v_s_3824_;
v_isShared_3847_ = v_isSharedCheck_3857_;
goto v_resetjp_3845_;
}
else
{
lean_inc(v_recoveredErrors_3844_);
lean_inc(v_errorMsg_3843_);
lean_inc(v_cache_3842_);
lean_inc(v_pos_3841_);
lean_inc(v_stxStack_3840_);
lean_dec(v_s_3824_);
v___x_3846_ = lean_box(0);
v_isShared_3847_ = v_isSharedCheck_3857_;
goto v_resetjp_3845_;
}
v___jp_3825_:
{
lean_object* v_s_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; uint8_t v___x_3832_; 
v_s_3828_ = lean_apply_2(v_p_3822_, v_c_3823_, v_s_3827_);
v___x_3829_ = l_Lean_Parser_ParserState_stackSize(v_s_3828_);
v___x_3830_ = lean_unsigned_to_nat(1u);
v___x_3831_ = lean_nat_add(v___y_3826_, v___x_3830_);
v___x_3832_ = lean_nat_dec_eq(v___x_3829_, v___x_3831_);
lean_dec(v___x_3831_);
lean_dec(v___x_3829_);
if (v___x_3832_ == 0)
{
lean_object* v_errorMsg_3833_; lean_object* v___x_3834_; uint8_t v___x_3835_; 
v_errorMsg_3833_ = lean_ctor_get(v_s_3828_, 4);
lean_inc(v_errorMsg_3833_);
v___x_3834_ = lean_box(0);
v___x_3835_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3833_, v___x_3834_);
lean_dec(v_errorMsg_3833_);
if (v___x_3835_ == 0)
{
lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; 
v___x_3836_ = l_Lean_Parser_ParserState_shrinkStack(v_s_3828_, v___y_3826_);
lean_dec(v___y_3826_);
v___x_3837_ = lean_box(0);
v___x_3838_ = l_Lean_Parser_ParserState_pushSyntax(v___x_3836_, v___x_3837_);
return v___x_3838_;
}
else
{
lean_object* v___x_3839_; 
lean_dec(v___y_3826_);
v___x_3839_ = l_Lean_Parser_invalidLongestMatchParser(v_s_3828_);
return v___x_3839_;
}
}
else
{
lean_dec(v___y_3826_);
return v_s_3828_;
}
}
v_resetjp_3845_:
{
lean_object* v___y_3849_; 
if (!lean_is_scalar(v_left_x3f_3820_))
{
v___y_3849_ = v_startLhsPrec_3821_;
goto v___jp_3848_;
}
else
{
lean_object* v___x_3856_; 
lean_dec(v_startLhsPrec_3821_);
v___x_3856_ = l_Lean_Parser_maxPrec;
v___y_3849_ = v___x_3856_;
goto v___jp_3848_;
}
v___jp_3848_:
{
lean_object* v_s_3851_; 
if (v_isShared_3847_ == 0)
{
lean_ctor_set(v___x_3846_, 1, v___y_3849_);
v_s_3851_ = v___x_3846_;
goto v_reusejp_3850_;
}
else
{
lean_object* v_reuseFailAlloc_3855_; 
v_reuseFailAlloc_3855_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3855_, 0, v_stxStack_3840_);
lean_ctor_set(v_reuseFailAlloc_3855_, 1, v___y_3849_);
lean_ctor_set(v_reuseFailAlloc_3855_, 2, v_pos_3841_);
lean_ctor_set(v_reuseFailAlloc_3855_, 3, v_cache_3842_);
lean_ctor_set(v_reuseFailAlloc_3855_, 4, v_errorMsg_3843_);
lean_ctor_set(v_reuseFailAlloc_3855_, 5, v_recoveredErrors_3844_);
v_s_3851_ = v_reuseFailAlloc_3855_;
goto v_reusejp_3850_;
}
v_reusejp_3850_:
{
lean_object* v_startSize_3852_; 
v_startSize_3852_ = l_Lean_Parser_ParserState_stackSize(v_s_3851_);
if (lean_obj_tag(v_left_x3f_3820_) == 1)
{
lean_object* v_val_3853_; lean_object* v_s_3854_; 
v_val_3853_ = lean_ctor_get(v_left_x3f_3820_, 0);
lean_inc(v_val_3853_);
lean_dec_ref_known(v_left_x3f_3820_, 1);
v_s_3854_ = l_Lean_Parser_ParserState_pushSyntax(v_s_3851_, v_val_3853_);
v___y_3826_ = v_startSize_3852_;
v_s_3827_ = v_s_3854_;
goto v___jp_3825_;
}
else
{
lean_dec(v_left_x3f_3820_);
v___y_3826_ = v_startSize_3852_;
v_s_3827_ = v_s_3851_;
goto v___jp_3825_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___lam__0(lean_object* v_s_3859_, lean_object* v_prio_3860_){
_start:
{
lean_object* v_pos_3861_; lean_object* v_errorMsg_3862_; lean_object* v___y_3864_; 
v_pos_3861_ = lean_ctor_get(v_s_3859_, 2);
v_errorMsg_3862_ = lean_ctor_get(v_s_3859_, 4);
if (!lean_is_scalar(v_errorMsg_3862_))
{
lean_object* v___x_3868_; 
v___x_3868_ = lean_unsigned_to_nat(0u);
v___y_3864_ = v___x_3868_;
goto v___jp_3863_;
}
else
{
lean_object* v___x_3867_; 
v___x_3867_ = lean_unsigned_to_nat(1u);
v___y_3864_ = v___x_3867_;
goto v___jp_3863_;
}
v___jp_3863_:
{
lean_object* v___x_3865_; lean_object* v___x_3866_; 
v___x_3865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3865_, 0, v___y_3864_);
lean_ctor_set(v___x_3865_, 1, v_prio_3860_);
lean_inc(v_pos_3861_);
v___x_3866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3866_, 0, v_pos_3861_);
lean_ctor_set(v___x_3866_, 1, v___x_3865_);
return v___x_3866_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___lam__0___boxed(lean_object* v_s_3869_, lean_object* v_prio_3870_){
_start:
{
lean_object* v_res_3871_; 
v_res_3871_ = l_Lean_Parser_longestMatchStep___lam__0(v_s_3869_, v_prio_3870_);
lean_dec_ref(v_s_3869_);
return v_res_3871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep(lean_object* v_left_x3f_3872_, lean_object* v_startSize_3873_, lean_object* v_startLhsPrec_3874_, lean_object* v_startPos_3875_, lean_object* v_prevPrio_3876_, lean_object* v_prio_3877_, lean_object* v_p_3878_, lean_object* v_c_3879_, lean_object* v_s_3880_){
_start:
{
lean_object* v_lhsPrec_3881_; lean_object* v_pos_3882_; lean_object* v_errorMsg_3883_; lean_object* v_previousScore_3884_; lean_object* v_fst_3885_; lean_object* v_snd_3886_; lean_object* v___x_3888_; uint8_t v_isShared_3889_; uint8_t v_isSharedCheck_3942_; 
v_lhsPrec_3881_ = lean_ctor_get(v_s_3880_, 1);
lean_inc(v_lhsPrec_3881_);
v_pos_3882_ = lean_ctor_get(v_s_3880_, 2);
lean_inc(v_pos_3882_);
v_errorMsg_3883_ = lean_ctor_get(v_s_3880_, 4);
lean_inc(v_errorMsg_3883_);
lean_inc(v_prevPrio_3876_);
v_previousScore_3884_ = l_Lean_Parser_longestMatchStep___lam__0(v_s_3880_, v_prevPrio_3876_);
v_fst_3885_ = lean_ctor_get(v_previousScore_3884_, 0);
v_snd_3886_ = lean_ctor_get(v_previousScore_3884_, 1);
v_isSharedCheck_3942_ = !lean_is_exclusive(v_previousScore_3884_);
if (v_isSharedCheck_3942_ == 0)
{
v___x_3888_ = v_previousScore_3884_;
v_isShared_3889_ = v_isSharedCheck_3942_;
goto v_resetjp_3887_;
}
else
{
lean_inc(v_snd_3886_);
lean_inc(v_fst_3885_);
lean_dec(v_previousScore_3884_);
v___x_3888_ = lean_box(0);
v_isShared_3889_ = v_isSharedCheck_3942_;
goto v_resetjp_3887_;
}
v_resetjp_3887_:
{
lean_object* v_prevSize_3890_; lean_object* v_s_3891_; lean_object* v_s_3892_; lean_object* v___x_3901_; lean_object* v_fst_3902_; lean_object* v_snd_3903_; uint8_t v___x_3904_; 
v_prevSize_3890_ = l_Lean_Parser_ParserState_stackSize(v_s_3880_);
v_s_3891_ = l_Lean_Parser_ParserState_restore(v_s_3880_, v_prevSize_3890_, v_startPos_3875_);
v_s_3892_ = l_Lean_Parser_runLongestMatchParser(v_left_x3f_3872_, v_startLhsPrec_3874_, v_p_3878_, v_c_3879_, v_s_3891_);
lean_inc(v_prio_3877_);
v___x_3901_ = l_Lean_Parser_longestMatchStep___lam__0(v_s_3892_, v_prio_3877_);
v_fst_3902_ = lean_ctor_get(v___x_3901_, 0);
lean_inc(v_fst_3902_);
v_snd_3903_ = lean_ctor_get(v___x_3901_, 1);
lean_inc(v_snd_3903_);
lean_dec_ref(v___x_3901_);
v___x_3904_ = lean_nat_dec_lt(v_fst_3885_, v_fst_3902_);
if (v___x_3904_ == 0)
{
uint8_t v___x_3905_; 
v___x_3905_ = lean_nat_dec_eq(v_fst_3885_, v_fst_3902_);
lean_dec(v_fst_3902_);
lean_dec(v_fst_3885_);
if (v___x_3905_ == 0)
{
lean_dec(v_snd_3903_);
lean_del_object(v___x_3888_);
lean_dec(v_snd_3886_);
lean_dec(v_prio_3877_);
goto v___jp_3898_;
}
else
{
lean_object* v_fst_3906_; lean_object* v_snd_3907_; lean_object* v_fst_3908_; lean_object* v_snd_3909_; lean_object* v___x_3911_; uint8_t v_isShared_3912_; uint8_t v_isSharedCheck_3941_; 
v_fst_3906_ = lean_ctor_get(v_snd_3886_, 0);
lean_inc(v_fst_3906_);
v_snd_3907_ = lean_ctor_get(v_snd_3886_, 1);
lean_inc(v_snd_3907_);
lean_dec(v_snd_3886_);
v_fst_3908_ = lean_ctor_get(v_snd_3903_, 0);
v_snd_3909_ = lean_ctor_get(v_snd_3903_, 1);
v_isSharedCheck_3941_ = !lean_is_exclusive(v_snd_3903_);
if (v_isSharedCheck_3941_ == 0)
{
v___x_3911_ = v_snd_3903_;
v_isShared_3912_ = v_isSharedCheck_3941_;
goto v_resetjp_3910_;
}
else
{
lean_inc(v_snd_3909_);
lean_inc(v_fst_3908_);
lean_dec(v_snd_3903_);
v___x_3911_ = lean_box(0);
v_isShared_3912_ = v_isSharedCheck_3941_;
goto v_resetjp_3910_;
}
v_resetjp_3910_:
{
uint8_t v___x_3913_; 
v___x_3913_ = lean_nat_dec_lt(v_fst_3906_, v_fst_3908_);
if (v___x_3913_ == 0)
{
uint8_t v___x_3914_; 
v___x_3914_ = lean_nat_dec_eq(v_fst_3906_, v_fst_3908_);
lean_dec(v_fst_3908_);
lean_dec(v_fst_3906_);
if (v___x_3914_ == 0)
{
lean_del_object(v___x_3911_);
lean_dec(v_snd_3909_);
lean_dec(v_snd_3907_);
lean_del_object(v___x_3888_);
lean_dec(v_prio_3877_);
goto v___jp_3898_;
}
else
{
uint8_t v___x_3915_; 
v___x_3915_ = lean_nat_dec_lt(v_snd_3907_, v_snd_3909_);
if (v___x_3915_ == 0)
{
uint8_t v___x_3916_; 
lean_del_object(v___x_3888_);
v___x_3916_ = lean_nat_dec_eq(v_snd_3907_, v_snd_3909_);
lean_dec(v_snd_3909_);
lean_dec(v_snd_3907_);
if (v___x_3916_ == 0)
{
lean_del_object(v___x_3911_);
lean_dec(v_prio_3877_);
goto v___jp_3898_;
}
else
{
lean_dec(v_pos_3882_);
lean_dec(v_prevPrio_3876_);
if (!lean_is_scalar(v_errorMsg_3883_))
{
lean_object* v_val_3936_; lean_object* v___x_3937_; lean_object* v___x_3939_; 
lean_dec(v_lhsPrec_3881_);
v_val_3936_ = lean_ctor_get(v_errorMsg_3883_, 0);
lean_inc(v_val_3936_);
lean_dec_ref_known(v_errorMsg_3883_, 1);
v___x_3937_ = l_Lean_Parser_ParserState_mergeErrors(v_s_3892_, v_prevSize_3890_, v_val_3936_);
lean_dec(v_prevSize_3890_);
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 1, v_prio_3877_);
lean_ctor_set(v___x_3911_, 0, v___x_3937_);
v___x_3939_ = v___x_3911_;
goto v_reusejp_3938_;
}
else
{
lean_object* v_reuseFailAlloc_3940_; 
v_reuseFailAlloc_3940_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3940_, 0, v___x_3937_);
lean_ctor_set(v_reuseFailAlloc_3940_, 1, v_prio_3877_);
v___x_3939_ = v_reuseFailAlloc_3940_;
goto v_reusejp_3938_;
}
v_reusejp_3938_:
{
return v___x_3939_;
}
}
else
{
lean_object* v_stxStack_3917_; lean_object* v_lhsPrec_3918_; lean_object* v_pos_3919_; lean_object* v_cache_3920_; lean_object* v_errorMsg_3921_; lean_object* v_recoveredErrors_3922_; lean_object* v___x_3924_; uint8_t v_isShared_3925_; uint8_t v_isSharedCheck_3935_; 
lean_dec(v_prevSize_3890_);
v_stxStack_3917_ = lean_ctor_get(v_s_3892_, 0);
v_lhsPrec_3918_ = lean_ctor_get(v_s_3892_, 1);
v_pos_3919_ = lean_ctor_get(v_s_3892_, 2);
v_cache_3920_ = lean_ctor_get(v_s_3892_, 3);
v_errorMsg_3921_ = lean_ctor_get(v_s_3892_, 4);
v_recoveredErrors_3922_ = lean_ctor_get(v_s_3892_, 5);
v_isSharedCheck_3935_ = !lean_is_exclusive(v_s_3892_);
if (v_isSharedCheck_3935_ == 0)
{
v___x_3924_ = v_s_3892_;
v_isShared_3925_ = v_isSharedCheck_3935_;
goto v_resetjp_3923_;
}
else
{
lean_inc(v_recoveredErrors_3922_);
lean_inc(v_errorMsg_3921_);
lean_inc(v_cache_3920_);
lean_inc(v_pos_3919_);
lean_inc(v_lhsPrec_3918_);
lean_inc(v_stxStack_3917_);
lean_dec(v_s_3892_);
v___x_3924_ = lean_box(0);
v_isShared_3925_ = v_isSharedCheck_3935_;
goto v_resetjp_3923_;
}
v_resetjp_3923_:
{
lean_object* v___y_3927_; uint8_t v___x_3934_; 
v___x_3934_ = lean_nat_dec_le(v_lhsPrec_3918_, v_lhsPrec_3881_);
if (v___x_3934_ == 0)
{
lean_dec(v_lhsPrec_3918_);
v___y_3927_ = v_lhsPrec_3881_;
goto v___jp_3926_;
}
else
{
lean_dec(v_lhsPrec_3881_);
v___y_3927_ = v_lhsPrec_3918_;
goto v___jp_3926_;
}
v___jp_3926_:
{
lean_object* v___x_3929_; 
if (v_isShared_3925_ == 0)
{
lean_ctor_set(v___x_3924_, 1, v___y_3927_);
v___x_3929_ = v___x_3924_;
goto v_reusejp_3928_;
}
else
{
lean_object* v_reuseFailAlloc_3933_; 
v_reuseFailAlloc_3933_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3933_, 0, v_stxStack_3917_);
lean_ctor_set(v_reuseFailAlloc_3933_, 1, v___y_3927_);
lean_ctor_set(v_reuseFailAlloc_3933_, 2, v_pos_3919_);
lean_ctor_set(v_reuseFailAlloc_3933_, 3, v_cache_3920_);
lean_ctor_set(v_reuseFailAlloc_3933_, 4, v_errorMsg_3921_);
lean_ctor_set(v_reuseFailAlloc_3933_, 5, v_recoveredErrors_3922_);
v___x_3929_ = v_reuseFailAlloc_3933_;
goto v_reusejp_3928_;
}
v_reusejp_3928_:
{
lean_object* v___x_3931_; 
if (v_isShared_3912_ == 0)
{
lean_ctor_set(v___x_3911_, 1, v_prio_3877_);
lean_ctor_set(v___x_3911_, 0, v___x_3929_);
v___x_3931_ = v___x_3911_;
goto v_reusejp_3930_;
}
else
{
lean_object* v_reuseFailAlloc_3932_; 
v_reuseFailAlloc_3932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3932_, 0, v___x_3929_);
lean_ctor_set(v_reuseFailAlloc_3932_, 1, v_prio_3877_);
v___x_3931_ = v_reuseFailAlloc_3932_;
goto v_reusejp_3930_;
}
v_reusejp_3930_:
{
return v___x_3931_;
}
}
}
}
}
}
}
else
{
lean_del_object(v___x_3911_);
lean_dec(v_snd_3909_);
lean_dec(v_snd_3907_);
lean_dec(v_prevSize_3890_);
lean_dec(v_errorMsg_3883_);
lean_dec(v_pos_3882_);
lean_dec(v_lhsPrec_3881_);
lean_dec(v_prevPrio_3876_);
goto v___jp_3893_;
}
}
}
else
{
lean_del_object(v___x_3911_);
lean_dec(v_snd_3909_);
lean_dec(v_fst_3908_);
lean_dec(v_snd_3907_);
lean_dec(v_fst_3906_);
lean_dec(v_prevSize_3890_);
lean_dec(v_errorMsg_3883_);
lean_dec(v_pos_3882_);
lean_dec(v_lhsPrec_3881_);
lean_dec(v_prevPrio_3876_);
goto v___jp_3893_;
}
}
}
}
else
{
lean_dec(v_snd_3903_);
lean_dec(v_fst_3902_);
lean_dec(v_prevSize_3890_);
lean_dec(v_snd_3886_);
lean_dec(v_fst_3885_);
lean_dec(v_errorMsg_3883_);
lean_dec(v_pos_3882_);
lean_dec(v_lhsPrec_3881_);
lean_dec(v_prevPrio_3876_);
goto v___jp_3893_;
}
v___jp_3893_:
{
lean_object* v___x_3894_; lean_object* v___x_3896_; 
v___x_3894_ = l_Lean_Parser_ParserState_keepNewError(v_s_3892_, v_startSize_3873_);
if (v_isShared_3889_ == 0)
{
lean_ctor_set(v___x_3888_, 1, v_prio_3877_);
lean_ctor_set(v___x_3888_, 0, v___x_3894_);
v___x_3896_ = v___x_3888_;
goto v_reusejp_3895_;
}
else
{
lean_object* v_reuseFailAlloc_3897_; 
v_reuseFailAlloc_3897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3897_, 0, v___x_3894_);
lean_ctor_set(v_reuseFailAlloc_3897_, 1, v_prio_3877_);
v___x_3896_ = v_reuseFailAlloc_3897_;
goto v_reusejp_3895_;
}
v_reusejp_3895_:
{
return v___x_3896_;
}
}
v___jp_3898_:
{
lean_object* v___x_3899_; lean_object* v___x_3900_; 
v___x_3899_ = l_Lean_Parser_ParserState_keepPrevError(v_s_3892_, v_prevSize_3890_, v_pos_3882_, v_errorMsg_3883_, v_lhsPrec_3881_);
lean_dec(v_prevSize_3890_);
v___x_3900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3900_, 0, v___x_3899_);
lean_ctor_set(v___x_3900_, 1, v_prevPrio_3876_);
return v___x_3900_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___boxed(lean_object* v_left_x3f_3943_, lean_object* v_startSize_3944_, lean_object* v_startLhsPrec_3945_, lean_object* v_startPos_3946_, lean_object* v_prevPrio_3947_, lean_object* v_prio_3948_, lean_object* v_p_3949_, lean_object* v_c_3950_, lean_object* v_s_3951_){
_start:
{
lean_object* v_res_3952_; 
v_res_3952_ = l_Lean_Parser_longestMatchStep(v_left_x3f_3943_, v_startSize_3944_, v_startLhsPrec_3945_, v_startPos_3946_, v_prevPrio_3947_, v_prio_3948_, v_p_3949_, v_c_3950_, v_s_3951_);
lean_dec(v_startSize_3944_);
return v_res_3952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchMkResult(lean_object* v_startSize_3953_, lean_object* v_s_3954_){
_start:
{
lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; uint8_t v___x_3958_; 
v___x_3955_ = lean_unsigned_to_nat(1u);
v___x_3956_ = lean_nat_add(v_startSize_3953_, v___x_3955_);
v___x_3957_ = l_Lean_Parser_ParserState_stackSize(v_s_3954_);
v___x_3958_ = lean_nat_dec_lt(v___x_3956_, v___x_3957_);
lean_dec(v___x_3957_);
lean_dec(v___x_3956_);
if (v___x_3958_ == 0)
{
return v_s_3954_;
}
else
{
lean_object* v___x_3959_; lean_object* v___x_3960_; 
v___x_3959_ = ((lean_object*)(l_Lean_Parser_orelseFnCore___lam__0___closed__1));
v___x_3960_ = l_Lean_Parser_ParserState_mkNode(v_s_3954_, v___x_3959_, v_startSize_3953_);
return v___x_3960_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchMkResult___boxed(lean_object* v_startSize_3961_, lean_object* v_s_3962_){
_start:
{
lean_object* v_res_3963_; 
v_res_3963_ = l_Lean_Parser_longestMatchMkResult(v_startSize_3961_, v_s_3962_);
lean_dec(v_startSize_3961_);
return v_res_3963_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(lean_object* v_left_x3f_3964_, lean_object* v_startSize_3965_, lean_object* v_startLhsPrec_3966_, lean_object* v_startPos_3967_, lean_object* v_prevPrio_3968_, lean_object* v_ps_3969_, lean_object* v_a_3970_, lean_object* v_a_3971_){
_start:
{
if (!lean_is_scalar(v_ps_3969_))
{
lean_object* v_head_3973_; lean_object* v_fst_3974_; lean_object* v_tail_3975_; lean_object* v_snd_3976_; lean_object* v_fn_3977_; lean_object* v___x_3978_; lean_object* v_fst_3979_; lean_object* v_snd_3980_; 
v_head_3973_ = lean_ctor_get(v_ps_3969_, 0);
lean_inc(v_head_3973_);
v_fst_3974_ = lean_ctor_get(v_head_3973_, 0);
lean_inc(v_fst_3974_);
v_tail_3975_ = lean_ctor_get(v_ps_3969_, 1);
lean_inc(v_tail_3975_);
lean_dec_ref_known(v_ps_3969_, 2);
v_snd_3976_ = lean_ctor_get(v_head_3973_, 1);
lean_inc(v_snd_3976_);
lean_dec(v_head_3973_);
v_fn_3977_ = lean_ctor_get(v_fst_3974_, 1);
lean_inc_ref(v_fn_3977_);
lean_dec(v_fst_3974_);
lean_inc_ref(v_a_3970_);
lean_inc(v_startPos_3967_);
lean_inc(v_startLhsPrec_3966_);
lean_inc(v_left_x3f_3964_);
v___x_3978_ = l_Lean_Parser_longestMatchStep(v_left_x3f_3964_, v_startSize_3965_, v_startLhsPrec_3966_, v_startPos_3967_, v_prevPrio_3968_, v_snd_3976_, v_fn_3977_, v_a_3970_, v_a_3971_);
v_fst_3979_ = lean_ctor_get(v___x_3978_, 0);
lean_inc(v_fst_3979_);
v_snd_3980_ = lean_ctor_get(v___x_3978_, 1);
lean_inc(v_snd_3980_);
lean_dec_ref(v___x_3978_);
v_prevPrio_3968_ = v_snd_3980_;
v_ps_3969_ = v_tail_3975_;
v_a_3971_ = v_fst_3979_;
goto _start;
}
else
{
lean_object* v___x_3972_; 
lean_dec_ref(v_a_3970_);
lean_dec(v_prevPrio_3968_);
lean_dec(v_startPos_3967_);
lean_dec(v_startLhsPrec_3966_);
lean_dec(v_left_x3f_3964_);
v___x_3972_ = l_Lean_Parser_longestMatchMkResult(v_startSize_3965_, v_a_3971_);
return v___x_3972_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse___boxed(lean_object* v_left_x3f_3982_, lean_object* v_startSize_3983_, lean_object* v_startLhsPrec_3984_, lean_object* v_startPos_3985_, lean_object* v_prevPrio_3986_, lean_object* v_ps_3987_, lean_object* v_a_3988_, lean_object* v_a_3989_){
_start:
{
lean_object* v_res_3990_; 
v_res_3990_ = l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(v_left_x3f_3982_, v_startSize_3983_, v_startLhsPrec_3984_, v_startPos_3985_, v_prevPrio_3986_, v_ps_3987_, v_a_3988_, v_a_3989_);
lean_dec(v_startSize_3983_);
return v_res_3990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFnAux(lean_object* v_left_x3f_3991_, lean_object* v_startSize_3992_, lean_object* v_startLhsPrec_3993_, lean_object* v_startPos_3994_, lean_object* v_prevPrio_3995_, lean_object* v_ps_3996_, lean_object* v_a_3997_, lean_object* v_a_3998_){
_start:
{
lean_object* v___x_3999_; 
v___x_3999_ = l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(v_left_x3f_3991_, v_startSize_3992_, v_startLhsPrec_3993_, v_startPos_3994_, v_prevPrio_3995_, v_ps_3996_, v_a_3997_, v_a_3998_);
return v___x_3999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFnAux___boxed(lean_object* v_left_x3f_4000_, lean_object* v_startSize_4001_, lean_object* v_startLhsPrec_4002_, lean_object* v_startPos_4003_, lean_object* v_prevPrio_4004_, lean_object* v_ps_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_){
_start:
{
lean_object* v_res_4008_; 
v_res_4008_ = l_Lean_Parser_longestMatchFnAux(v_left_x3f_4000_, v_startSize_4001_, v_startLhsPrec_4002_, v_startPos_4003_, v_prevPrio_4004_, v_ps_4005_, v_a_4006_, v_a_4007_);
lean_dec(v_startSize_4001_);
return v_res_4008_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFn(lean_object* v_left_x3f_4010_, lean_object* v_x_4011_, lean_object* v_a_4012_, lean_object* v_a_4013_){
_start:
{
if (!lean_is_scalar(v_x_4011_))
{
lean_object* v_tail_4016_; 
v_tail_4016_ = lean_ctor_get(v_x_4011_, 1);
if (lean_obj_tag(v_tail_4016_) == 0)
{
lean_object* v_head_4017_; lean_object* v_fst_4018_; lean_object* v_lhsPrec_4019_; lean_object* v_fn_4020_; lean_object* v___x_4021_; 
v_head_4017_ = lean_ctor_get(v_x_4011_, 0);
lean_inc(v_head_4017_);
lean_dec_ref_known(v_x_4011_, 2);
v_fst_4018_ = lean_ctor_get(v_head_4017_, 0);
lean_inc(v_fst_4018_);
lean_dec(v_head_4017_);
v_lhsPrec_4019_ = lean_ctor_get(v_a_4013_, 1);
lean_inc(v_lhsPrec_4019_);
v_fn_4020_ = lean_ctor_get(v_fst_4018_, 1);
lean_inc_ref(v_fn_4020_);
lean_dec(v_fst_4018_);
v___x_4021_ = l_Lean_Parser_runLongestMatchParser(v_left_x3f_4010_, v_lhsPrec_4019_, v_fn_4020_, v_a_4012_, v_a_4013_);
return v___x_4021_;
}
else
{
lean_object* v_head_4022_; lean_object* v_fst_4023_; lean_object* v_lhsPrec_4024_; lean_object* v_pos_4025_; lean_object* v_snd_4026_; lean_object* v_fn_4027_; lean_object* v_startSize_4028_; lean_object* v_s_4029_; lean_object* v___x_4030_; 
lean_inc(v_tail_4016_);
v_head_4022_ = lean_ctor_get(v_x_4011_, 0);
lean_inc(v_head_4022_);
lean_dec_ref_known(v_x_4011_, 2);
v_fst_4023_ = lean_ctor_get(v_head_4022_, 0);
lean_inc(v_fst_4023_);
v_lhsPrec_4024_ = lean_ctor_get(v_a_4013_, 1);
lean_inc_n(v_lhsPrec_4024_, 2);
v_pos_4025_ = lean_ctor_get(v_a_4013_, 2);
lean_inc(v_pos_4025_);
v_snd_4026_ = lean_ctor_get(v_head_4022_, 1);
lean_inc(v_snd_4026_);
lean_dec(v_head_4022_);
v_fn_4027_ = lean_ctor_get(v_fst_4023_, 1);
lean_inc_ref(v_fn_4027_);
lean_dec(v_fst_4023_);
v_startSize_4028_ = l_Lean_Parser_ParserState_stackSize(v_a_4013_);
lean_inc_ref(v_a_4012_);
lean_inc(v_left_x3f_4010_);
v_s_4029_ = l_Lean_Parser_runLongestMatchParser(v_left_x3f_4010_, v_lhsPrec_4024_, v_fn_4027_, v_a_4012_, v_a_4013_);
v___x_4030_ = l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(v_left_x3f_4010_, v_startSize_4028_, v_lhsPrec_4024_, v_pos_4025_, v_snd_4026_, v_tail_4016_, v_a_4012_, v_s_4029_);
lean_dec(v_startSize_4028_);
return v___x_4030_;
}
}
else
{
lean_object* v___x_4014_; lean_object* v___x_4015_; 
lean_dec_ref(v_a_4012_);
lean_dec(v_left_x3f_4010_);
v___x_4014_ = ((lean_object*)(l_Lean_Parser_longestMatchFn___closed__0));
v___x_4015_ = l_Lean_Parser_ParserState_mkError(v_a_4013_, v___x_4014_);
return v___x_4015_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_anyOfFn(lean_object* v_x_4032_, lean_object* v_x_4033_, lean_object* v_x_4034_){
_start:
{
if (!lean_is_scalar(v_x_4032_))
{
lean_object* v_tail_4037_; 
v_tail_4037_ = lean_ctor_get(v_x_4032_, 1);
if (lean_obj_tag(v_tail_4037_) == 0)
{
lean_object* v_head_4038_; lean_object* v_fn_4039_; lean_object* v___x_4040_; 
v_head_4038_ = lean_ctor_get(v_x_4032_, 0);
lean_inc(v_head_4038_);
lean_dec_ref_known(v_x_4032_, 2);
v_fn_4039_ = lean_ctor_get(v_head_4038_, 1);
lean_inc_ref(v_fn_4039_);
lean_dec(v_head_4038_);
v___x_4040_ = lean_apply_2(v_fn_4039_, v_x_4033_, v_x_4034_);
return v___x_4040_;
}
else
{
lean_object* v_head_4041_; lean_object* v_fn_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; 
lean_inc(v_tail_4037_);
v_head_4041_ = lean_ctor_get(v_x_4032_, 0);
lean_inc(v_head_4041_);
lean_dec_ref_known(v_x_4032_, 2);
v_fn_4042_ = lean_ctor_get(v_head_4041_, 1);
lean_inc_ref(v_fn_4042_);
lean_dec(v_head_4041_);
v___x_4043_ = lean_alloc_closure((void*)(l_Lean_Parser_anyOfFn), 3, 1);
lean_closure_set(v___x_4043_, 0, v_tail_4037_);
v___x_4044_ = l_Lean_Parser_orelseFn(v_fn_4042_, v___x_4043_, v_x_4033_, v_x_4034_);
return v___x_4044_;
}
}
else
{
lean_object* v___x_4035_; lean_object* v___x_4036_; 
lean_dec_ref(v_x_4033_);
v___x_4035_ = ((lean_object*)(l_Lean_Parser_anyOfFn___closed__0));
v___x_4036_ = l_Lean_Parser_ParserState_mkError(v_x_4034_, v___x_4035_);
return v___x_4036_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColEqFn(lean_object* v_errorMsg_4045_, lean_object* v_c_4046_, lean_object* v_s_4047_){
_start:
{
lean_object* v_toCacheableParserContext_4048_; lean_object* v_savedPos_x3f_4049_; 
v_toCacheableParserContext_4048_ = lean_ctor_get(v_c_4046_, 2);
v_savedPos_x3f_4049_ = lean_ctor_get(v_toCacheableParserContext_4048_, 2);
lean_inc(v_savedPos_x3f_4049_);
if (!lean_is_scalar(v_savedPos_x3f_4049_))
{
lean_object* v_toInputContext_4050_; lean_object* v_val_4051_; lean_object* v_fileMap_4052_; lean_object* v_pos_4053_; lean_object* v_savedPos_4054_; lean_object* v_pos_4055_; lean_object* v_column_4056_; lean_object* v_column_4057_; uint8_t v___x_4058_; 
v_toInputContext_4050_ = lean_ctor_get(v_c_4046_, 0);
lean_inc_ref(v_toInputContext_4050_);
lean_dec_ref(v_c_4046_);
v_val_4051_ = lean_ctor_get(v_savedPos_x3f_4049_, 0);
lean_inc(v_val_4051_);
lean_dec_ref_known(v_savedPos_x3f_4049_, 1);
v_fileMap_4052_ = lean_ctor_get(v_toInputContext_4050_, 2);
lean_inc_ref_n(v_fileMap_4052_, 2);
lean_dec_ref(v_toInputContext_4050_);
v_pos_4053_ = lean_ctor_get(v_s_4047_, 2);
v_savedPos_4054_ = l_Lean_FileMap_toPosition(v_fileMap_4052_, v_val_4051_);
lean_dec(v_val_4051_);
v_pos_4055_ = l_Lean_FileMap_toPosition(v_fileMap_4052_, v_pos_4053_);
v_column_4056_ = lean_ctor_get(v_pos_4055_, 1);
lean_inc(v_column_4056_);
lean_dec_ref(v_pos_4055_);
v_column_4057_ = lean_ctor_get(v_savedPos_4054_, 1);
lean_inc(v_column_4057_);
lean_dec_ref(v_savedPos_4054_);
v___x_4058_ = lean_nat_dec_eq(v_column_4056_, v_column_4057_);
lean_dec(v_column_4057_);
lean_dec(v_column_4056_);
if (v___x_4058_ == 0)
{
lean_object* v___x_4059_; 
v___x_4059_ = l_Lean_Parser_ParserState_mkError(v_s_4047_, v_errorMsg_4045_);
return v___x_4059_;
}
else
{
lean_dec_ref(v_errorMsg_4045_);
return v_s_4047_;
}
}
else
{
lean_dec_ref(v_c_4046_);
lean_dec_ref(v_errorMsg_4045_);
return v_s_4047_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColEq(lean_object* v_errorMsg_4060_){
_start:
{
lean_object* v___x_4061_; lean_object* v___x_4062_; lean_object* v___x_4063_; 
v___x_4061_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4062_ = lean_alloc_closure((void*)(l_Lean_Parser_checkColEqFn), 3, 1);
lean_closure_set(v___x_4062_, 0, v_errorMsg_4060_);
v___x_4063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4063_, 0, v___x_4061_);
lean_ctor_set(v___x_4063_, 1, v___x_4062_);
return v___x_4063_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1(){
_start:
{
lean_object* v___x_4071_; lean_object* v___x_4072_; 
v___x_4071_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__1));
v___x_4072_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_4071_, v___x_4072_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___boxed(lean_object* v_a_4075_){
_start:
{
lean_object* v_res_4076_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1();
v_res_4076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4076_, 0, _res.v0);
}
return v_res_4076_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGeFn(lean_object* v_errorMsg_4077_, lean_object* v_c_4078_, lean_object* v_s_4079_){
_start:
{
lean_object* v_toCacheableParserContext_4080_; lean_object* v_savedPos_x3f_4081_; 
v_toCacheableParserContext_4080_ = lean_ctor_get(v_c_4078_, 2);
v_savedPos_x3f_4081_ = lean_ctor_get(v_toCacheableParserContext_4080_, 2);
lean_inc(v_savedPos_x3f_4081_);
if (!lean_is_scalar(v_savedPos_x3f_4081_))
{
lean_object* v_toInputContext_4082_; lean_object* v_val_4083_; lean_object* v_fileMap_4084_; lean_object* v_pos_4085_; lean_object* v_savedPos_4086_; lean_object* v_column_4087_; lean_object* v_pos_4088_; lean_object* v_column_4089_; uint8_t v___x_4090_; 
v_toInputContext_4082_ = lean_ctor_get(v_c_4078_, 0);
lean_inc_ref(v_toInputContext_4082_);
lean_dec_ref(v_c_4078_);
v_val_4083_ = lean_ctor_get(v_savedPos_x3f_4081_, 0);
lean_inc(v_val_4083_);
lean_dec_ref_known(v_savedPos_x3f_4081_, 1);
v_fileMap_4084_ = lean_ctor_get(v_toInputContext_4082_, 2);
lean_inc_ref_n(v_fileMap_4084_, 2);
lean_dec_ref(v_toInputContext_4082_);
v_pos_4085_ = lean_ctor_get(v_s_4079_, 2);
v_savedPos_4086_ = l_Lean_FileMap_toPosition(v_fileMap_4084_, v_val_4083_);
lean_dec(v_val_4083_);
v_column_4087_ = lean_ctor_get(v_savedPos_4086_, 1);
lean_inc(v_column_4087_);
lean_dec_ref(v_savedPos_4086_);
v_pos_4088_ = l_Lean_FileMap_toPosition(v_fileMap_4084_, v_pos_4085_);
v_column_4089_ = lean_ctor_get(v_pos_4088_, 1);
lean_inc(v_column_4089_);
lean_dec_ref(v_pos_4088_);
v___x_4090_ = lean_nat_dec_le(v_column_4087_, v_column_4089_);
lean_dec(v_column_4089_);
lean_dec(v_column_4087_);
if (v___x_4090_ == 0)
{
lean_object* v___x_4091_; 
v___x_4091_ = l_Lean_Parser_ParserState_mkError(v_s_4079_, v_errorMsg_4077_);
return v___x_4091_;
}
else
{
lean_dec_ref(v_errorMsg_4077_);
return v_s_4079_;
}
}
else
{
lean_dec_ref(v_c_4078_);
lean_dec_ref(v_errorMsg_4077_);
return v_s_4079_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGe(lean_object* v_errorMsg_4092_){
_start:
{
lean_object* v___x_4093_; lean_object* v___x_4094_; lean_object* v___x_4095_; 
v___x_4093_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_4094_ = lean_alloc_closure((void*)(l_Lean_Parser_checkColGeFn), 3, 1);
lean_closure_set(v___x_4094_, 0, v_errorMsg_4092_);
v___x_4095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4095_, 0, v___x_4093_);
lean_ctor_set(v___x_4095_, 1, v___x_4094_);
return v___x_4095_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1(){
_start:
{
lean_object* v___x_4103_; lean_object* v___x_4104_; 
v___x_4103_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__1));
v___x_4104_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_4103_, v___x_4104_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___boxed(lean_object* v_a_4107_){
_start:
{
lean_object* v_res_4108_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1();
v_res_4108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4108_, 0, _res.v0);
}
return v_res_4108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGtFn(lean_object* v_errorMsg_4109_, lean_object* v_c_4110_, lean_object* v_s_4111_){
_start:
{
lean_object* v_toCacheableParserContext_4112_; lean_object* v_savedPos_x3f_4113_; 
v_toCacheableParserContext_4112_ = lean_ctor_get(v_c_4110_, 2);
v_savedPos_x3f_4113_ = lean_ctor_get(v_toCacheableParserContext_4112_, 2);
lean_inc(v_savedPos_x3f_4113_);
if (!lean_is_scalar(v_savedPos_x3f_4113_))
{
lean_object* v_toInputContext_4114_; lean_object* v_val_4115_; lean_object* v_fileMap_4116_; lean_object* v_pos_4117_; lean_object* v_savedPos_4118_; lean_object* v_column_4119_; lean_object* v_pos_4120_; lean_object* v_column_4121_; uint8_t v___x_4122_; 
v_toInputContext_4114_ = lean_ctor_get(v_c_4110_, 0);
lean_inc_ref(v_toInputContext_4114_);
lean_dec_ref(v_c_4110_);
v_val_4115_ = lean_ctor_get(v_savedPos_x3f_4113_, 0);
lean_inc(v_val_4115_);
lean_dec_ref_known(v_savedPos_x3f_4113_, 1);
v_fileMap_4116_ = lean_ctor_get(v_toInputContext_4114_, 2);
lean_inc_ref_n(v_fileMap_4116_, 2);
lean_dec_ref(v_toInputContext_4114_);
v_pos_4117_ = lean_ctor_get(v_s_4111_, 2);
v_savedPos_4118_ = l_Lean_FileMap_toPosition(v_fileMap_4116_, v_val_4115_);
lean_dec(v_val_4115_);
v_column_4119_ = lean_ctor_get(v_savedPos_4118_, 1);
lean_inc(v_column_4119_);
lean_dec_ref(v_savedPos_4118_);
v_pos_4120_ = l_Lean_FileMap_toPosition(v_fileMap_4116_, v_pos_4117_);
v_column_4121_ = lean_ctor_get(v_pos_4120_, 1);
lean_inc(v_column_4121_);
lean_dec_ref(v_pos_4120_);
v___x_4122_ = lean_nat_dec_lt(v_column_4119_, v_column_4121_);
lean_dec(v_column_4121_);
lean_dec(v_column_4119_);
if (v___x_4122_ == 0)
{
lean_object* v___x_4123_; 
v___x_4123_ = l_Lean_Parser_ParserState_mkError(v_s_4111_, v_errorMsg_4109_);
return v___x_4123_;
}
else
{
lean_dec_ref(v_errorMsg_4109_);
return v_s_4111_;
}
}
else
{
lean_dec_ref(v_c_4110_);
lean_dec_ref(v_errorMsg_4109_);
return v_s_4111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGt(lean_object* v_errorMsg_4124_){
_start:
{
lean_object* v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; 
v___x_4125_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4126_ = lean_alloc_closure((void*)(l_Lean_Parser_checkColGtFn), 3, 1);
lean_closure_set(v___x_4126_, 0, v_errorMsg_4124_);
v___x_4127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4127_, 0, v___x_4125_);
lean_ctor_set(v___x_4127_, 1, v___x_4126_);
return v___x_4127_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1(){
_start:
{
lean_object* v___x_4135_; lean_object* v___x_4136_; 
v___x_4135_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__1));
v___x_4136_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_4135_, v___x_4136_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___boxed(lean_object* v_a_4139_){
_start:
{
lean_object* v_res_4140_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1();
v_res_4140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4140_, 0, _res.v0);
}
return v_res_4140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLineEqFn(lean_object* v_errorMsg_4141_, lean_object* v_c_4142_, lean_object* v_s_4143_){
_start:
{
lean_object* v_toCacheableParserContext_4144_; lean_object* v_savedPos_x3f_4145_; 
v_toCacheableParserContext_4144_ = lean_ctor_get(v_c_4142_, 2);
v_savedPos_x3f_4145_ = lean_ctor_get(v_toCacheableParserContext_4144_, 2);
lean_inc(v_savedPos_x3f_4145_);
if (!lean_is_scalar(v_savedPos_x3f_4145_))
{
lean_object* v_toInputContext_4146_; lean_object* v_val_4147_; lean_object* v_fileMap_4148_; lean_object* v_pos_4149_; lean_object* v_savedPos_4150_; lean_object* v_pos_4151_; lean_object* v_line_4152_; lean_object* v_line_4153_; uint8_t v___x_4154_; 
v_toInputContext_4146_ = lean_ctor_get(v_c_4142_, 0);
lean_inc_ref(v_toInputContext_4146_);
lean_dec_ref(v_c_4142_);
v_val_4147_ = lean_ctor_get(v_savedPos_x3f_4145_, 0);
lean_inc(v_val_4147_);
lean_dec_ref_known(v_savedPos_x3f_4145_, 1);
v_fileMap_4148_ = lean_ctor_get(v_toInputContext_4146_, 2);
lean_inc_ref_n(v_fileMap_4148_, 2);
lean_dec_ref(v_toInputContext_4146_);
v_pos_4149_ = lean_ctor_get(v_s_4143_, 2);
v_savedPos_4150_ = l_Lean_FileMap_toPosition(v_fileMap_4148_, v_val_4147_);
lean_dec(v_val_4147_);
v_pos_4151_ = l_Lean_FileMap_toPosition(v_fileMap_4148_, v_pos_4149_);
v_line_4152_ = lean_ctor_get(v_pos_4151_, 0);
lean_inc(v_line_4152_);
lean_dec_ref(v_pos_4151_);
v_line_4153_ = lean_ctor_get(v_savedPos_4150_, 0);
lean_inc(v_line_4153_);
lean_dec_ref(v_savedPos_4150_);
v___x_4154_ = lean_nat_dec_eq(v_line_4152_, v_line_4153_);
lean_dec(v_line_4153_);
lean_dec(v_line_4152_);
if (v___x_4154_ == 0)
{
lean_object* v___x_4155_; 
v___x_4155_ = l_Lean_Parser_ParserState_mkError(v_s_4143_, v_errorMsg_4141_);
return v___x_4155_;
}
else
{
lean_dec_ref(v_errorMsg_4141_);
return v_s_4143_;
}
}
else
{
lean_dec_ref(v_c_4142_);
lean_dec_ref(v_errorMsg_4141_);
return v_s_4143_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLineEq(lean_object* v_errorMsg_4156_){
_start:
{
lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; 
v___x_4157_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4158_ = lean_alloc_closure((void*)(l_Lean_Parser_checkLineEqFn), 3, 1);
lean_closure_set(v___x_4158_, 0, v_errorMsg_4156_);
v___x_4159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4159_, 0, v___x_4157_);
lean_ctor_set(v___x_4159_, 1, v___x_4158_);
return v___x_4159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1(){
_start:
{
lean_object* v___x_4167_; lean_object* v___x_4168_; 
v___x_4167_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__1));
v___x_4168_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_4167_, v___x_4168_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___boxed(lean_object* v_a_4171_){
_start:
{
lean_object* v_res_4172_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1();
v_res_4172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4172_, 0, _res.v0);
}
return v_res_4172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__0(lean_object* v___y_4173_, lean_object* v_x_4174_){
_start:
{
lean_object* v_prec_4175_; lean_object* v_quotDepth_4176_; uint8_t v_suppressInsideQuot_4177_; lean_object* v_forbiddenTks_4178_; lean_object* v___x_4180_; uint8_t v_isShared_4181_; uint8_t v_isSharedCheck_4187_; 
v_prec_4175_ = lean_ctor_get(v_x_4174_, 0);
v_quotDepth_4176_ = lean_ctor_get(v_x_4174_, 1);
v_suppressInsideQuot_4177_ = lean_ctor_get_uint8(v_x_4174_, sizeof(void*)*4);
v_forbiddenTks_4178_ = lean_ctor_get(v_x_4174_, 3);
v_isSharedCheck_4187_ = !lean_is_exclusive(v_x_4174_);
if (v_isSharedCheck_4187_ == 0)
{
lean_object* v_unused_4188_; 
v_unused_4188_ = lean_ctor_get(v_x_4174_, 2);
lean_dec(v_unused_4188_);
v___x_4180_ = v_x_4174_;
v_isShared_4181_ = v_isSharedCheck_4187_;
goto v_resetjp_4179_;
}
else
{
lean_inc(v_forbiddenTks_4178_);
lean_inc(v_quotDepth_4176_);
lean_inc(v_prec_4175_);
lean_dec(v_x_4174_);
v___x_4180_ = lean_box(0);
v_isShared_4181_ = v_isSharedCheck_4187_;
goto v_resetjp_4179_;
}
v_resetjp_4179_:
{
lean_object* v_pos_4182_; lean_object* v___x_4183_; lean_object* v___x_4185_; 
v_pos_4182_ = lean_ctor_get(v___y_4173_, 2);
lean_inc(v_pos_4182_);
v___x_4183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4183_, 0, v_pos_4182_);
if (v_isShared_4181_ == 0)
{
lean_ctor_set(v___x_4180_, 2, v___x_4183_);
v___x_4185_ = v___x_4180_;
goto v_reusejp_4184_;
}
else
{
lean_object* v_reuseFailAlloc_4186_; 
v_reuseFailAlloc_4186_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4186_, 0, v_prec_4175_);
lean_ctor_set(v_reuseFailAlloc_4186_, 1, v_quotDepth_4176_);
lean_ctor_set(v_reuseFailAlloc_4186_, 2, v___x_4183_);
lean_ctor_set(v_reuseFailAlloc_4186_, 3, v_forbiddenTks_4178_);
lean_ctor_set_uint8(v_reuseFailAlloc_4186_, sizeof(void*)*4, v_suppressInsideQuot_4177_);
v___x_4185_ = v_reuseFailAlloc_4186_;
goto v_reusejp_4184_;
}
v_reusejp_4184_:
{
return v___x_4185_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__0___boxed(lean_object* v___y_4189_, lean_object* v_x_4190_){
_start:
{
lean_object* v_res_4191_; 
v_res_4191_ = l_Lean_Parser_withPosition___lam__0(v___y_4189_, v_x_4190_);
lean_dec_ref(v___y_4189_);
return v_res_4191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__1(lean_object* v_fn_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_){
_start:
{
lean_object* v___f_4195_; lean_object* v___x_4196_; 
lean_inc_ref(v___y_4194_);
v___f_4195_ = lean_alloc_closure((void*)(l_Lean_Parser_withPosition___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4195_, 0, v___y_4194_);
v___x_4196_ = l_Lean_Parser_adaptCacheableContextFn(v___f_4195_, v_fn_4192_, v___y_4193_, v___y_4194_);
return v___x_4196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition(lean_object* v_p_4197_){
_start:
{
lean_object* v_info_4198_; lean_object* v_fn_4199_; lean_object* v___x_4201_; uint8_t v_isShared_4202_; uint8_t v_isSharedCheck_4207_; 
v_info_4198_ = lean_ctor_get(v_p_4197_, 0);
v_fn_4199_ = lean_ctor_get(v_p_4197_, 1);
v_isSharedCheck_4207_ = !lean_is_exclusive(v_p_4197_);
if (v_isSharedCheck_4207_ == 0)
{
v___x_4201_ = v_p_4197_;
v_isShared_4202_ = v_isSharedCheck_4207_;
goto v_resetjp_4200_;
}
else
{
lean_inc(v_fn_4199_);
lean_inc(v_info_4198_);
lean_dec(v_p_4197_);
v___x_4201_ = lean_box(0);
v_isShared_4202_ = v_isSharedCheck_4207_;
goto v_resetjp_4200_;
}
v_resetjp_4200_:
{
lean_object* v___f_4203_; lean_object* v___x_4205_; 
v___f_4203_ = lean_alloc_closure((void*)(l_Lean_Parser_withPosition___lam__1), 3, 1);
lean_closure_set(v___f_4203_, 0, v_fn_4199_);
if (v_isShared_4202_ == 0)
{
lean_ctor_set(v___x_4201_, 1, v___f_4203_);
v___x_4205_ = v___x_4201_;
goto v_reusejp_4204_;
}
else
{
lean_object* v_reuseFailAlloc_4206_; 
v_reuseFailAlloc_4206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4206_, 0, v_info_4198_);
lean_ctor_set(v_reuseFailAlloc_4206_, 1, v___f_4203_);
v___x_4205_ = v_reuseFailAlloc_4206_;
goto v_reusejp_4204_;
}
v_reusejp_4204_:
{
return v___x_4205_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1(){
_start:
{
lean_object* v___x_4215_; lean_object* v___x_4216_; 
v___x_4215_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__1));
v___x_4216_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_4215_, v___x_4216_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___boxed(lean_object* v_a_4219_){
_start:
{
lean_object* v_res_4220_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1();
v_res_4220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4220_, 0, _res.v0);
}
return v_res_4220_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__0(lean_object* v_prev_4221_, lean_object* v_pos_4222_, lean_object* v_c_4223_){
_start:
{
uint8_t v___x_4224_; 
v___x_4224_ = l_Lean_Parser_checkTailLinebreak(v_prev_4221_);
if (v___x_4224_ == 0)
{
lean_dec(v_pos_4222_);
return v_c_4223_;
}
else
{
lean_object* v_prec_4225_; lean_object* v_quotDepth_4226_; uint8_t v_suppressInsideQuot_4227_; lean_object* v_forbiddenTks_4228_; lean_object* v___x_4230_; uint8_t v_isShared_4231_; uint8_t v_isSharedCheck_4236_; 
v_prec_4225_ = lean_ctor_get(v_c_4223_, 0);
v_quotDepth_4226_ = lean_ctor_get(v_c_4223_, 1);
v_suppressInsideQuot_4227_ = lean_ctor_get_uint8(v_c_4223_, sizeof(void*)*4);
v_forbiddenTks_4228_ = lean_ctor_get(v_c_4223_, 3);
v_isSharedCheck_4236_ = !lean_is_exclusive(v_c_4223_);
if (v_isSharedCheck_4236_ == 0)
{
lean_object* v_unused_4237_; 
v_unused_4237_ = lean_ctor_get(v_c_4223_, 2);
lean_dec(v_unused_4237_);
v___x_4230_ = v_c_4223_;
v_isShared_4231_ = v_isSharedCheck_4236_;
goto v_resetjp_4229_;
}
else
{
lean_inc(v_forbiddenTks_4228_);
lean_inc(v_quotDepth_4226_);
lean_inc(v_prec_4225_);
lean_dec(v_c_4223_);
v___x_4230_ = lean_box(0);
v_isShared_4231_ = v_isSharedCheck_4236_;
goto v_resetjp_4229_;
}
v_resetjp_4229_:
{
lean_object* v___x_4232_; lean_object* v___x_4234_; 
v___x_4232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4232_, 0, v_pos_4222_);
if (v_isShared_4231_ == 0)
{
lean_ctor_set(v___x_4230_, 2, v___x_4232_);
v___x_4234_ = v___x_4230_;
goto v_reusejp_4233_;
}
else
{
lean_object* v_reuseFailAlloc_4235_; 
v_reuseFailAlloc_4235_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4235_, 0, v_prec_4225_);
lean_ctor_set(v_reuseFailAlloc_4235_, 1, v_quotDepth_4226_);
lean_ctor_set(v_reuseFailAlloc_4235_, 2, v___x_4232_);
lean_ctor_set(v_reuseFailAlloc_4235_, 3, v_forbiddenTks_4228_);
lean_ctor_set_uint8(v_reuseFailAlloc_4235_, sizeof(void*)*4, v_suppressInsideQuot_4227_);
v___x_4234_ = v_reuseFailAlloc_4235_;
goto v_reusejp_4233_;
}
v_reusejp_4233_:
{
return v___x_4234_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__0___boxed(lean_object* v_prev_4238_, lean_object* v_pos_4239_, lean_object* v_c_4240_){
_start:
{
lean_object* v_res_4241_; 
v_res_4241_ = l_Lean_Parser_withPositionAfterLinebreak___lam__0(v_prev_4238_, v_pos_4239_, v_c_4240_);
lean_dec(v_prev_4238_);
return v_res_4241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__1(lean_object* v_fn_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_){
_start:
{
lean_object* v_stxStack_4245_; lean_object* v_pos_4246_; lean_object* v_prev_4247_; lean_object* v___f_4248_; lean_object* v___x_4249_; 
v_stxStack_4245_ = lean_ctor_get(v___y_4244_, 0);
v_pos_4246_ = lean_ctor_get(v___y_4244_, 2);
v_prev_4247_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_4245_);
lean_inc(v_pos_4246_);
v___f_4248_ = lean_alloc_closure((void*)(l_Lean_Parser_withPositionAfterLinebreak___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4248_, 0, v_prev_4247_);
lean_closure_set(v___f_4248_, 1, v_pos_4246_);
v___x_4249_ = l_Lean_Parser_adaptCacheableContextFn(v___f_4248_, v_fn_4242_, v___y_4243_, v___y_4244_);
return v___x_4249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak(lean_object* v_p_4250_){
_start:
{
lean_object* v_info_4251_; lean_object* v_fn_4252_; lean_object* v___x_4254_; uint8_t v_isShared_4255_; uint8_t v_isSharedCheck_4260_; 
v_info_4251_ = lean_ctor_get(v_p_4250_, 0);
v_fn_4252_ = lean_ctor_get(v_p_4250_, 1);
v_isSharedCheck_4260_ = !lean_is_exclusive(v_p_4250_);
if (v_isSharedCheck_4260_ == 0)
{
v___x_4254_ = v_p_4250_;
v_isShared_4255_ = v_isSharedCheck_4260_;
goto v_resetjp_4253_;
}
else
{
lean_inc(v_fn_4252_);
lean_inc(v_info_4251_);
lean_dec(v_p_4250_);
v___x_4254_ = lean_box(0);
v_isShared_4255_ = v_isSharedCheck_4260_;
goto v_resetjp_4253_;
}
v_resetjp_4253_:
{
lean_object* v___f_4256_; lean_object* v___x_4258_; 
v___f_4256_ = lean_alloc_closure((void*)(l_Lean_Parser_withPositionAfterLinebreak___lam__1), 3, 1);
lean_closure_set(v___f_4256_, 0, v_fn_4252_);
if (v_isShared_4255_ == 0)
{
lean_ctor_set(v___x_4254_, 1, v___f_4256_);
v___x_4258_ = v___x_4254_;
goto v_reusejp_4257_;
}
else
{
lean_object* v_reuseFailAlloc_4259_; 
v_reuseFailAlloc_4259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4259_, 0, v_info_4251_);
lean_ctor_set(v_reuseFailAlloc_4259_, 1, v___f_4256_);
v___x_4258_ = v_reuseFailAlloc_4259_;
goto v_reusejp_4257_;
}
v_reusejp_4257_:
{
return v___x_4258_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutPosition___lam__0(lean_object* v_x_4261_){
_start:
{
lean_object* v_prec_4262_; lean_object* v_quotDepth_4263_; uint8_t v_suppressInsideQuot_4264_; lean_object* v_forbiddenTks_4265_; lean_object* v___x_4267_; uint8_t v_isShared_4268_; uint8_t v_isSharedCheck_4273_; 
v_prec_4262_ = lean_ctor_get(v_x_4261_, 0);
v_quotDepth_4263_ = lean_ctor_get(v_x_4261_, 1);
v_suppressInsideQuot_4264_ = lean_ctor_get_uint8(v_x_4261_, sizeof(void*)*4);
v_forbiddenTks_4265_ = lean_ctor_get(v_x_4261_, 3);
v_isSharedCheck_4273_ = !lean_is_exclusive(v_x_4261_);
if (v_isSharedCheck_4273_ == 0)
{
lean_object* v_unused_4274_; 
v_unused_4274_ = lean_ctor_get(v_x_4261_, 2);
lean_dec(v_unused_4274_);
v___x_4267_ = v_x_4261_;
v_isShared_4268_ = v_isSharedCheck_4273_;
goto v_resetjp_4266_;
}
else
{
lean_inc(v_forbiddenTks_4265_);
lean_inc(v_quotDepth_4263_);
lean_inc(v_prec_4262_);
lean_dec(v_x_4261_);
v___x_4267_ = lean_box(0);
v_isShared_4268_ = v_isSharedCheck_4273_;
goto v_resetjp_4266_;
}
v_resetjp_4266_:
{
lean_object* v___x_4269_; lean_object* v___x_4271_; 
v___x_4269_ = lean_box(0);
if (v_isShared_4268_ == 0)
{
lean_ctor_set(v___x_4267_, 2, v___x_4269_);
v___x_4271_ = v___x_4267_;
goto v_reusejp_4270_;
}
else
{
lean_object* v_reuseFailAlloc_4272_; 
v_reuseFailAlloc_4272_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4272_, 0, v_prec_4262_);
lean_ctor_set(v_reuseFailAlloc_4272_, 1, v_quotDepth_4263_);
lean_ctor_set(v_reuseFailAlloc_4272_, 2, v___x_4269_);
lean_ctor_set(v_reuseFailAlloc_4272_, 3, v_forbiddenTks_4265_);
lean_ctor_set_uint8(v_reuseFailAlloc_4272_, sizeof(void*)*4, v_suppressInsideQuot_4264_);
v___x_4271_ = v_reuseFailAlloc_4272_;
goto v_reusejp_4270_;
}
v_reusejp_4270_:
{
return v___x_4271_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutPosition(lean_object* v_p_4276_){
_start:
{
lean_object* v___f_4277_; lean_object* v___x_4278_; 
v___f_4277_ = ((lean_object*)(l_Lean_Parser_withoutPosition___closed__0));
v___x_4278_ = l_Lean_Parser_adaptCacheableContext(v___f_4277_, v_p_4276_);
return v___x_4278_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1(){
_start:
{
lean_object* v___x_4286_; lean_object* v___x_4287_; 
v___x_4286_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__1));
v___x_4287_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_4286_, v___x_4287_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___boxed(lean_object* v_a_4290_){
_start:
{
lean_object* v_res_4291_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1();
v_res_4291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4291_, 0, _res.v0);
}
return v_res_4291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbidden___lam__0(lean_object* v_tk_4292_, lean_object* v_c_4293_){
_start:
{
lean_object* v_prec_4294_; lean_object* v_quotDepth_4295_; uint8_t v_suppressInsideQuot_4296_; lean_object* v_savedPos_x3f_4297_; lean_object* v_forbiddenTks_4298_; uint8_t v___x_4299_; 
v_prec_4294_ = lean_ctor_get(v_c_4293_, 0);
v_quotDepth_4295_ = lean_ctor_get(v_c_4293_, 1);
v_suppressInsideQuot_4296_ = lean_ctor_get_uint8(v_c_4293_, sizeof(void*)*4);
v_savedPos_x3f_4297_ = lean_ctor_get(v_c_4293_, 2);
v_forbiddenTks_4298_ = lean_ctor_get(v_c_4293_, 3);
v___x_4299_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_forbiddenTks_4298_, v_tk_4292_);
if (v___x_4299_ == 0)
{
lean_object* v___x_4301_; uint8_t v_isShared_4302_; uint8_t v_isSharedCheck_4307_; 
lean_inc_ref(v_forbiddenTks_4298_);
lean_inc(v_savedPos_x3f_4297_);
lean_inc(v_quotDepth_4295_);
lean_inc(v_prec_4294_);
v_isSharedCheck_4307_ = !lean_is_exclusive(v_c_4293_);
if (v_isSharedCheck_4307_ == 0)
{
lean_object* v_unused_4308_; lean_object* v_unused_4309_; lean_object* v_unused_4310_; lean_object* v_unused_4311_; 
v_unused_4308_ = lean_ctor_get(v_c_4293_, 3);
lean_dec(v_unused_4308_);
v_unused_4309_ = lean_ctor_get(v_c_4293_, 2);
lean_dec(v_unused_4309_);
v_unused_4310_ = lean_ctor_get(v_c_4293_, 1);
lean_dec(v_unused_4310_);
v_unused_4311_ = lean_ctor_get(v_c_4293_, 0);
lean_dec(v_unused_4311_);
v___x_4301_ = v_c_4293_;
v_isShared_4302_ = v_isSharedCheck_4307_;
goto v_resetjp_4300_;
}
else
{
lean_dec(v_c_4293_);
v___x_4301_ = lean_box(0);
v_isShared_4302_ = v_isSharedCheck_4307_;
goto v_resetjp_4300_;
}
v_resetjp_4300_:
{
lean_object* v___x_4303_; lean_object* v___x_4305_; 
v___x_4303_ = lean_array_push(v_forbiddenTks_4298_, v_tk_4292_);
if (v_isShared_4302_ == 0)
{
lean_ctor_set(v___x_4301_, 3, v___x_4303_);
v___x_4305_ = v___x_4301_;
goto v_reusejp_4304_;
}
else
{
lean_object* v_reuseFailAlloc_4306_; 
v_reuseFailAlloc_4306_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4306_, 0, v_prec_4294_);
lean_ctor_set(v_reuseFailAlloc_4306_, 1, v_quotDepth_4295_);
lean_ctor_set(v_reuseFailAlloc_4306_, 2, v_savedPos_x3f_4297_);
lean_ctor_set(v_reuseFailAlloc_4306_, 3, v___x_4303_);
lean_ctor_set_uint8(v_reuseFailAlloc_4306_, sizeof(void*)*4, v_suppressInsideQuot_4296_);
v___x_4305_ = v_reuseFailAlloc_4306_;
goto v_reusejp_4304_;
}
v_reusejp_4304_:
{
return v___x_4305_;
}
}
}
else
{
lean_dec_ref(v_tk_4292_);
return v_c_4293_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbidden(lean_object* v_tk_4312_, lean_object* v_p_4313_){
_start:
{
lean_object* v___f_4314_; lean_object* v___x_4315_; 
v___f_4314_ = lean_alloc_closure((void*)(l_Lean_Parser_withForbidden___lam__0), 2, 1);
lean_closure_set(v___f_4314_, 0, v_tk_4312_);
v___x_4315_ = l_Lean_Parser_adaptCacheableContext(v___f_4314_, v_p_4313_);
return v___x_4315_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1(){
_start:
{
lean_object* v___x_4323_; lean_object* v___x_4324_; 
v___x_4323_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__1));
v___x_4324_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_4323_, v___x_4324_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___boxed(lean_object* v_a_4327_){
_start:
{
lean_object* v_res_4328_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1();
v_res_4328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4328_, 0, _res.v0);
}
return v_res_4328_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0(lean_object* v_a_4329_, lean_object* v_as_4330_, size_t v_i_4331_, size_t v_stop_4332_){
_start:
{
uint8_t v___x_4333_; 
v___x_4333_ = lean_usize_dec_eq(v_i_4331_, v_stop_4332_);
if (v___x_4333_ == 0)
{
lean_object* v___x_4334_; uint8_t v___x_4335_; 
v___x_4334_ = lean_array_uget_borrowed(v_as_4330_, v_i_4331_);
v___x_4335_ = lean_string_dec_eq(v___x_4334_, v_a_4329_);
if (v___x_4335_ == 0)
{
size_t v___x_4336_; size_t v___x_4337_; 
v___x_4336_ = ((size_t)1ULL);
v___x_4337_ = lean_usize_add(v_i_4331_, v___x_4336_);
v_i_4331_ = v___x_4337_;
goto _start;
}
else
{
return v___x_4335_;
}
}
else
{
uint8_t v___x_4339_; 
v___x_4339_ = 0;
return v___x_4339_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0___boxed(lean_object* v_a_4340_, lean_object* v_as_4341_, lean_object* v_i_4342_, lean_object* v_stop_4343_){
_start:
{
size_t v_i_boxed_4344_; size_t v_stop_boxed_4345_; uint8_t v_res_4346_; lean_object* v_r_4347_; 
v_i_boxed_4344_ = lean_unbox_usize(v_i_4342_);
lean_dec(v_i_4342_);
v_stop_boxed_4345_ = lean_unbox_usize(v_stop_4343_);
lean_dec(v_stop_4343_);
v_res_4346_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0(v_a_4340_, v_as_4341_, v_i_boxed_4344_, v_stop_boxed_4345_);
lean_dec_ref(v_as_4341_);
lean_dec_ref(v_a_4340_);
v_r_4347_ = lean_box(v_res_4346_);
return v_r_4347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1(lean_object* v_size_4348_, lean_object* v_as_4349_, size_t v_sz_4350_, size_t v_i_4351_, lean_object* v_b_4352_){
_start:
{
lean_object* v_a_4354_; uint8_t v___x_4358_; 
v___x_4358_ = lean_usize_dec_lt(v_i_4351_, v_sz_4350_);
if (v___x_4358_ == 0)
{
lean_dec(v_size_4348_);
return v_b_4352_;
}
else
{
lean_object* v_a_4359_; lean_object* v___x_4362_; lean_object* v___y_4364_; uint8_t v___x_4369_; 
v_a_4359_ = lean_array_uget_borrowed(v_as_4349_, v_i_4351_);
v___x_4362_ = lean_unsigned_to_nat(0u);
v___x_4369_ = lean_nat_dec_lt(v___x_4362_, v_size_4348_);
if (v___x_4369_ == 0)
{
goto v___jp_4360_;
}
else
{
lean_object* v___x_4370_; uint8_t v___x_4371_; 
v___x_4370_ = lean_array_get_size(v_b_4352_);
v___x_4371_ = lean_nat_dec_le(v_size_4348_, v___x_4370_);
if (v___x_4371_ == 0)
{
v___y_4364_ = v___x_4370_;
goto v___jp_4363_;
}
else
{
lean_inc(v_size_4348_);
v___y_4364_ = v_size_4348_;
goto v___jp_4363_;
}
}
v___jp_4360_:
{
lean_object* v___x_4361_; 
lean_inc(v_a_4359_);
v___x_4361_ = lean_array_push(v_b_4352_, v_a_4359_);
v_a_4354_ = v___x_4361_;
goto v___jp_4353_;
}
v___jp_4363_:
{
uint8_t v___x_4365_; 
v___x_4365_ = lean_nat_dec_lt(v___x_4362_, v___y_4364_);
if (v___x_4365_ == 0)
{
lean_dec(v___y_4364_);
goto v___jp_4360_;
}
else
{
size_t v___x_4366_; size_t v___x_4367_; uint8_t v___x_4368_; 
v___x_4366_ = ((size_t)0ULL);
v___x_4367_ = lean_usize_of_nat(v___y_4364_);
lean_dec(v___y_4364_);
v___x_4368_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0(v_a_4359_, v_b_4352_, v___x_4366_, v___x_4367_);
if (v___x_4368_ == 0)
{
goto v___jp_4360_;
}
else
{
v_a_4354_ = v_b_4352_;
goto v___jp_4353_;
}
}
}
}
v___jp_4353_:
{
size_t v___x_4355_; size_t v___x_4356_; 
v___x_4355_ = ((size_t)1ULL);
v___x_4356_ = lean_usize_add(v_i_4351_, v___x_4355_);
v_i_4351_ = v___x_4356_;
v_b_4352_ = v_a_4354_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1___boxed(lean_object* v_size_4372_, lean_object* v_as_4373_, lean_object* v_sz_4374_, lean_object* v_i_4375_, lean_object* v_b_4376_){
_start:
{
size_t v_sz_boxed_4377_; size_t v_i_boxed_4378_; lean_object* v_res_4379_; 
v_sz_boxed_4377_ = lean_unbox_usize(v_sz_4374_);
lean_dec(v_sz_4374_);
v_i_boxed_4378_ = lean_unbox_usize(v_i_4375_);
lean_dec(v_i_4375_);
v_res_4379_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1(v_size_4372_, v_as_4373_, v_sz_boxed_4377_, v_i_boxed_4378_, v_b_4376_);
lean_dec_ref(v_as_4373_);
return v_res_4379_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks(lean_object* v_init_4380_, lean_object* v_tks_4381_){
_start:
{
lean_object* v_size_4382_; size_t v_sz_4383_; size_t v___x_4384_; lean_object* v___x_4385_; 
v_size_4382_ = lean_array_get_size(v_init_4380_);
v_sz_4383_ = lean_array_size(v_tks_4381_);
v___x_4384_ = ((size_t)0ULL);
v___x_4385_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1(v_size_4382_, v_tks_4381_, v_sz_4383_, v___x_4384_, v_init_4380_);
return v___x_4385_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks___boxed(lean_object* v_init_4386_, lean_object* v_tks_4387_){
_start:
{
lean_object* v_res_4388_; 
v_res_4388_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks(v_init_4386_, v_tks_4387_);
lean_dec_ref(v_tks_4387_);
return v_res_4388_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__8(void){
_start:
{
lean_object* v___x_4410_; lean_object* v___x_4411_; 
v___x_4410_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__6));
v___x_4411_ = l_Lean_mkAtom(v___x_4410_);
return v___x_4411_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__9(void){
_start:
{
lean_object* v___x_4412_; lean_object* v___x_4413_; lean_object* v___x_4414_; 
v___x_4412_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__8, &l_Lean_Parser_withForbiddens___auto__1___closed__8_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__8);
v___x_4413_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4414_ = lean_array_push(v___x_4413_, v___x_4412_);
return v___x_4414_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__13(void){
_start:
{
lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; 
v___x_4425_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__12));
v___x_4426_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4427_ = lean_array_push(v___x_4426_, v___x_4425_);
return v___x_4427_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__14(void){
_start:
{
lean_object* v___x_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; 
v___x_4428_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__13, &l_Lean_Parser_withForbiddens___auto__1___closed__13_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__13);
v___x_4429_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__11));
v___x_4430_ = lean_box(2);
v___x_4431_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4431_, 0, v___x_4430_);
lean_ctor_set(v___x_4431_, 1, v___x_4429_);
lean_ctor_set(v___x_4431_, 2, v___x_4428_);
return v___x_4431_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__15(void){
_start:
{
lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; 
v___x_4432_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__14, &l_Lean_Parser_withForbiddens___auto__1___closed__14_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__14);
v___x_4433_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__9, &l_Lean_Parser_withForbiddens___auto__1___closed__9_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__9);
v___x_4434_ = lean_array_push(v___x_4433_, v___x_4432_);
return v___x_4434_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__16(void){
_start:
{
lean_object* v___x_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; 
v___x_4435_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__15, &l_Lean_Parser_withForbiddens___auto__1___closed__15_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__15);
v___x_4436_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__7));
v___x_4437_ = lean_box(2);
v___x_4438_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4438_, 0, v___x_4437_);
lean_ctor_set(v___x_4438_, 1, v___x_4436_);
lean_ctor_set(v___x_4438_, 2, v___x_4435_);
return v___x_4438_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__17(void){
_start:
{
lean_object* v___x_4439_; lean_object* v___x_4440_; lean_object* v___x_4441_; 
v___x_4439_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__16, &l_Lean_Parser_withForbiddens___auto__1___closed__16_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__16);
v___x_4440_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4441_ = lean_array_push(v___x_4440_, v___x_4439_);
return v___x_4441_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__18(void){
_start:
{
lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; 
v___x_4442_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__17, &l_Lean_Parser_withForbiddens___auto__1___closed__17_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__17);
v___x_4443_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_4444_ = lean_box(2);
v___x_4445_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4445_, 0, v___x_4444_);
lean_ctor_set(v___x_4445_, 1, v___x_4443_);
lean_ctor_set(v___x_4445_, 2, v___x_4442_);
return v___x_4445_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__19(void){
_start:
{
lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; 
v___x_4446_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__18, &l_Lean_Parser_withForbiddens___auto__1___closed__18_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__18);
v___x_4447_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4448_ = lean_array_push(v___x_4447_, v___x_4446_);
return v___x_4448_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__20(void){
_start:
{
lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; lean_object* v___x_4452_; 
v___x_4449_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__19, &l_Lean_Parser_withForbiddens___auto__1___closed__19_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__19);
v___x_4450_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__5));
v___x_4451_ = lean_box(2);
v___x_4452_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4452_, 0, v___x_4451_);
lean_ctor_set(v___x_4452_, 1, v___x_4450_);
lean_ctor_set(v___x_4452_, 2, v___x_4449_);
return v___x_4452_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__21(void){
_start:
{
lean_object* v___x_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; 
v___x_4453_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__20, &l_Lean_Parser_withForbiddens___auto__1___closed__20_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__20);
v___x_4454_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4455_ = lean_array_push(v___x_4454_, v___x_4453_);
return v___x_4455_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__22(void){
_start:
{
lean_object* v___x_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; 
v___x_4456_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__21, &l_Lean_Parser_withForbiddens___auto__1___closed__21_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__21);
v___x_4457_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__2));
v___x_4458_ = lean_box(2);
v___x_4459_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4459_, 0, v___x_4458_);
lean_ctor_set(v___x_4459_, 1, v___x_4457_);
lean_ctor_set(v___x_4459_, 2, v___x_4456_);
return v___x_4459_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1(void){
_start:
{
lean_object* v___x_4460_; 
v___x_4460_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__22, &l_Lean_Parser_withForbiddens___auto__1___closed__22_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__22);
return v___x_4460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens___redArg___lam__0(lean_object* v_tks_4461_, lean_object* v_c_4462_){
_start:
{
lean_object* v_prec_4463_; lean_object* v_quotDepth_4464_; uint8_t v_suppressInsideQuot_4465_; lean_object* v_savedPos_x3f_4466_; lean_object* v_forbiddenTks_4467_; lean_object* v___x_4469_; uint8_t v_isShared_4470_; uint8_t v_isSharedCheck_4481_; 
v_prec_4463_ = lean_ctor_get(v_c_4462_, 0);
v_quotDepth_4464_ = lean_ctor_get(v_c_4462_, 1);
v_suppressInsideQuot_4465_ = lean_ctor_get_uint8(v_c_4462_, sizeof(void*)*4);
v_savedPos_x3f_4466_ = lean_ctor_get(v_c_4462_, 2);
v_forbiddenTks_4467_ = lean_ctor_get(v_c_4462_, 3);
v_isSharedCheck_4481_ = !lean_is_exclusive(v_c_4462_);
if (v_isSharedCheck_4481_ == 0)
{
v___x_4469_ = v_c_4462_;
v_isShared_4470_ = v_isSharedCheck_4481_;
goto v_resetjp_4468_;
}
else
{
lean_inc(v_forbiddenTks_4467_);
lean_inc(v_savedPos_x3f_4466_);
lean_inc(v_quotDepth_4464_);
lean_inc(v_prec_4463_);
lean_dec(v_c_4462_);
v___x_4469_ = lean_box(0);
v_isShared_4470_ = v_isSharedCheck_4481_;
goto v_resetjp_4468_;
}
v_resetjp_4468_:
{
lean_object* v___x_4471_; lean_object* v___x_4472_; uint8_t v___x_4473_; 
v___x_4471_ = lean_array_get_size(v_forbiddenTks_4467_);
v___x_4472_ = lean_unsigned_to_nat(0u);
v___x_4473_ = lean_nat_dec_eq(v___x_4471_, v___x_4472_);
if (v___x_4473_ == 0)
{
lean_object* v___x_4474_; lean_object* v___x_4476_; 
v___x_4474_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks(v_forbiddenTks_4467_, v_tks_4461_);
lean_dec_ref(v_tks_4461_);
if (v_isShared_4470_ == 0)
{
lean_ctor_set(v___x_4469_, 3, v___x_4474_);
v___x_4476_ = v___x_4469_;
goto v_reusejp_4475_;
}
else
{
lean_object* v_reuseFailAlloc_4477_; 
v_reuseFailAlloc_4477_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4477_, 0, v_prec_4463_);
lean_ctor_set(v_reuseFailAlloc_4477_, 1, v_quotDepth_4464_);
lean_ctor_set(v_reuseFailAlloc_4477_, 2, v_savedPos_x3f_4466_);
lean_ctor_set(v_reuseFailAlloc_4477_, 3, v___x_4474_);
lean_ctor_set_uint8(v_reuseFailAlloc_4477_, sizeof(void*)*4, v_suppressInsideQuot_4465_);
v___x_4476_ = v_reuseFailAlloc_4477_;
goto v_reusejp_4475_;
}
v_reusejp_4475_:
{
return v___x_4476_;
}
}
else
{
lean_object* v___x_4479_; 
lean_dec_ref(v_forbiddenTks_4467_);
if (v_isShared_4470_ == 0)
{
lean_ctor_set(v___x_4469_, 3, v_tks_4461_);
v___x_4479_ = v___x_4469_;
goto v_reusejp_4478_;
}
else
{
lean_object* v_reuseFailAlloc_4480_; 
v_reuseFailAlloc_4480_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4480_, 0, v_prec_4463_);
lean_ctor_set(v_reuseFailAlloc_4480_, 1, v_quotDepth_4464_);
lean_ctor_set(v_reuseFailAlloc_4480_, 2, v_savedPos_x3f_4466_);
lean_ctor_set(v_reuseFailAlloc_4480_, 3, v_tks_4461_);
lean_ctor_set_uint8(v_reuseFailAlloc_4480_, sizeof(void*)*4, v_suppressInsideQuot_4465_);
v___x_4479_ = v_reuseFailAlloc_4480_;
goto v_reusejp_4478_;
}
v_reusejp_4478_:
{
return v___x_4479_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens___redArg(lean_object* v_tks_4482_, lean_object* v_p_4483_){
_start:
{
lean_object* v___f_4484_; lean_object* v___x_4485_; 
v___f_4484_ = lean_alloc_closure((void*)(l_Lean_Parser_withForbiddens___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4484_, 0, v_tks_4482_);
v___x_4485_ = l_Lean_Parser_adaptCacheableContext(v___f_4484_, v_p_4483_);
return v___x_4485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens(lean_object* v_tks_4486_, lean_object* v_p_4487_, lean_object* v___h_4488_){
_start:
{
lean_object* v___x_4489_; 
v___x_4489_ = l_Lean_Parser_withForbiddens___redArg(v_tks_4486_, v_p_4487_);
return v___x_4489_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1(){
_start:
{
lean_object* v___x_4497_; lean_object* v___x_4498_; 
v___x_4497_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__1));
v___x_4498_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_4497_, v___x_4498_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___boxed(lean_object* v_a_4501_){
_start:
{
lean_object* v_res_4502_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1();
v_res_4502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4502_, 0, _res.v0);
}
return v_res_4502_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutForbidden___lam__0(lean_object* v_x_4505_){
_start:
{
lean_object* v_prec_4506_; lean_object* v_quotDepth_4507_; uint8_t v_suppressInsideQuot_4508_; lean_object* v_savedPos_x3f_4509_; lean_object* v___x_4511_; uint8_t v_isShared_4512_; uint8_t v_isSharedCheck_4517_; 
v_prec_4506_ = lean_ctor_get(v_x_4505_, 0);
v_quotDepth_4507_ = lean_ctor_get(v_x_4505_, 1);
v_suppressInsideQuot_4508_ = lean_ctor_get_uint8(v_x_4505_, sizeof(void*)*4);
v_savedPos_x3f_4509_ = lean_ctor_get(v_x_4505_, 2);
v_isSharedCheck_4517_ = !lean_is_exclusive(v_x_4505_);
if (v_isSharedCheck_4517_ == 0)
{
lean_object* v_unused_4518_; 
v_unused_4518_ = lean_ctor_get(v_x_4505_, 3);
lean_dec(v_unused_4518_);
v___x_4511_ = v_x_4505_;
v_isShared_4512_ = v_isSharedCheck_4517_;
goto v_resetjp_4510_;
}
else
{
lean_inc(v_savedPos_x3f_4509_);
lean_inc(v_quotDepth_4507_);
lean_inc(v_prec_4506_);
lean_dec(v_x_4505_);
v___x_4511_ = lean_box(0);
v_isShared_4512_ = v_isSharedCheck_4517_;
goto v_resetjp_4510_;
}
v_resetjp_4510_:
{
lean_object* v___x_4513_; lean_object* v___x_4515_; 
v___x_4513_ = ((lean_object*)(l_Lean_Parser_withoutForbidden___lam__0___closed__0));
if (v_isShared_4512_ == 0)
{
lean_ctor_set(v___x_4511_, 3, v___x_4513_);
v___x_4515_ = v___x_4511_;
goto v_reusejp_4514_;
}
else
{
lean_object* v_reuseFailAlloc_4516_; 
v_reuseFailAlloc_4516_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4516_, 0, v_prec_4506_);
lean_ctor_set(v_reuseFailAlloc_4516_, 1, v_quotDepth_4507_);
lean_ctor_set(v_reuseFailAlloc_4516_, 2, v_savedPos_x3f_4509_);
lean_ctor_set(v_reuseFailAlloc_4516_, 3, v___x_4513_);
lean_ctor_set_uint8(v_reuseFailAlloc_4516_, sizeof(void*)*4, v_suppressInsideQuot_4508_);
v___x_4515_ = v_reuseFailAlloc_4516_;
goto v_reusejp_4514_;
}
v_reusejp_4514_:
{
return v___x_4515_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutForbidden(lean_object* v_p_4520_){
_start:
{
lean_object* v___f_4521_; lean_object* v___x_4522_; 
v___f_4521_ = ((lean_object*)(l_Lean_Parser_withoutForbidden___closed__0));
v___x_4522_ = l_Lean_Parser_adaptCacheableContext(v___f_4521_, v_p_4520_);
return v___x_4522_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1(){
_start:
{
lean_object* v___x_4530_; lean_object* v___x_4531_; 
v___x_4530_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__1));
v___x_4531_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_4530_, v___x_4531_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___boxed(lean_object* v_a_4534_){
_start:
{
lean_object* v_res_4535_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1();
v_res_4535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4535_, 0, _res.v0);
}
return v_res_4535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_eoiFn(lean_object* v_c_4537_, lean_object* v_s_4538_){
_start:
{
lean_object* v_pos_4539_; lean_object* v_toInputContext_4540_; uint8_t v___x_4541_; 
v_pos_4539_ = lean_ctor_get(v_s_4538_, 2);
v_toInputContext_4540_ = lean_ctor_get(v_c_4537_, 0);
v___x_4541_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_4540_, v_pos_4539_);
if (v___x_4541_ == 0)
{
lean_object* v___x_4542_; lean_object* v___x_4543_; 
v___x_4542_ = ((lean_object*)(l_Lean_Parser_eoiFn___closed__0));
v___x_4543_ = l_Lean_Parser_ParserState_mkError(v_s_4538_, v___x_4542_);
return v___x_4543_;
}
else
{
return v_s_4538_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_eoiFn___boxed(lean_object* v_c_4544_, lean_object* v_s_4545_){
_start:
{
lean_object* v_res_4546_; 
v_res_4546_ = l_Lean_Parser_eoiFn(v_c_4544_, v_s_4545_);
lean_dec_ref(v_c_4544_);
return v_res_4546_;
}
}
static lean_object* _init_l_Lean_Parser_eoi___closed__0(void){
_start:
{
lean_object* v___x_4547_; lean_object* v___x_4548_; lean_object* v___x_4549_; 
v___x_4547_ = lean_alloc_closure((void*)(l_Lean_Parser_eoiFn___boxed), 2, 0);
v___x_4548_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4549_, 0, v___x_4548_);
lean_ctor_set(v___x_4549_, 1, v___x_4547_);
return v___x_4549_;
}
}
static lean_object* _init_l_Lean_Parser_eoi(void){
_start:
{
lean_object* v___x_4550_; 
v___x_4550_ = lean_obj_once(&l_Lean_Parser_eoi___closed__0, &l_Lean_Parser_eoi___closed__0_once, _init_l_Lean_Parser_eoi___closed__0);
return v___x_4550_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(lean_object* v_k_4551_, lean_object* v_v_4552_, lean_object* v_t_4553_){
_start:
{
if (!lean_is_scalar(v_t_4553_))
{
lean_object* v_size_4554_; lean_object* v_k_4555_; lean_object* v_v_4556_; lean_object* v_l_4557_; lean_object* v_r_4558_; lean_object* v___x_4560_; uint8_t v_isShared_4561_; uint8_t v_isSharedCheck_4820_; 
v_size_4554_ = lean_ctor_get(v_t_4553_, 0);
v_k_4555_ = lean_ctor_get(v_t_4553_, 1);
v_v_4556_ = lean_ctor_get(v_t_4553_, 2);
v_l_4557_ = lean_ctor_get(v_t_4553_, 3);
v_r_4558_ = lean_ctor_get(v_t_4553_, 4);
v_isSharedCheck_4820_ = !lean_is_exclusive(v_t_4553_);
if (v_isSharedCheck_4820_ == 0)
{
v___x_4560_ = v_t_4553_;
v_isShared_4561_ = v_isSharedCheck_4820_;
goto v_resetjp_4559_;
}
else
{
lean_inc(v_r_4558_);
lean_inc(v_l_4557_);
lean_inc(v_v_4556_);
lean_inc(v_k_4555_);
lean_inc(v_size_4554_);
lean_dec(v_t_4553_);
v___x_4560_ = lean_box(0);
v_isShared_4561_ = v_isSharedCheck_4820_;
goto v_resetjp_4559_;
}
v_resetjp_4559_:
{
uint8_t v___x_4562_; 
v___x_4562_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4551_, v_k_4555_);
switch(v___x_4562_)
{
case 0:
{
lean_object* v_impl_4563_; lean_object* v___x_4564_; 
lean_dec(v_size_4554_);
v_impl_4563_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4551_, v_v_4552_, v_l_4557_);
v___x_4564_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_4558_))
{
lean_object* v_size_4565_; lean_object* v_size_4566_; lean_object* v_k_4567_; lean_object* v_v_4568_; lean_object* v_l_4569_; lean_object* v_r_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; uint8_t v___x_4573_; 
v_size_4565_ = lean_ctor_get(v_r_4558_, 0);
v_size_4566_ = lean_ctor_get(v_impl_4563_, 0);
v_k_4567_ = lean_ctor_get(v_impl_4563_, 1);
v_v_4568_ = lean_ctor_get(v_impl_4563_, 2);
v_l_4569_ = lean_ctor_get(v_impl_4563_, 3);
v_r_4570_ = lean_ctor_get(v_impl_4563_, 4);
lean_inc(v_r_4570_);
v___x_4571_ = lean_unsigned_to_nat(3u);
v___x_4572_ = lean_nat_mul(v___x_4571_, v_size_4565_);
v___x_4573_ = lean_nat_dec_lt(v___x_4572_, v_size_4566_);
lean_dec(v___x_4572_);
if (v___x_4573_ == 0)
{
lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4577_; 
lean_dec(v_r_4570_);
v___x_4574_ = lean_nat_add(v___x_4564_, v_size_4566_);
v___x_4575_ = lean_nat_add(v___x_4574_, v_size_4565_);
lean_dec(v___x_4574_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 3, v_impl_4563_);
lean_ctor_set(v___x_4560_, 0, v___x_4575_);
v___x_4577_ = v___x_4560_;
goto v_reusejp_4576_;
}
else
{
lean_object* v_reuseFailAlloc_4578_; 
v_reuseFailAlloc_4578_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4578_, 0, v___x_4575_);
lean_ctor_set(v_reuseFailAlloc_4578_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4578_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4578_, 3, v_impl_4563_);
lean_ctor_set(v_reuseFailAlloc_4578_, 4, v_r_4558_);
v___x_4577_ = v_reuseFailAlloc_4578_;
goto v_reusejp_4576_;
}
v_reusejp_4576_:
{
return v___x_4577_;
}
}
else
{
lean_object* v___x_4580_; uint8_t v_isShared_4581_; uint8_t v_isSharedCheck_4635_; 
lean_inc(v_l_4569_);
lean_inc(v_v_4568_);
lean_inc(v_k_4567_);
lean_inc(v_size_4566_);
v_isSharedCheck_4635_ = !lean_is_exclusive(v_impl_4563_);
if (v_isSharedCheck_4635_ == 0)
{
lean_object* v_unused_4636_; lean_object* v_unused_4637_; lean_object* v_unused_4638_; lean_object* v_unused_4639_; lean_object* v_unused_4640_; 
v_unused_4636_ = lean_ctor_get(v_impl_4563_, 4);
lean_dec(v_unused_4636_);
v_unused_4637_ = lean_ctor_get(v_impl_4563_, 3);
lean_dec(v_unused_4637_);
v_unused_4638_ = lean_ctor_get(v_impl_4563_, 2);
lean_dec(v_unused_4638_);
v_unused_4639_ = lean_ctor_get(v_impl_4563_, 1);
lean_dec(v_unused_4639_);
v_unused_4640_ = lean_ctor_get(v_impl_4563_, 0);
lean_dec(v_unused_4640_);
v___x_4580_ = v_impl_4563_;
v_isShared_4581_ = v_isSharedCheck_4635_;
goto v_resetjp_4579_;
}
else
{
lean_dec(v_impl_4563_);
v___x_4580_ = lean_box(0);
v_isShared_4581_ = v_isSharedCheck_4635_;
goto v_resetjp_4579_;
}
v_resetjp_4579_:
{
lean_object* v_size_4582_; lean_object* v_size_4583_; lean_object* v_k_4584_; lean_object* v_v_4585_; lean_object* v_l_4586_; lean_object* v_r_4587_; lean_object* v___x_4588_; lean_object* v___x_4589_; uint8_t v___x_4590_; 
v_size_4582_ = lean_ctor_get(v_l_4569_, 0);
v_size_4583_ = lean_ctor_get(v_r_4570_, 0);
v_k_4584_ = lean_ctor_get(v_r_4570_, 1);
v_v_4585_ = lean_ctor_get(v_r_4570_, 2);
v_l_4586_ = lean_ctor_get(v_r_4570_, 3);
v_r_4587_ = lean_ctor_get(v_r_4570_, 4);
v___x_4588_ = lean_unsigned_to_nat(2u);
v___x_4589_ = lean_nat_mul(v___x_4588_, v_size_4582_);
v___x_4590_ = lean_nat_dec_lt(v_size_4583_, v___x_4589_);
lean_dec(v___x_4589_);
if (v___x_4590_ == 0)
{
lean_object* v___x_4592_; uint8_t v_isShared_4593_; uint8_t v_isSharedCheck_4619_; 
lean_inc(v_r_4587_);
lean_inc(v_l_4586_);
lean_inc(v_v_4585_);
lean_inc(v_k_4584_);
v_isSharedCheck_4619_ = !lean_is_exclusive(v_r_4570_);
if (v_isSharedCheck_4619_ == 0)
{
lean_object* v_unused_4620_; lean_object* v_unused_4621_; lean_object* v_unused_4622_; lean_object* v_unused_4623_; lean_object* v_unused_4624_; 
v_unused_4620_ = lean_ctor_get(v_r_4570_, 4);
lean_dec(v_unused_4620_);
v_unused_4621_ = lean_ctor_get(v_r_4570_, 3);
lean_dec(v_unused_4621_);
v_unused_4622_ = lean_ctor_get(v_r_4570_, 2);
lean_dec(v_unused_4622_);
v_unused_4623_ = lean_ctor_get(v_r_4570_, 1);
lean_dec(v_unused_4623_);
v_unused_4624_ = lean_ctor_get(v_r_4570_, 0);
lean_dec(v_unused_4624_);
v___x_4592_ = v_r_4570_;
v_isShared_4593_ = v_isSharedCheck_4619_;
goto v_resetjp_4591_;
}
else
{
lean_dec(v_r_4570_);
v___x_4592_ = lean_box(0);
v_isShared_4593_ = v_isSharedCheck_4619_;
goto v_resetjp_4591_;
}
v_resetjp_4591_:
{
lean_object* v___x_4594_; lean_object* v___x_4595_; lean_object* v___y_4597_; lean_object* v___y_4598_; lean_object* v___y_4599_; lean_object* v___x_4607_; lean_object* v___y_4609_; 
v___x_4594_ = lean_nat_add(v___x_4564_, v_size_4566_);
lean_dec(v_size_4566_);
v___x_4595_ = lean_nat_add(v___x_4594_, v_size_4565_);
lean_dec(v___x_4594_);
v___x_4607_ = lean_nat_add(v___x_4564_, v_size_4582_);
if (!lean_is_scalar(v_l_4586_))
{
lean_object* v_size_4617_; 
v_size_4617_ = lean_ctor_get(v_l_4586_, 0);
lean_inc(v_size_4617_);
v___y_4609_ = v_size_4617_;
goto v___jp_4608_;
}
else
{
lean_object* v___x_4618_; 
v___x_4618_ = lean_unsigned_to_nat(0u);
v___y_4609_ = v___x_4618_;
goto v___jp_4608_;
}
v___jp_4596_:
{
lean_object* v___x_4600_; lean_object* v___x_4602_; 
v___x_4600_ = lean_nat_add(v___y_4597_, v___y_4599_);
lean_dec(v___y_4599_);
lean_dec(v___y_4597_);
if (v_isShared_4593_ == 0)
{
lean_ctor_set(v___x_4592_, 4, v_r_4558_);
lean_ctor_set(v___x_4592_, 3, v_r_4587_);
lean_ctor_set(v___x_4592_, 2, v_v_4556_);
lean_ctor_set(v___x_4592_, 1, v_k_4555_);
lean_ctor_set(v___x_4592_, 0, v___x_4600_);
v___x_4602_ = v___x_4592_;
goto v_reusejp_4601_;
}
else
{
lean_object* v_reuseFailAlloc_4606_; 
v_reuseFailAlloc_4606_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4606_, 0, v___x_4600_);
lean_ctor_set(v_reuseFailAlloc_4606_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4606_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4606_, 3, v_r_4587_);
lean_ctor_set(v_reuseFailAlloc_4606_, 4, v_r_4558_);
v___x_4602_ = v_reuseFailAlloc_4606_;
goto v_reusejp_4601_;
}
v_reusejp_4601_:
{
lean_object* v___x_4604_; 
if (v_isShared_4581_ == 0)
{
lean_ctor_set(v___x_4580_, 4, v___x_4602_);
lean_ctor_set(v___x_4580_, 3, v___y_4598_);
lean_ctor_set(v___x_4580_, 2, v_v_4585_);
lean_ctor_set(v___x_4580_, 1, v_k_4584_);
lean_ctor_set(v___x_4580_, 0, v___x_4595_);
v___x_4604_ = v___x_4580_;
goto v_reusejp_4603_;
}
else
{
lean_object* v_reuseFailAlloc_4605_; 
v_reuseFailAlloc_4605_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4605_, 0, v___x_4595_);
lean_ctor_set(v_reuseFailAlloc_4605_, 1, v_k_4584_);
lean_ctor_set(v_reuseFailAlloc_4605_, 2, v_v_4585_);
lean_ctor_set(v_reuseFailAlloc_4605_, 3, v___y_4598_);
lean_ctor_set(v_reuseFailAlloc_4605_, 4, v___x_4602_);
v___x_4604_ = v_reuseFailAlloc_4605_;
goto v_reusejp_4603_;
}
v_reusejp_4603_:
{
return v___x_4604_;
}
}
}
v___jp_4608_:
{
lean_object* v___x_4610_; lean_object* v___x_4612_; 
v___x_4610_ = lean_nat_add(v___x_4607_, v___y_4609_);
lean_dec(v___y_4609_);
lean_dec(v___x_4607_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v_l_4586_);
lean_ctor_set(v___x_4560_, 3, v_l_4569_);
lean_ctor_set(v___x_4560_, 2, v_v_4568_);
lean_ctor_set(v___x_4560_, 1, v_k_4567_);
lean_ctor_set(v___x_4560_, 0, v___x_4610_);
v___x_4612_ = v___x_4560_;
goto v_reusejp_4611_;
}
else
{
lean_object* v_reuseFailAlloc_4616_; 
v_reuseFailAlloc_4616_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4616_, 0, v___x_4610_);
lean_ctor_set(v_reuseFailAlloc_4616_, 1, v_k_4567_);
lean_ctor_set(v_reuseFailAlloc_4616_, 2, v_v_4568_);
lean_ctor_set(v_reuseFailAlloc_4616_, 3, v_l_4569_);
lean_ctor_set(v_reuseFailAlloc_4616_, 4, v_l_4586_);
v___x_4612_ = v_reuseFailAlloc_4616_;
goto v_reusejp_4611_;
}
v_reusejp_4611_:
{
lean_object* v___x_4613_; 
v___x_4613_ = lean_nat_add(v___x_4564_, v_size_4565_);
if (!lean_is_scalar(v_r_4587_))
{
lean_object* v_size_4614_; 
v_size_4614_ = lean_ctor_get(v_r_4587_, 0);
lean_inc(v_size_4614_);
v___y_4597_ = v___x_4613_;
v___y_4598_ = v___x_4612_;
v___y_4599_ = v_size_4614_;
goto v___jp_4596_;
}
else
{
lean_object* v___x_4615_; 
v___x_4615_ = lean_unsigned_to_nat(0u);
v___y_4597_ = v___x_4613_;
v___y_4598_ = v___x_4612_;
v___y_4599_ = v___x_4615_;
goto v___jp_4596_;
}
}
}
}
}
else
{
lean_object* v___x_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; lean_object* v___x_4628_; lean_object* v___x_4630_; 
v___x_4625_ = lean_nat_add(v___x_4564_, v_size_4566_);
lean_dec(v_size_4566_);
v___x_4626_ = lean_nat_add(v___x_4625_, v_size_4565_);
lean_dec(v___x_4625_);
v___x_4627_ = lean_nat_add(v___x_4564_, v_size_4565_);
v___x_4628_ = lean_nat_add(v___x_4627_, v_size_4583_);
lean_dec(v___x_4627_);
if (v_isShared_4581_ == 0)
{
lean_ctor_set(v___x_4580_, 4, v_r_4558_);
lean_ctor_set(v___x_4580_, 3, v_r_4570_);
lean_ctor_set(v___x_4580_, 2, v_v_4556_);
lean_ctor_set(v___x_4580_, 1, v_k_4555_);
lean_ctor_set(v___x_4580_, 0, v___x_4628_);
v___x_4630_ = v___x_4580_;
goto v_reusejp_4629_;
}
else
{
lean_object* v_reuseFailAlloc_4634_; 
v_reuseFailAlloc_4634_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4634_, 0, v___x_4628_);
lean_ctor_set(v_reuseFailAlloc_4634_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4634_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4634_, 3, v_r_4570_);
lean_ctor_set(v_reuseFailAlloc_4634_, 4, v_r_4558_);
v___x_4630_ = v_reuseFailAlloc_4634_;
goto v_reusejp_4629_;
}
v_reusejp_4629_:
{
lean_object* v___x_4632_; 
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v___x_4630_);
lean_ctor_set(v___x_4560_, 3, v_l_4569_);
lean_ctor_set(v___x_4560_, 2, v_v_4568_);
lean_ctor_set(v___x_4560_, 1, v_k_4567_);
lean_ctor_set(v___x_4560_, 0, v___x_4626_);
v___x_4632_ = v___x_4560_;
goto v_reusejp_4631_;
}
else
{
lean_object* v_reuseFailAlloc_4633_; 
v_reuseFailAlloc_4633_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4633_, 0, v___x_4626_);
lean_ctor_set(v_reuseFailAlloc_4633_, 1, v_k_4567_);
lean_ctor_set(v_reuseFailAlloc_4633_, 2, v_v_4568_);
lean_ctor_set(v_reuseFailAlloc_4633_, 3, v_l_4569_);
lean_ctor_set(v_reuseFailAlloc_4633_, 4, v___x_4630_);
v___x_4632_ = v_reuseFailAlloc_4633_;
goto v_reusejp_4631_;
}
v_reusejp_4631_:
{
return v___x_4632_;
}
}
}
}
}
}
else
{
lean_object* v_l_4641_; 
v_l_4641_ = lean_ctor_get(v_impl_4563_, 3);
if (!lean_is_scalar(v_l_4641_))
{
lean_object* v_r_4642_; lean_object* v_k_4643_; lean_object* v_v_4644_; lean_object* v___x_4646_; uint8_t v_isShared_4647_; uint8_t v_isSharedCheck_4655_; 
lean_inc_ref(v_l_4641_);
v_r_4642_ = lean_ctor_get(v_impl_4563_, 4);
v_k_4643_ = lean_ctor_get(v_impl_4563_, 1);
v_v_4644_ = lean_ctor_get(v_impl_4563_, 2);
v_isSharedCheck_4655_ = !lean_is_exclusive(v_impl_4563_);
if (v_isSharedCheck_4655_ == 0)
{
lean_object* v_unused_4656_; lean_object* v_unused_4657_; 
v_unused_4656_ = lean_ctor_get(v_impl_4563_, 3);
lean_dec(v_unused_4656_);
v_unused_4657_ = lean_ctor_get(v_impl_4563_, 0);
lean_dec(v_unused_4657_);
v___x_4646_ = v_impl_4563_;
v_isShared_4647_ = v_isSharedCheck_4655_;
goto v_resetjp_4645_;
}
else
{
lean_inc(v_r_4642_);
lean_inc(v_v_4644_);
lean_inc(v_k_4643_);
lean_dec(v_impl_4563_);
v___x_4646_ = lean_box(0);
v_isShared_4647_ = v_isSharedCheck_4655_;
goto v_resetjp_4645_;
}
v_resetjp_4645_:
{
lean_object* v___x_4648_; lean_object* v___x_4650_; 
v___x_4648_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4642_);
if (v_isShared_4647_ == 0)
{
lean_ctor_set(v___x_4646_, 3, v_r_4642_);
lean_ctor_set(v___x_4646_, 2, v_v_4556_);
lean_ctor_set(v___x_4646_, 1, v_k_4555_);
lean_ctor_set(v___x_4646_, 0, v___x_4564_);
v___x_4650_ = v___x_4646_;
goto v_reusejp_4649_;
}
else
{
lean_object* v_reuseFailAlloc_4654_; 
v_reuseFailAlloc_4654_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4654_, 0, v___x_4564_);
lean_ctor_set(v_reuseFailAlloc_4654_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4654_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4654_, 3, v_r_4642_);
lean_ctor_set(v_reuseFailAlloc_4654_, 4, v_r_4642_);
v___x_4650_ = v_reuseFailAlloc_4654_;
goto v_reusejp_4649_;
}
v_reusejp_4649_:
{
lean_object* v___x_4652_; 
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v___x_4650_);
lean_ctor_set(v___x_4560_, 3, v_l_4641_);
lean_ctor_set(v___x_4560_, 2, v_v_4644_);
lean_ctor_set(v___x_4560_, 1, v_k_4643_);
lean_ctor_set(v___x_4560_, 0, v___x_4648_);
v___x_4652_ = v___x_4560_;
goto v_reusejp_4651_;
}
else
{
lean_object* v_reuseFailAlloc_4653_; 
v_reuseFailAlloc_4653_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4653_, 0, v___x_4648_);
lean_ctor_set(v_reuseFailAlloc_4653_, 1, v_k_4643_);
lean_ctor_set(v_reuseFailAlloc_4653_, 2, v_v_4644_);
lean_ctor_set(v_reuseFailAlloc_4653_, 3, v_l_4641_);
lean_ctor_set(v_reuseFailAlloc_4653_, 4, v___x_4650_);
v___x_4652_ = v_reuseFailAlloc_4653_;
goto v_reusejp_4651_;
}
v_reusejp_4651_:
{
return v___x_4652_;
}
}
}
}
else
{
lean_object* v_r_4658_; 
v_r_4658_ = lean_ctor_get(v_impl_4563_, 4);
lean_inc(v_r_4658_);
if (!lean_is_scalar(v_r_4658_))
{
lean_object* v_k_4659_; lean_object* v_v_4660_; lean_object* v___x_4662_; uint8_t v_isShared_4663_; uint8_t v_isSharedCheck_4683_; 
lean_inc(v_l_4641_);
v_k_4659_ = lean_ctor_get(v_impl_4563_, 1);
v_v_4660_ = lean_ctor_get(v_impl_4563_, 2);
v_isSharedCheck_4683_ = !lean_is_exclusive(v_impl_4563_);
if (v_isSharedCheck_4683_ == 0)
{
lean_object* v_unused_4684_; lean_object* v_unused_4685_; lean_object* v_unused_4686_; 
v_unused_4684_ = lean_ctor_get(v_impl_4563_, 4);
lean_dec(v_unused_4684_);
v_unused_4685_ = lean_ctor_get(v_impl_4563_, 3);
lean_dec(v_unused_4685_);
v_unused_4686_ = lean_ctor_get(v_impl_4563_, 0);
lean_dec(v_unused_4686_);
v___x_4662_ = v_impl_4563_;
v_isShared_4663_ = v_isSharedCheck_4683_;
goto v_resetjp_4661_;
}
else
{
lean_inc(v_v_4660_);
lean_inc(v_k_4659_);
lean_dec(v_impl_4563_);
v___x_4662_ = lean_box(0);
v_isShared_4663_ = v_isSharedCheck_4683_;
goto v_resetjp_4661_;
}
v_resetjp_4661_:
{
lean_object* v_k_4664_; lean_object* v_v_4665_; lean_object* v___x_4667_; uint8_t v_isShared_4668_; uint8_t v_isSharedCheck_4679_; 
v_k_4664_ = lean_ctor_get(v_r_4658_, 1);
v_v_4665_ = lean_ctor_get(v_r_4658_, 2);
v_isSharedCheck_4679_ = !lean_is_exclusive(v_r_4658_);
if (v_isSharedCheck_4679_ == 0)
{
lean_object* v_unused_4680_; lean_object* v_unused_4681_; lean_object* v_unused_4682_; 
v_unused_4680_ = lean_ctor_get(v_r_4658_, 4);
lean_dec(v_unused_4680_);
v_unused_4681_ = lean_ctor_get(v_r_4658_, 3);
lean_dec(v_unused_4681_);
v_unused_4682_ = lean_ctor_get(v_r_4658_, 0);
lean_dec(v_unused_4682_);
v___x_4667_ = v_r_4658_;
v_isShared_4668_ = v_isSharedCheck_4679_;
goto v_resetjp_4666_;
}
else
{
lean_inc(v_v_4665_);
lean_inc(v_k_4664_);
lean_dec(v_r_4658_);
v___x_4667_ = lean_box(0);
v_isShared_4668_ = v_isSharedCheck_4679_;
goto v_resetjp_4666_;
}
v_resetjp_4666_:
{
lean_object* v___x_4669_; lean_object* v___x_4671_; 
v___x_4669_ = lean_unsigned_to_nat(3u);
if (v_isShared_4668_ == 0)
{
lean_ctor_set(v___x_4667_, 4, v_l_4641_);
lean_ctor_set(v___x_4667_, 3, v_l_4641_);
lean_ctor_set(v___x_4667_, 2, v_v_4660_);
lean_ctor_set(v___x_4667_, 1, v_k_4659_);
lean_ctor_set(v___x_4667_, 0, v___x_4564_);
v___x_4671_ = v___x_4667_;
goto v_reusejp_4670_;
}
else
{
lean_object* v_reuseFailAlloc_4678_; 
v_reuseFailAlloc_4678_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4678_, 0, v___x_4564_);
lean_ctor_set(v_reuseFailAlloc_4678_, 1, v_k_4659_);
lean_ctor_set(v_reuseFailAlloc_4678_, 2, v_v_4660_);
lean_ctor_set(v_reuseFailAlloc_4678_, 3, v_l_4641_);
lean_ctor_set(v_reuseFailAlloc_4678_, 4, v_l_4641_);
v___x_4671_ = v_reuseFailAlloc_4678_;
goto v_reusejp_4670_;
}
v_reusejp_4670_:
{
lean_object* v___x_4673_; 
if (v_isShared_4663_ == 0)
{
lean_ctor_set(v___x_4662_, 4, v_l_4641_);
lean_ctor_set(v___x_4662_, 2, v_v_4556_);
lean_ctor_set(v___x_4662_, 1, v_k_4555_);
lean_ctor_set(v___x_4662_, 0, v___x_4564_);
v___x_4673_ = v___x_4662_;
goto v_reusejp_4672_;
}
else
{
lean_object* v_reuseFailAlloc_4677_; 
v_reuseFailAlloc_4677_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4677_, 0, v___x_4564_);
lean_ctor_set(v_reuseFailAlloc_4677_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4677_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4677_, 3, v_l_4641_);
lean_ctor_set(v_reuseFailAlloc_4677_, 4, v_l_4641_);
v___x_4673_ = v_reuseFailAlloc_4677_;
goto v_reusejp_4672_;
}
v_reusejp_4672_:
{
lean_object* v___x_4675_; 
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v___x_4673_);
lean_ctor_set(v___x_4560_, 3, v___x_4671_);
lean_ctor_set(v___x_4560_, 2, v_v_4665_);
lean_ctor_set(v___x_4560_, 1, v_k_4664_);
lean_ctor_set(v___x_4560_, 0, v___x_4669_);
v___x_4675_ = v___x_4560_;
goto v_reusejp_4674_;
}
else
{
lean_object* v_reuseFailAlloc_4676_; 
v_reuseFailAlloc_4676_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4676_, 0, v___x_4669_);
lean_ctor_set(v_reuseFailAlloc_4676_, 1, v_k_4664_);
lean_ctor_set(v_reuseFailAlloc_4676_, 2, v_v_4665_);
lean_ctor_set(v_reuseFailAlloc_4676_, 3, v___x_4671_);
lean_ctor_set(v_reuseFailAlloc_4676_, 4, v___x_4673_);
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
}
}
else
{
lean_object* v___x_4687_; lean_object* v___x_4689_; 
v___x_4687_ = lean_unsigned_to_nat(2u);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v_r_4658_);
lean_ctor_set(v___x_4560_, 3, v_impl_4563_);
lean_ctor_set(v___x_4560_, 0, v___x_4687_);
v___x_4689_ = v___x_4560_;
goto v_reusejp_4688_;
}
else
{
lean_object* v_reuseFailAlloc_4690_; 
v_reuseFailAlloc_4690_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4690_, 0, v___x_4687_);
lean_ctor_set(v_reuseFailAlloc_4690_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4690_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4690_, 3, v_impl_4563_);
lean_ctor_set(v_reuseFailAlloc_4690_, 4, v_r_4658_);
v___x_4689_ = v_reuseFailAlloc_4690_;
goto v_reusejp_4688_;
}
v_reusejp_4688_:
{
return v___x_4689_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4692_; 
lean_dec(v_v_4556_);
lean_dec(v_k_4555_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 2, v_v_4552_);
lean_ctor_set(v___x_4560_, 1, v_k_4551_);
v___x_4692_ = v___x_4560_;
goto v_reusejp_4691_;
}
else
{
lean_object* v_reuseFailAlloc_4693_; 
v_reuseFailAlloc_4693_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4693_, 0, v_size_4554_);
lean_ctor_set(v_reuseFailAlloc_4693_, 1, v_k_4551_);
lean_ctor_set(v_reuseFailAlloc_4693_, 2, v_v_4552_);
lean_ctor_set(v_reuseFailAlloc_4693_, 3, v_l_4557_);
lean_ctor_set(v_reuseFailAlloc_4693_, 4, v_r_4558_);
v___x_4692_ = v_reuseFailAlloc_4693_;
goto v_reusejp_4691_;
}
v_reusejp_4691_:
{
return v___x_4692_;
}
}
case 2:
{
lean_object* v_impl_4694_; lean_object* v___x_4695_; 
lean_dec(v_size_4554_);
v_impl_4694_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4551_, v_v_4552_, v_r_4558_);
v___x_4695_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_4557_))
{
lean_object* v_size_4696_; lean_object* v_size_4697_; lean_object* v_k_4698_; lean_object* v_v_4699_; lean_object* v_l_4700_; lean_object* v_r_4701_; lean_object* v___x_4702_; lean_object* v___x_4703_; uint8_t v___x_4704_; 
v_size_4696_ = lean_ctor_get(v_l_4557_, 0);
v_size_4697_ = lean_ctor_get(v_impl_4694_, 0);
v_k_4698_ = lean_ctor_get(v_impl_4694_, 1);
v_v_4699_ = lean_ctor_get(v_impl_4694_, 2);
v_l_4700_ = lean_ctor_get(v_impl_4694_, 3);
lean_inc(v_l_4700_);
v_r_4701_ = lean_ctor_get(v_impl_4694_, 4);
v___x_4702_ = lean_unsigned_to_nat(3u);
v___x_4703_ = lean_nat_mul(v___x_4702_, v_size_4696_);
v___x_4704_ = lean_nat_dec_lt(v___x_4703_, v_size_4697_);
lean_dec(v___x_4703_);
if (v___x_4704_ == 0)
{
lean_object* v___x_4705_; lean_object* v___x_4706_; lean_object* v___x_4708_; 
lean_dec(v_l_4700_);
v___x_4705_ = lean_nat_add(v___x_4695_, v_size_4696_);
v___x_4706_ = lean_nat_add(v___x_4705_, v_size_4697_);
lean_dec(v___x_4705_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v_impl_4694_);
lean_ctor_set(v___x_4560_, 0, v___x_4706_);
v___x_4708_ = v___x_4560_;
goto v_reusejp_4707_;
}
else
{
lean_object* v_reuseFailAlloc_4709_; 
v_reuseFailAlloc_4709_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4709_, 0, v___x_4706_);
lean_ctor_set(v_reuseFailAlloc_4709_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4709_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4709_, 3, v_l_4557_);
lean_ctor_set(v_reuseFailAlloc_4709_, 4, v_impl_4694_);
v___x_4708_ = v_reuseFailAlloc_4709_;
goto v_reusejp_4707_;
}
v_reusejp_4707_:
{
return v___x_4708_;
}
}
else
{
lean_object* v___x_4711_; uint8_t v_isShared_4712_; uint8_t v_isSharedCheck_4764_; 
lean_inc(v_r_4701_);
lean_inc(v_v_4699_);
lean_inc(v_k_4698_);
lean_inc(v_size_4697_);
v_isSharedCheck_4764_ = !lean_is_exclusive(v_impl_4694_);
if (v_isSharedCheck_4764_ == 0)
{
lean_object* v_unused_4765_; lean_object* v_unused_4766_; lean_object* v_unused_4767_; lean_object* v_unused_4768_; lean_object* v_unused_4769_; 
v_unused_4765_ = lean_ctor_get(v_impl_4694_, 4);
lean_dec(v_unused_4765_);
v_unused_4766_ = lean_ctor_get(v_impl_4694_, 3);
lean_dec(v_unused_4766_);
v_unused_4767_ = lean_ctor_get(v_impl_4694_, 2);
lean_dec(v_unused_4767_);
v_unused_4768_ = lean_ctor_get(v_impl_4694_, 1);
lean_dec(v_unused_4768_);
v_unused_4769_ = lean_ctor_get(v_impl_4694_, 0);
lean_dec(v_unused_4769_);
v___x_4711_ = v_impl_4694_;
v_isShared_4712_ = v_isSharedCheck_4764_;
goto v_resetjp_4710_;
}
else
{
lean_dec(v_impl_4694_);
v___x_4711_ = lean_box(0);
v_isShared_4712_ = v_isSharedCheck_4764_;
goto v_resetjp_4710_;
}
v_resetjp_4710_:
{
lean_object* v_size_4713_; lean_object* v_k_4714_; lean_object* v_v_4715_; lean_object* v_l_4716_; lean_object* v_r_4717_; lean_object* v_size_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; uint8_t v___x_4721_; 
v_size_4713_ = lean_ctor_get(v_l_4700_, 0);
v_k_4714_ = lean_ctor_get(v_l_4700_, 1);
v_v_4715_ = lean_ctor_get(v_l_4700_, 2);
v_l_4716_ = lean_ctor_get(v_l_4700_, 3);
v_r_4717_ = lean_ctor_get(v_l_4700_, 4);
v_size_4718_ = lean_ctor_get(v_r_4701_, 0);
v___x_4719_ = lean_unsigned_to_nat(2u);
v___x_4720_ = lean_nat_mul(v___x_4719_, v_size_4718_);
v___x_4721_ = lean_nat_dec_lt(v_size_4713_, v___x_4720_);
lean_dec(v___x_4720_);
if (v___x_4721_ == 0)
{
lean_object* v___x_4723_; uint8_t v_isShared_4724_; uint8_t v_isSharedCheck_4749_; 
lean_inc(v_r_4717_);
lean_inc(v_l_4716_);
lean_inc(v_v_4715_);
lean_inc(v_k_4714_);
v_isSharedCheck_4749_ = !lean_is_exclusive(v_l_4700_);
if (v_isSharedCheck_4749_ == 0)
{
lean_object* v_unused_4750_; lean_object* v_unused_4751_; lean_object* v_unused_4752_; lean_object* v_unused_4753_; lean_object* v_unused_4754_; 
v_unused_4750_ = lean_ctor_get(v_l_4700_, 4);
lean_dec(v_unused_4750_);
v_unused_4751_ = lean_ctor_get(v_l_4700_, 3);
lean_dec(v_unused_4751_);
v_unused_4752_ = lean_ctor_get(v_l_4700_, 2);
lean_dec(v_unused_4752_);
v_unused_4753_ = lean_ctor_get(v_l_4700_, 1);
lean_dec(v_unused_4753_);
v_unused_4754_ = lean_ctor_get(v_l_4700_, 0);
lean_dec(v_unused_4754_);
v___x_4723_ = v_l_4700_;
v_isShared_4724_ = v_isSharedCheck_4749_;
goto v_resetjp_4722_;
}
else
{
lean_dec(v_l_4700_);
v___x_4723_ = lean_box(0);
v_isShared_4724_ = v_isSharedCheck_4749_;
goto v_resetjp_4722_;
}
v_resetjp_4722_:
{
lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___y_4728_; lean_object* v___y_4729_; lean_object* v___y_4730_; lean_object* v___y_4739_; 
v___x_4725_ = lean_nat_add(v___x_4695_, v_size_4696_);
v___x_4726_ = lean_nat_add(v___x_4725_, v_size_4697_);
lean_dec(v_size_4697_);
if (!lean_is_scalar(v_l_4716_))
{
lean_object* v_size_4747_; 
v_size_4747_ = lean_ctor_get(v_l_4716_, 0);
lean_inc(v_size_4747_);
v___y_4739_ = v_size_4747_;
goto v___jp_4738_;
}
else
{
lean_object* v___x_4748_; 
v___x_4748_ = lean_unsigned_to_nat(0u);
v___y_4739_ = v___x_4748_;
goto v___jp_4738_;
}
v___jp_4727_:
{
lean_object* v___x_4731_; lean_object* v___x_4733_; 
v___x_4731_ = lean_nat_add(v___y_4728_, v___y_4730_);
lean_dec(v___y_4730_);
lean_dec(v___y_4728_);
if (v_isShared_4724_ == 0)
{
lean_ctor_set(v___x_4723_, 4, v_r_4701_);
lean_ctor_set(v___x_4723_, 3, v_r_4717_);
lean_ctor_set(v___x_4723_, 2, v_v_4699_);
lean_ctor_set(v___x_4723_, 1, v_k_4698_);
lean_ctor_set(v___x_4723_, 0, v___x_4731_);
v___x_4733_ = v___x_4723_;
goto v_reusejp_4732_;
}
else
{
lean_object* v_reuseFailAlloc_4737_; 
v_reuseFailAlloc_4737_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4737_, 0, v___x_4731_);
lean_ctor_set(v_reuseFailAlloc_4737_, 1, v_k_4698_);
lean_ctor_set(v_reuseFailAlloc_4737_, 2, v_v_4699_);
lean_ctor_set(v_reuseFailAlloc_4737_, 3, v_r_4717_);
lean_ctor_set(v_reuseFailAlloc_4737_, 4, v_r_4701_);
v___x_4733_ = v_reuseFailAlloc_4737_;
goto v_reusejp_4732_;
}
v_reusejp_4732_:
{
lean_object* v___x_4735_; 
if (v_isShared_4712_ == 0)
{
lean_ctor_set(v___x_4711_, 4, v___x_4733_);
lean_ctor_set(v___x_4711_, 3, v___y_4729_);
lean_ctor_set(v___x_4711_, 2, v_v_4715_);
lean_ctor_set(v___x_4711_, 1, v_k_4714_);
lean_ctor_set(v___x_4711_, 0, v___x_4726_);
v___x_4735_ = v___x_4711_;
goto v_reusejp_4734_;
}
else
{
lean_object* v_reuseFailAlloc_4736_; 
v_reuseFailAlloc_4736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4736_, 0, v___x_4726_);
lean_ctor_set(v_reuseFailAlloc_4736_, 1, v_k_4714_);
lean_ctor_set(v_reuseFailAlloc_4736_, 2, v_v_4715_);
lean_ctor_set(v_reuseFailAlloc_4736_, 3, v___y_4729_);
lean_ctor_set(v_reuseFailAlloc_4736_, 4, v___x_4733_);
v___x_4735_ = v_reuseFailAlloc_4736_;
goto v_reusejp_4734_;
}
v_reusejp_4734_:
{
return v___x_4735_;
}
}
}
v___jp_4738_:
{
lean_object* v___x_4740_; lean_object* v___x_4742_; 
v___x_4740_ = lean_nat_add(v___x_4725_, v___y_4739_);
lean_dec(v___y_4739_);
lean_dec(v___x_4725_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v_l_4716_);
lean_ctor_set(v___x_4560_, 0, v___x_4740_);
v___x_4742_ = v___x_4560_;
goto v_reusejp_4741_;
}
else
{
lean_object* v_reuseFailAlloc_4746_; 
v_reuseFailAlloc_4746_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4746_, 0, v___x_4740_);
lean_ctor_set(v_reuseFailAlloc_4746_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4746_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4746_, 3, v_l_4557_);
lean_ctor_set(v_reuseFailAlloc_4746_, 4, v_l_4716_);
v___x_4742_ = v_reuseFailAlloc_4746_;
goto v_reusejp_4741_;
}
v_reusejp_4741_:
{
lean_object* v___x_4743_; 
v___x_4743_ = lean_nat_add(v___x_4695_, v_size_4718_);
if (!lean_is_scalar(v_r_4717_))
{
lean_object* v_size_4744_; 
v_size_4744_ = lean_ctor_get(v_r_4717_, 0);
lean_inc(v_size_4744_);
v___y_4728_ = v___x_4743_;
v___y_4729_ = v___x_4742_;
v___y_4730_ = v_size_4744_;
goto v___jp_4727_;
}
else
{
lean_object* v___x_4745_; 
v___x_4745_ = lean_unsigned_to_nat(0u);
v___y_4728_ = v___x_4743_;
v___y_4729_ = v___x_4742_;
v___y_4730_ = v___x_4745_;
goto v___jp_4727_;
}
}
}
}
}
else
{
lean_object* v___x_4755_; lean_object* v___x_4756_; lean_object* v___x_4757_; lean_object* v___x_4759_; 
v___x_4755_ = lean_nat_add(v___x_4695_, v_size_4696_);
v___x_4756_ = lean_nat_add(v___x_4755_, v_size_4697_);
lean_dec(v_size_4697_);
v___x_4757_ = lean_nat_add(v___x_4755_, v_size_4713_);
lean_dec(v___x_4755_);
if (v_isShared_4712_ == 0)
{
lean_ctor_set(v___x_4711_, 4, v_l_4700_);
lean_ctor_set(v___x_4711_, 3, v_l_4557_);
lean_ctor_set(v___x_4711_, 2, v_v_4556_);
lean_ctor_set(v___x_4711_, 1, v_k_4555_);
lean_ctor_set(v___x_4711_, 0, v___x_4757_);
v___x_4759_ = v___x_4711_;
goto v_reusejp_4758_;
}
else
{
lean_object* v_reuseFailAlloc_4763_; 
v_reuseFailAlloc_4763_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4763_, 0, v___x_4757_);
lean_ctor_set(v_reuseFailAlloc_4763_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4763_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4763_, 3, v_l_4557_);
lean_ctor_set(v_reuseFailAlloc_4763_, 4, v_l_4700_);
v___x_4759_ = v_reuseFailAlloc_4763_;
goto v_reusejp_4758_;
}
v_reusejp_4758_:
{
lean_object* v___x_4761_; 
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v_r_4701_);
lean_ctor_set(v___x_4560_, 3, v___x_4759_);
lean_ctor_set(v___x_4560_, 2, v_v_4699_);
lean_ctor_set(v___x_4560_, 1, v_k_4698_);
lean_ctor_set(v___x_4560_, 0, v___x_4756_);
v___x_4761_ = v___x_4560_;
goto v_reusejp_4760_;
}
else
{
lean_object* v_reuseFailAlloc_4762_; 
v_reuseFailAlloc_4762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4762_, 0, v___x_4756_);
lean_ctor_set(v_reuseFailAlloc_4762_, 1, v_k_4698_);
lean_ctor_set(v_reuseFailAlloc_4762_, 2, v_v_4699_);
lean_ctor_set(v_reuseFailAlloc_4762_, 3, v___x_4759_);
lean_ctor_set(v_reuseFailAlloc_4762_, 4, v_r_4701_);
v___x_4761_ = v_reuseFailAlloc_4762_;
goto v_reusejp_4760_;
}
v_reusejp_4760_:
{
return v___x_4761_;
}
}
}
}
}
}
else
{
lean_object* v_l_4770_; 
v_l_4770_ = lean_ctor_get(v_impl_4694_, 3);
lean_inc(v_l_4770_);
if (!lean_is_scalar(v_l_4770_))
{
lean_object* v_r_4771_; lean_object* v_k_4772_; lean_object* v_v_4773_; lean_object* v___x_4775_; uint8_t v_isShared_4776_; uint8_t v_isSharedCheck_4796_; 
v_r_4771_ = lean_ctor_get(v_impl_4694_, 4);
v_k_4772_ = lean_ctor_get(v_impl_4694_, 1);
v_v_4773_ = lean_ctor_get(v_impl_4694_, 2);
v_isSharedCheck_4796_ = !lean_is_exclusive(v_impl_4694_);
if (v_isSharedCheck_4796_ == 0)
{
lean_object* v_unused_4797_; lean_object* v_unused_4798_; 
v_unused_4797_ = lean_ctor_get(v_impl_4694_, 3);
lean_dec(v_unused_4797_);
v_unused_4798_ = lean_ctor_get(v_impl_4694_, 0);
lean_dec(v_unused_4798_);
v___x_4775_ = v_impl_4694_;
v_isShared_4776_ = v_isSharedCheck_4796_;
goto v_resetjp_4774_;
}
else
{
lean_inc(v_r_4771_);
lean_inc(v_v_4773_);
lean_inc(v_k_4772_);
lean_dec(v_impl_4694_);
v___x_4775_ = lean_box(0);
v_isShared_4776_ = v_isSharedCheck_4796_;
goto v_resetjp_4774_;
}
v_resetjp_4774_:
{
lean_object* v_k_4777_; lean_object* v_v_4778_; lean_object* v___x_4780_; uint8_t v_isShared_4781_; uint8_t v_isSharedCheck_4792_; 
v_k_4777_ = lean_ctor_get(v_l_4770_, 1);
v_v_4778_ = lean_ctor_get(v_l_4770_, 2);
v_isSharedCheck_4792_ = !lean_is_exclusive(v_l_4770_);
if (v_isSharedCheck_4792_ == 0)
{
lean_object* v_unused_4793_; lean_object* v_unused_4794_; lean_object* v_unused_4795_; 
v_unused_4793_ = lean_ctor_get(v_l_4770_, 4);
lean_dec(v_unused_4793_);
v_unused_4794_ = lean_ctor_get(v_l_4770_, 3);
lean_dec(v_unused_4794_);
v_unused_4795_ = lean_ctor_get(v_l_4770_, 0);
lean_dec(v_unused_4795_);
v___x_4780_ = v_l_4770_;
v_isShared_4781_ = v_isSharedCheck_4792_;
goto v_resetjp_4779_;
}
else
{
lean_inc(v_v_4778_);
lean_inc(v_k_4777_);
lean_dec(v_l_4770_);
v___x_4780_ = lean_box(0);
v_isShared_4781_ = v_isSharedCheck_4792_;
goto v_resetjp_4779_;
}
v_resetjp_4779_:
{
lean_object* v___x_4782_; lean_object* v___x_4784_; 
v___x_4782_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4771_, 2);
if (v_isShared_4781_ == 0)
{
lean_ctor_set(v___x_4780_, 4, v_r_4771_);
lean_ctor_set(v___x_4780_, 3, v_r_4771_);
lean_ctor_set(v___x_4780_, 2, v_v_4556_);
lean_ctor_set(v___x_4780_, 1, v_k_4555_);
lean_ctor_set(v___x_4780_, 0, v___x_4695_);
v___x_4784_ = v___x_4780_;
goto v_reusejp_4783_;
}
else
{
lean_object* v_reuseFailAlloc_4791_; 
v_reuseFailAlloc_4791_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4791_, 0, v___x_4695_);
lean_ctor_set(v_reuseFailAlloc_4791_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4791_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4791_, 3, v_r_4771_);
lean_ctor_set(v_reuseFailAlloc_4791_, 4, v_r_4771_);
v___x_4784_ = v_reuseFailAlloc_4791_;
goto v_reusejp_4783_;
}
v_reusejp_4783_:
{
lean_object* v___x_4786_; 
lean_inc(v_r_4771_);
if (v_isShared_4776_ == 0)
{
lean_ctor_set(v___x_4775_, 3, v_r_4771_);
lean_ctor_set(v___x_4775_, 0, v___x_4695_);
v___x_4786_ = v___x_4775_;
goto v_reusejp_4785_;
}
else
{
lean_object* v_reuseFailAlloc_4790_; 
v_reuseFailAlloc_4790_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4790_, 0, v___x_4695_);
lean_ctor_set(v_reuseFailAlloc_4790_, 1, v_k_4772_);
lean_ctor_set(v_reuseFailAlloc_4790_, 2, v_v_4773_);
lean_ctor_set(v_reuseFailAlloc_4790_, 3, v_r_4771_);
lean_ctor_set(v_reuseFailAlloc_4790_, 4, v_r_4771_);
v___x_4786_ = v_reuseFailAlloc_4790_;
goto v_reusejp_4785_;
}
v_reusejp_4785_:
{
lean_object* v___x_4788_; 
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v___x_4786_);
lean_ctor_set(v___x_4560_, 3, v___x_4784_);
lean_ctor_set(v___x_4560_, 2, v_v_4778_);
lean_ctor_set(v___x_4560_, 1, v_k_4777_);
lean_ctor_set(v___x_4560_, 0, v___x_4782_);
v___x_4788_ = v___x_4560_;
goto v_reusejp_4787_;
}
else
{
lean_object* v_reuseFailAlloc_4789_; 
v_reuseFailAlloc_4789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4789_, 0, v___x_4782_);
lean_ctor_set(v_reuseFailAlloc_4789_, 1, v_k_4777_);
lean_ctor_set(v_reuseFailAlloc_4789_, 2, v_v_4778_);
lean_ctor_set(v_reuseFailAlloc_4789_, 3, v___x_4784_);
lean_ctor_set(v_reuseFailAlloc_4789_, 4, v___x_4786_);
v___x_4788_ = v_reuseFailAlloc_4789_;
goto v_reusejp_4787_;
}
v_reusejp_4787_:
{
return v___x_4788_;
}
}
}
}
}
}
else
{
lean_object* v_r_4799_; 
v_r_4799_ = lean_ctor_get(v_impl_4694_, 4);
lean_inc(v_r_4799_);
if (!lean_is_scalar(v_r_4799_))
{
lean_object* v_k_4800_; lean_object* v_v_4801_; lean_object* v___x_4803_; uint8_t v_isShared_4804_; uint8_t v_isSharedCheck_4812_; 
v_k_4800_ = lean_ctor_get(v_impl_4694_, 1);
v_v_4801_ = lean_ctor_get(v_impl_4694_, 2);
v_isSharedCheck_4812_ = !lean_is_exclusive(v_impl_4694_);
if (v_isSharedCheck_4812_ == 0)
{
lean_object* v_unused_4813_; lean_object* v_unused_4814_; lean_object* v_unused_4815_; 
v_unused_4813_ = lean_ctor_get(v_impl_4694_, 4);
lean_dec(v_unused_4813_);
v_unused_4814_ = lean_ctor_get(v_impl_4694_, 3);
lean_dec(v_unused_4814_);
v_unused_4815_ = lean_ctor_get(v_impl_4694_, 0);
lean_dec(v_unused_4815_);
v___x_4803_ = v_impl_4694_;
v_isShared_4804_ = v_isSharedCheck_4812_;
goto v_resetjp_4802_;
}
else
{
lean_inc(v_v_4801_);
lean_inc(v_k_4800_);
lean_dec(v_impl_4694_);
v___x_4803_ = lean_box(0);
v_isShared_4804_ = v_isSharedCheck_4812_;
goto v_resetjp_4802_;
}
v_resetjp_4802_:
{
lean_object* v___x_4805_; lean_object* v___x_4807_; 
v___x_4805_ = lean_unsigned_to_nat(3u);
if (v_isShared_4804_ == 0)
{
lean_ctor_set(v___x_4803_, 4, v_l_4770_);
lean_ctor_set(v___x_4803_, 2, v_v_4556_);
lean_ctor_set(v___x_4803_, 1, v_k_4555_);
lean_ctor_set(v___x_4803_, 0, v___x_4695_);
v___x_4807_ = v___x_4803_;
goto v_reusejp_4806_;
}
else
{
lean_object* v_reuseFailAlloc_4811_; 
v_reuseFailAlloc_4811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4811_, 0, v___x_4695_);
lean_ctor_set(v_reuseFailAlloc_4811_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4811_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4811_, 3, v_l_4770_);
lean_ctor_set(v_reuseFailAlloc_4811_, 4, v_l_4770_);
v___x_4807_ = v_reuseFailAlloc_4811_;
goto v_reusejp_4806_;
}
v_reusejp_4806_:
{
lean_object* v___x_4809_; 
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v_r_4799_);
lean_ctor_set(v___x_4560_, 3, v___x_4807_);
lean_ctor_set(v___x_4560_, 2, v_v_4801_);
lean_ctor_set(v___x_4560_, 1, v_k_4800_);
lean_ctor_set(v___x_4560_, 0, v___x_4805_);
v___x_4809_ = v___x_4560_;
goto v_reusejp_4808_;
}
else
{
lean_object* v_reuseFailAlloc_4810_; 
v_reuseFailAlloc_4810_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4810_, 0, v___x_4805_);
lean_ctor_set(v_reuseFailAlloc_4810_, 1, v_k_4800_);
lean_ctor_set(v_reuseFailAlloc_4810_, 2, v_v_4801_);
lean_ctor_set(v_reuseFailAlloc_4810_, 3, v___x_4807_);
lean_ctor_set(v_reuseFailAlloc_4810_, 4, v_r_4799_);
v___x_4809_ = v_reuseFailAlloc_4810_;
goto v_reusejp_4808_;
}
v_reusejp_4808_:
{
return v___x_4809_;
}
}
}
}
else
{
lean_object* v___x_4816_; lean_object* v___x_4818_; 
v___x_4816_ = lean_unsigned_to_nat(2u);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 4, v_impl_4694_);
lean_ctor_set(v___x_4560_, 3, v_r_4799_);
lean_ctor_set(v___x_4560_, 0, v___x_4816_);
v___x_4818_ = v___x_4560_;
goto v_reusejp_4817_;
}
else
{
lean_object* v_reuseFailAlloc_4819_; 
v_reuseFailAlloc_4819_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4819_, 0, v___x_4816_);
lean_ctor_set(v_reuseFailAlloc_4819_, 1, v_k_4555_);
lean_ctor_set(v_reuseFailAlloc_4819_, 2, v_v_4556_);
lean_ctor_set(v_reuseFailAlloc_4819_, 3, v_r_4799_);
lean_ctor_set(v_reuseFailAlloc_4819_, 4, v_impl_4694_);
v___x_4818_ = v_reuseFailAlloc_4819_;
goto v_reusejp_4817_;
}
v_reusejp_4817_:
{
return v___x_4818_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_4821_; lean_object* v___x_4822_; 
v___x_4821_ = lean_unsigned_to_nat(1u);
v___x_4822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4822_, 0, v___x_4821_);
lean_ctor_set(v___x_4822_, 1, v_k_4551_);
lean_ctor_set(v___x_4822_, 2, v_v_4552_);
lean_ctor_set(v___x_4822_, 3, v_t_4553_);
lean_ctor_set(v___x_4822_, 4, v_t_4553_);
return v___x_4822_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(lean_object* v_t_4823_, lean_object* v_k_4824_){
_start:
{
if (!lean_is_scalar(v_t_4823_))
{
lean_object* v_k_4825_; lean_object* v_v_4826_; lean_object* v_l_4827_; lean_object* v_r_4828_; uint8_t v___x_4829_; 
v_k_4825_ = lean_ctor_get(v_t_4823_, 1);
v_v_4826_ = lean_ctor_get(v_t_4823_, 2);
v_l_4827_ = lean_ctor_get(v_t_4823_, 3);
v_r_4828_ = lean_ctor_get(v_t_4823_, 4);
v___x_4829_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4824_, v_k_4825_);
switch(v___x_4829_)
{
case 0:
{
v_t_4823_ = v_l_4827_;
goto _start;
}
case 1:
{
lean_object* v___x_4831_; 
lean_inc(v_v_4826_);
v___x_4831_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4831_, 0, v_v_4826_);
return v___x_4831_;
}
case 2:
{
v_t_4823_ = v_r_4828_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_4833_; 
v___x_4833_ = lean_box(0);
return v___x_4833_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg___boxed(lean_object* v_t_4834_, lean_object* v_k_4835_){
_start:
{
lean_object* v_res_4836_; 
v_res_4836_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_t_4834_, v_k_4835_);
lean_dec(v_k_4835_);
lean_dec(v_t_4834_);
return v_res_4836_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_insert___redArg(lean_object* v_map_4837_, lean_object* v_k_4838_, lean_object* v_v_4839_){
_start:
{
lean_object* v___x_4840_; 
v___x_4840_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_4837_, v_k_4838_);
if (!lean_is_scalar(v___x_4840_))
{
lean_object* v_val_4844_; lean_object* v___x_4845_; lean_object* v___x_4846_; 
v_val_4844_ = lean_ctor_get(v___x_4840_, 0);
lean_inc(v_val_4844_);
lean_dec_ref_known(v___x_4840_, 1);
v___x_4845_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4845_, 0, v_v_4839_);
lean_ctor_set(v___x_4845_, 1, v_val_4844_);
v___x_4846_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4838_, v___x_4845_, v_map_4837_);
return v___x_4846_;
}
else
{
lean_object* v___x_4841_; lean_object* v___x_4842_; lean_object* v___x_4843_; 
v___x_4841_ = lean_box(0);
v___x_4842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4842_, 0, v_v_4839_);
lean_ctor_set(v___x_4842_, 1, v___x_4841_);
v___x_4843_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4838_, v___x_4842_, v_map_4837_);
return v___x_4843_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_insert(lean_object* v_00_u03b1_4847_, lean_object* v_map_4848_, lean_object* v_k_4849_, lean_object* v_v_4850_){
_start:
{
lean_object* v___x_4851_; 
v___x_4851_ = l_Lean_Parser_TokenMap_insert___redArg(v_map_4848_, v_k_4849_, v_v_4850_);
return v___x_4851_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0(lean_object* v_00_u03b4_4852_, lean_object* v_t_4853_, lean_object* v_k_4854_){
_start:
{
lean_object* v___x_4855_; 
v___x_4855_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_t_4853_, v_k_4854_);
return v___x_4855_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___boxed(lean_object* v_00_u03b4_4856_, lean_object* v_t_4857_, lean_object* v_k_4858_){
_start:
{
lean_object* v_res_4859_; 
v_res_4859_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0(v_00_u03b4_4856_, v_t_4857_, v_k_4858_);
lean_dec(v_k_4858_);
lean_dec(v_t_4857_);
return v_res_4859_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1(lean_object* v_00_u03b2_4860_, lean_object* v_k_4861_, lean_object* v_v_4862_, lean_object* v_t_4863_, lean_object* v_hl_4864_){
_start:
{
lean_object* v___x_4865_; 
v___x_4865_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4861_, v_v_4862_, v_t_4863_);
return v___x_4865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited___redArg(){
_start:
{
lean_object* v___x_4867_; 
v___x_4867_ = lean_box(1);
return v___x_4867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited___redArg___boxed(lean_object* v___dummy_4868_){
_start:
{
lean_object* v_res_4869_; 
v_res_4869_ = l_Lean_Parser_TokenMap_instInhabited___redArg();
return v_res_4869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited(lean_object* v_00_u03b1_4870_){
_start:
{
lean_object* v___x_4871_; 
v___x_4871_ = lean_box(1);
return v___x_4871_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_4873_; 
v___x_4873_ = lean_box(1);
return v___x_4873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection___redArg___boxed(lean_object* v___dummy_4874_){
_start:
{
lean_object* v_res_4875_; 
v_res_4875_ = l_Lean_Parser_TokenMap_instEmptyCollection___redArg();
return v_res_4875_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection(lean_object* v_00_u03b1_4876_){
_start:
{
lean_object* v___x_4877_; 
v___x_4877_ = lean_box(1);
return v___x_4877_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__0(lean_object* v_f_4878_, lean_object* v_a_4879_, lean_object* v_b_4880_, lean_object* v_c_4881_){
_start:
{
lean_object* v___x_4882_; lean_object* v___x_4883_; 
v___x_4882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4882_, 0, v_a_4879_);
lean_ctor_set(v___x_4882_, 1, v_b_4880_);
v___x_4883_ = lean_apply_2(v_f_4878_, v___x_4882_, v_c_4881_);
return v___x_4883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_4884_, lean_object* v_____do__lift_4885_){
_start:
{
lean_object* v_a_4886_; lean_object* v___x_4887_; 
v_a_4886_ = lean_ctor_get(v_____do__lift_4885_, 0);
lean_inc(v_a_4886_);
lean_dec_ref(v_____do__lift_4885_);
v___x_4887_ = lean_apply_2(v_toPure_4884_, lean_box(0), v_a_4886_);
return v___x_4887_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg(lean_object* v_inst_4888_, lean_object* v_m_4889_, lean_object* v_init_4890_, lean_object* v_f_4891_){
_start:
{
lean_object* v_toApplicative_4892_; lean_object* v_toBind_4893_; lean_object* v_toPure_4894_; lean_object* v___f_4895_; lean_object* v___x_4896_; lean_object* v___f_4897_; lean_object* v___x_4898_; 
v_toApplicative_4892_ = lean_ctor_get(v_inst_4888_, 0);
v_toBind_4893_ = lean_ctor_get(v_inst_4888_, 1);
lean_inc(v_toBind_4893_);
v_toPure_4894_ = lean_ctor_get(v_toApplicative_4892_, 1);
lean_inc(v_toPure_4894_);
v___f_4895_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_4895_, 0, v_f_4891_);
v___x_4896_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_4888_, v___f_4895_, v_init_4890_, v_m_4889_);
v___f_4897_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4897_, 0, v_toPure_4894_);
v___x_4898_ = lean_apply_4(v_toBind_4893_, lean_box(0), lean_box(0), v___x_4896_, v___f_4897_);
return v___x_4898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1(lean_object* v_m_4899_, lean_object* v_00_u03b1_4900_, lean_object* v_inst_4901_, lean_object* v_00_u03b2_4902_, lean_object* v_m_4903_, lean_object* v_init_4904_, lean_object* v_f_4905_){
_start:
{
lean_object* v_toApplicative_4906_; lean_object* v_toBind_4907_; lean_object* v_toPure_4908_; lean_object* v___f_4909_; lean_object* v___x_4910_; lean_object* v___f_4911_; lean_object* v___x_4912_; 
v_toApplicative_4906_ = lean_ctor_get(v_inst_4901_, 0);
v_toBind_4907_ = lean_ctor_get(v_inst_4901_, 1);
lean_inc(v_toBind_4907_);
v_toPure_4908_ = lean_ctor_get(v_toApplicative_4906_, 1);
lean_inc(v_toPure_4908_);
v___f_4909_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_4909_, 0, v_f_4905_);
v___x_4910_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_4901_, v___f_4909_, v_init_4904_, v_m_4903_);
v___f_4911_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4911_, 0, v_toPure_4908_);
v___x_4912_ = lean_apply_4(v_toBind_4907_, lean_box(0), lean_box(0), v___x_4910_, v___f_4911_);
return v___x_4912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___redArg(lean_object* v_inst_4913_){
_start:
{
lean_object* v___x_4914_; 
v___x_4914_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_4914_, 0, lean_box(0));
lean_closure_set(v___x_4914_, 1, lean_box(0));
lean_closure_set(v___x_4914_, 2, v_inst_4913_);
return v___x_4914_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad(lean_object* v_m_4915_, lean_object* v_00_u03b1_4916_, lean_object* v_inst_4917_){
_start:
{
lean_object* v___x_4918_; 
v___x_4918_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_4918_, 0, lean_box(0));
lean_closure_set(v___x_4918_, 1, lean_box(0));
lean_closure_set(v___x_4918_, 2, v_inst_4917_);
return v___x_4918_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl(uint8_t v_x_4923_){
_start:
{
lean_object* v___x_4924_; lean_object* v___x_4925_; 
v___x_4924_ = lean_box(v_x_4923_);
v___x_4925_ = lean_obj_tag_nat(v___x_4924_);
lean_dec(v___x_4924_);
return v___x_4925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl___boxed(lean_object* v_x_4926_){
_start:
{
uint8_t v_x_4__boxed_4927_; lean_object* v_res_4928_; 
v_x_4__boxed_4927_ = lean_unbox(v_x_4926_);
v_res_4928_ = l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl(v_x_4__boxed_4927_);
return v_res_4928_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg(lean_object* v_k_4929_){
_start:
{
lean_inc(v_k_4929_);
return v_k_4929_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg___boxed(lean_object* v_k_4930_){
_start:
{
lean_object* v_res_4931_; 
v_res_4931_ = l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg(v_k_4930_);
lean_dec(v_k_4930_);
return v_res_4931_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim(lean_object* v_motive_4932_, lean_object* v_ctorIdx_4933_, uint8_t v_t_4934_, lean_object* v_h_4935_, lean_object* v_k_4936_){
_start:
{
lean_inc(v_k_4936_);
return v_k_4936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___boxed(lean_object* v_motive_4937_, lean_object* v_ctorIdx_4938_, lean_object* v_t_4939_, lean_object* v_h_4940_, lean_object* v_k_4941_){
_start:
{
uint8_t v_t_boxed_4942_; lean_object* v_res_4943_; 
v_t_boxed_4942_ = lean_unbox(v_t_4939_);
v_res_4943_ = l_Lean_Parser_LeadingIdentBehavior_ctorElim(v_motive_4937_, v_ctorIdx_4938_, v_t_boxed_4942_, v_h_4940_, v_k_4941_);
lean_dec(v_k_4941_);
lean_dec(v_ctorIdx_4938_);
return v_res_4943_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg(lean_object* v_default_4944_){
_start:
{
lean_inc(v_default_4944_);
return v_default_4944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg___boxed(lean_object* v_default_4945_){
_start:
{
lean_object* v_res_4946_; 
v_res_4946_ = l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg(v_default_4945_);
lean_dec(v_default_4945_);
return v_res_4946_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim(lean_object* v_motive_4947_, uint8_t v_t_4948_, lean_object* v_h_4949_, lean_object* v_default_4950_){
_start:
{
lean_inc(v_default_4950_);
return v_default_4950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___boxed(lean_object* v_motive_4951_, lean_object* v_t_4952_, lean_object* v_h_4953_, lean_object* v_default_4954_){
_start:
{
uint8_t v_t_boxed_4955_; lean_object* v_res_4956_; 
v_t_boxed_4955_ = lean_unbox(v_t_4952_);
v_res_4956_ = l_Lean_Parser_LeadingIdentBehavior_default_elim(v_motive_4951_, v_t_boxed_4955_, v_h_4953_, v_default_4954_);
lean_dec(v_default_4954_);
return v_res_4956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg(lean_object* v_symbol_4957_){
_start:
{
lean_inc(v_symbol_4957_);
return v_symbol_4957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg___boxed(lean_object* v_symbol_4958_){
_start:
{
lean_object* v_res_4959_; 
v_res_4959_ = l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg(v_symbol_4958_);
lean_dec(v_symbol_4958_);
return v_res_4959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim(lean_object* v_motive_4960_, uint8_t v_t_4961_, lean_object* v_h_4962_, lean_object* v_symbol_4963_){
_start:
{
lean_inc(v_symbol_4963_);
return v_symbol_4963_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___boxed(lean_object* v_motive_4964_, lean_object* v_t_4965_, lean_object* v_h_4966_, lean_object* v_symbol_4967_){
_start:
{
uint8_t v_t_boxed_4968_; lean_object* v_res_4969_; 
v_t_boxed_4968_ = lean_unbox(v_t_4965_);
v_res_4969_ = l_Lean_Parser_LeadingIdentBehavior_symbol_elim(v_motive_4964_, v_t_boxed_4968_, v_h_4966_, v_symbol_4967_);
lean_dec(v_symbol_4967_);
return v_res_4969_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg(lean_object* v_both_4970_){
_start:
{
lean_inc(v_both_4970_);
return v_both_4970_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg___boxed(lean_object* v_both_4971_){
_start:
{
lean_object* v_res_4972_; 
v_res_4972_ = l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg(v_both_4971_);
lean_dec(v_both_4971_);
return v_res_4972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim(lean_object* v_motive_4973_, uint8_t v_t_4974_, lean_object* v_h_4975_, lean_object* v_both_4976_){
_start:
{
lean_inc(v_both_4976_);
return v_both_4976_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___boxed(lean_object* v_motive_4977_, lean_object* v_t_4978_, lean_object* v_h_4979_, lean_object* v_both_4980_){
_start:
{
uint8_t v_t_boxed_4981_; lean_object* v_res_4982_; 
v_t_boxed_4981_ = lean_unbox(v_t_4978_);
v_res_4982_ = l_Lean_Parser_LeadingIdentBehavior_both_elim(v_motive_4977_, v_t_boxed_4981_, v_h_4979_, v_both_4980_);
lean_dec(v_both_4980_);
return v_res_4982_;
}
}
static uint8_t _init_l_Lean_Parser_instInhabitedLeadingIdentBehavior_default(void){
_start:
{
uint8_t v___x_4983_; 
v___x_4983_ = 0;
return v___x_4983_;
}
}
static uint8_t _init_l_Lean_Parser_instInhabitedLeadingIdentBehavior(void){
_start:
{
uint8_t v___x_4984_; 
v___x_4984_ = 0;
return v___x_4984_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqLeadingIdentBehavior_beq(uint8_t v_x_4985_, uint8_t v_y_4986_){
_start:
{
lean_object* v___x_4987_; lean_object* v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; uint8_t v___x_4991_; 
v___x_4987_ = lean_box(v_x_4985_);
v___x_4988_ = lean_obj_tag_nat(v___x_4987_);
lean_dec(v___x_4987_);
v___x_4989_ = lean_box(v_y_4986_);
v___x_4990_ = lean_obj_tag_nat(v___x_4989_);
lean_dec(v___x_4989_);
v___x_4991_ = lean_nat_dec_eq(v___x_4988_, v___x_4990_);
return v___x_4991_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqLeadingIdentBehavior_beq___boxed(lean_object* v_x_4992_, lean_object* v_y_4993_){
_start:
{
uint8_t v_x_24__boxed_4994_; uint8_t v_y_25__boxed_4995_; uint8_t v_res_4996_; lean_object* v_r_4997_; 
v_x_24__boxed_4994_ = lean_unbox(v_x_4992_);
v_y_25__boxed_4995_ = lean_unbox(v_y_4993_);
v_res_4996_ = l_Lean_Parser_instBEqLeadingIdentBehavior_beq(v_x_24__boxed_4994_, v_y_25__boxed_4995_);
v_r_4997_ = lean_box(v_res_4996_);
return v_r_4997_;
}
}
static lean_object* _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6(void){
_start:
{
lean_object* v___x_5009_; lean_object* v___x_5010_; 
v___x_5009_ = lean_unsigned_to_nat(2u);
v___x_5010_ = lean_nat_to_int(v___x_5009_);
return v___x_5010_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr(uint8_t v_x_5011_, lean_object* v_prec_5012_){
_start:
{
lean_object* v___y_5014_; lean_object* v___y_5021_; lean_object* v___y_5028_; 
switch(v_x_5011_)
{
case 0:
{
lean_object* v___x_5034_; uint8_t v___x_5035_; 
v___x_5034_ = lean_unsigned_to_nat(1024u);
v___x_5035_ = lean_nat_dec_le(v___x_5034_, v_prec_5012_);
if (v___x_5035_ == 0)
{
lean_object* v___x_5036_; 
v___x_5036_ = lean_obj_once(&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6, &l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6_once, _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6);
v___y_5014_ = v___x_5036_;
goto v___jp_5013_;
}
else
{
lean_object* v___x_5037_; 
v___x_5037_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___y_5014_ = v___x_5037_;
goto v___jp_5013_;
}
}
case 1:
{
lean_object* v___x_5038_; uint8_t v___x_5039_; 
v___x_5038_ = lean_unsigned_to_nat(1024u);
v___x_5039_ = lean_nat_dec_le(v___x_5038_, v_prec_5012_);
if (v___x_5039_ == 0)
{
lean_object* v___x_5040_; 
v___x_5040_ = lean_obj_once(&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6, &l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6_once, _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6);
v___y_5021_ = v___x_5040_;
goto v___jp_5020_;
}
else
{
lean_object* v___x_5041_; 
v___x_5041_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___y_5021_ = v___x_5041_;
goto v___jp_5020_;
}
}
case 2:
{
lean_object* v___x_5042_; uint8_t v___x_5043_; 
v___x_5042_ = lean_unsigned_to_nat(1024u);
v___x_5043_ = lean_nat_dec_le(v___x_5042_, v_prec_5012_);
if (v___x_5043_ == 0)
{
lean_object* v___x_5044_; 
v___x_5044_ = lean_obj_once(&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6, &l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6_once, _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6);
v___y_5028_ = v___x_5044_;
goto v___jp_5027_;
}
else
{
lean_object* v___x_5045_; 
v___x_5045_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___y_5028_ = v___x_5045_;
goto v___jp_5027_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_5013_:
{
lean_object* v___x_5015_; lean_object* v___x_5016_; uint8_t v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; 
v___x_5015_ = ((lean_object*)(l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__1));
lean_inc(v___y_5014_);
v___x_5016_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5016_, 0, v___y_5014_);
lean_ctor_set(v___x_5016_, 1, v___x_5015_);
v___x_5017_ = 0;
v___x_5018_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5018_, 0, v___x_5016_);
lean_ctor_set_uint8(v___x_5018_, sizeof(void*)*1, v___x_5017_);
v___x_5019_ = l_Repr_addAppParen(v___x_5018_, v_prec_5012_);
return v___x_5019_;
}
v___jp_5020_:
{
lean_object* v___x_5022_; lean_object* v___x_5023_; uint8_t v___x_5024_; lean_object* v___x_5025_; lean_object* v___x_5026_; 
v___x_5022_ = ((lean_object*)(l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__3));
lean_inc(v___y_5021_);
v___x_5023_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5023_, 0, v___y_5021_);
lean_ctor_set(v___x_5023_, 1, v___x_5022_);
v___x_5024_ = 0;
v___x_5025_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5025_, 0, v___x_5023_);
lean_ctor_set_uint8(v___x_5025_, sizeof(void*)*1, v___x_5024_);
v___x_5026_ = l_Repr_addAppParen(v___x_5025_, v_prec_5012_);
return v___x_5026_;
}
v___jp_5027_:
{
lean_object* v___x_5029_; lean_object* v___x_5030_; uint8_t v___x_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; 
v___x_5029_ = ((lean_object*)(l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__5));
lean_inc(v___y_5028_);
v___x_5030_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5030_, 0, v___y_5028_);
lean_ctor_set(v___x_5030_, 1, v___x_5029_);
v___x_5031_ = 0;
v___x_5032_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5032_, 0, v___x_5030_);
lean_ctor_set_uint8(v___x_5032_, sizeof(void*)*1, v___x_5031_);
v___x_5033_ = l_Repr_addAppParen(v___x_5032_, v_prec_5012_);
return v___x_5033_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___boxed(lean_object* v_x_5046_, lean_object* v_prec_5047_){
_start:
{
uint8_t v_x_169__boxed_5048_; lean_object* v_res_5049_; 
v_x_169__boxed_5048_ = lean_unbox(v_x_5046_);
v_res_5049_ = l_Lean_Parser_instReprLeadingIdentBehavior_repr(v_x_169__boxed_5048_, v_prec_5047_);
lean_dec(v_prec_5047_);
return v_res_5049_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__0(void){
_start:
{
lean_object* v___x_5052_; 
v___x_5052_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_5052_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__1(void){
_start:
{
lean_object* v___x_5053_; lean_object* v___x_5054_; 
v___x_5053_ = lean_obj_once(&l_Lean_Parser_instInhabitedParserCategory_default___closed__0, &l_Lean_Parser_instInhabitedParserCategory_default___closed__0_once, _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__0);
v___x_5054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5054_, 0, v___x_5053_);
return v___x_5054_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__2(void){
_start:
{
uint8_t v___x_5055_; lean_object* v___x_5056_; lean_object* v___x_5057_; lean_object* v___x_5058_; lean_object* v___x_5059_; 
v___x_5055_ = 0;
v___x_5056_ = ((lean_object*)(l_Lean_Parser_instInhabitedPrattParsingTables___closed__0));
v___x_5057_ = lean_obj_once(&l_Lean_Parser_instInhabitedParserCategory_default___closed__1, &l_Lean_Parser_instInhabitedParserCategory_default___closed__1_once, _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__1);
v___x_5058_ = lean_box(0);
v___x_5059_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_5059_, 0, v___x_5058_);
lean_ctor_set(v___x_5059_, 1, v___x_5057_);
lean_ctor_set(v___x_5059_, 2, v___x_5056_);
lean_ctor_set_uint8(v___x_5059_, sizeof(void*)*3, v___x_5055_);
return v___x_5059_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default(void){
_start:
{
lean_object* v___x_5060_; 
v___x_5060_ = lean_obj_once(&l_Lean_Parser_instInhabitedParserCategory_default___closed__2, &l_Lean_Parser_instInhabitedParserCategory_default___closed__2_once, _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__2);
return v___x_5060_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory(void){
_start:
{
lean_object* v___x_5061_; 
v___x_5061_ = l_Lean_Parser_instInhabitedParserCategory_default;
return v___x_5061_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___redArg(lean_object* v_map_5062_, lean_object* v_c_5063_, lean_object* v_s_5064_, uint8_t v_behavior_5065_){
_start:
{
lean_object* v___x_5066_; lean_object* v_fst_5067_; lean_object* v_snd_5068_; lean_object* v___x_5070_; uint8_t v_isShared_5071_; uint8_t v_isSharedCheck_5110_; 
v___x_5066_ = l_Lean_Parser_peekToken(v_c_5063_, v_s_5064_);
v_fst_5067_ = lean_ctor_get(v___x_5066_, 0);
v_snd_5068_ = lean_ctor_get(v___x_5066_, 1);
v_isSharedCheck_5110_ = !lean_is_exclusive(v___x_5066_);
if (v_isSharedCheck_5110_ == 0)
{
v___x_5070_ = v___x_5066_;
v_isShared_5071_ = v_isSharedCheck_5110_;
goto v_resetjp_5069_;
}
else
{
lean_inc(v_snd_5068_);
lean_inc(v_fst_5067_);
lean_dec(v___x_5066_);
v___x_5070_ = lean_box(0);
v_isShared_5071_ = v_isSharedCheck_5110_;
goto v_resetjp_5069_;
}
v_resetjp_5069_:
{
lean_object* v_n_5073_; 
if (lean_obj_tag(v_snd_5068_) == 0)
{
lean_object* v_a_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; 
lean_del_object(v___x_5070_);
lean_dec(v_fst_5067_);
v_a_5085_ = lean_ctor_get(v_snd_5068_, 0);
lean_inc(v_a_5085_);
lean_dec_ref_known(v_snd_5068_, 1);
v___x_5086_ = lean_box(0);
v___x_5087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5087_, 0, v_a_5085_);
lean_ctor_set(v___x_5087_, 1, v___x_5086_);
return v___x_5087_;
}
else
{
lean_object* v_a_5088_; 
v_a_5088_ = lean_ctor_get(v_snd_5068_, 0);
lean_inc(v_a_5088_);
lean_dec_ref_known(v_snd_5068_, 1);
switch(lean_obj_tag(v_a_5088_))
{
case 2:
{
lean_object* v_val_5089_; lean_object* v___x_5090_; lean_object* v___x_5091_; 
v_val_5089_ = lean_ctor_get(v_a_5088_, 1);
lean_inc_ref(v_val_5089_);
lean_dec_ref_known(v_a_5088_, 2);
v___x_5090_ = lean_box(0);
v___x_5091_ = l_Lean_Name_str___override(v___x_5090_, v_val_5089_);
v_n_5073_ = v___x_5091_;
goto v___jp_5072_;
}
case 3:
{
switch(v_behavior_5065_)
{
case 0:
{
lean_dec_ref_known(v_a_5088_, 4);
goto v___jp_5083_;
}
case 1:
{
lean_object* v_val_5092_; lean_object* v___x_5093_; 
v_val_5092_ = lean_ctor_get(v_a_5088_, 2);
lean_inc(v_val_5092_);
lean_dec_ref_known(v_a_5088_, 4);
v___x_5093_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5062_, v_val_5092_);
lean_dec(v_val_5092_);
if (!lean_is_scalar(v___x_5093_))
{
lean_object* v_val_5094_; lean_object* v___x_5095_; 
lean_del_object(v___x_5070_);
v_val_5094_ = lean_ctor_get(v___x_5093_, 0);
lean_inc(v_val_5094_);
lean_dec_ref_known(v___x_5093_, 1);
v___x_5095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5095_, 0, v_fst_5067_);
lean_ctor_set(v___x_5095_, 1, v_val_5094_);
return v___x_5095_;
}
else
{
goto v___jp_5083_;
}
}
case 2:
{
lean_object* v_val_5096_; lean_object* v___x_5097_; 
v_val_5096_ = lean_ctor_get(v_a_5088_, 2);
lean_inc(v_val_5096_);
lean_dec_ref_known(v_a_5088_, 4);
v___x_5097_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5062_, v_val_5096_);
if (!lean_is_scalar(v___x_5097_))
{
lean_object* v_val_5098_; lean_object* v___x_5099_; uint8_t v___x_5100_; 
lean_del_object(v___x_5070_);
v_val_5098_ = lean_ctor_get(v___x_5097_, 0);
lean_inc(v_val_5098_);
lean_dec_ref_known(v___x_5097_, 1);
v___x_5099_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v___x_5100_ = lean_name_eq(v_val_5096_, v___x_5099_);
lean_dec(v_val_5096_);
if (v___x_5100_ == 0)
{
lean_object* v___x_5101_; 
v___x_5101_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5062_, v___x_5099_);
if (lean_obj_tag(v___x_5101_) == 1)
{
lean_object* v_val_5102_; lean_object* v___x_5103_; lean_object* v___x_5104_; 
v_val_5102_ = lean_ctor_get(v___x_5101_, 0);
lean_inc(v_val_5102_);
lean_dec_ref_known(v___x_5101_, 1);
v___x_5103_ = l_List_appendTR___redArg(v_val_5098_, v_val_5102_);
v___x_5104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5104_, 0, v_fst_5067_);
lean_ctor_set(v___x_5104_, 1, v___x_5103_);
return v___x_5104_;
}
else
{
lean_object* v___x_5105_; 
lean_dec(v___x_5101_);
v___x_5105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5105_, 0, v_fst_5067_);
lean_ctor_set(v___x_5105_, 1, v_val_5098_);
return v___x_5105_;
}
}
else
{
lean_object* v___x_5106_; 
v___x_5106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5106_, 0, v_fst_5067_);
lean_ctor_set(v___x_5106_, 1, v_val_5098_);
return v___x_5106_;
}
}
else
{
lean_dec(v_val_5096_);
goto v___jp_5083_;
}
}
default: LEAN_UNREACHABLE();
}
}
case 1:
{
lean_object* v_kind_5107_; 
v_kind_5107_ = lean_ctor_get(v_a_5088_, 1);
lean_inc(v_kind_5107_);
lean_dec_ref_known(v_a_5088_, 3);
v_n_5073_ = v_kind_5107_;
goto v___jp_5072_;
}
default: 
{
lean_object* v___x_5108_; lean_object* v___x_5109_; 
lean_dec(v_a_5088_);
lean_del_object(v___x_5070_);
v___x_5108_ = lean_box(0);
v___x_5109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5109_, 0, v_fst_5067_);
lean_ctor_set(v___x_5109_, 1, v___x_5108_);
return v___x_5109_;
}
}
}
v___jp_5072_:
{
lean_object* v___x_5074_; 
v___x_5074_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5062_, v_n_5073_);
lean_dec(v_n_5073_);
if (lean_obj_tag(v___x_5074_) == 1)
{
lean_object* v_val_5075_; lean_object* v___x_5077_; 
v_val_5075_ = lean_ctor_get(v___x_5074_, 0);
lean_inc(v_val_5075_);
lean_dec_ref_known(v___x_5074_, 1);
if (v_isShared_5071_ == 0)
{
lean_ctor_set(v___x_5070_, 1, v_val_5075_);
v___x_5077_ = v___x_5070_;
goto v_reusejp_5076_;
}
else
{
lean_object* v_reuseFailAlloc_5078_; 
v_reuseFailAlloc_5078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5078_, 0, v_fst_5067_);
lean_ctor_set(v_reuseFailAlloc_5078_, 1, v_val_5075_);
v___x_5077_ = v_reuseFailAlloc_5078_;
goto v_reusejp_5076_;
}
v_reusejp_5076_:
{
return v___x_5077_;
}
}
else
{
lean_object* v___x_5079_; lean_object* v___x_5081_; 
lean_dec(v___x_5074_);
v___x_5079_ = lean_box(0);
if (v_isShared_5071_ == 0)
{
lean_ctor_set(v___x_5070_, 1, v___x_5079_);
v___x_5081_ = v___x_5070_;
goto v_reusejp_5080_;
}
else
{
lean_object* v_reuseFailAlloc_5082_; 
v_reuseFailAlloc_5082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5082_, 0, v_fst_5067_);
lean_ctor_set(v_reuseFailAlloc_5082_, 1, v___x_5079_);
v___x_5081_ = v_reuseFailAlloc_5082_;
goto v_reusejp_5080_;
}
v_reusejp_5080_:
{
return v___x_5081_;
}
}
}
v___jp_5083_:
{
lean_object* v___x_5084_; 
v___x_5084_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v_n_5073_ = v___x_5084_;
goto v___jp_5072_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___redArg___boxed(lean_object* v_map_5111_, lean_object* v_c_5112_, lean_object* v_s_5113_, lean_object* v_behavior_5114_){
_start:
{
uint8_t v_behavior_boxed_5115_; lean_object* v_res_5116_; 
v_behavior_boxed_5115_ = lean_unbox(v_behavior_5114_);
v_res_5116_ = l_Lean_Parser_indexed___redArg(v_map_5111_, v_c_5112_, v_s_5113_, v_behavior_boxed_5115_);
lean_dec(v_map_5111_);
return v_res_5116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed(lean_object* v_00_u03b1_5117_, lean_object* v_map_5118_, lean_object* v_c_5119_, lean_object* v_s_5120_, uint8_t v_behavior_5121_){
_start:
{
lean_object* v___x_5122_; 
v___x_5122_ = l_Lean_Parser_indexed___redArg(v_map_5118_, v_c_5119_, v_s_5120_, v_behavior_5121_);
return v___x_5122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___boxed(lean_object* v_00_u03b1_5123_, lean_object* v_map_5124_, lean_object* v_c_5125_, lean_object* v_s_5126_, lean_object* v_behavior_5127_){
_start:
{
uint8_t v_behavior_boxed_5128_; lean_object* v_res_5129_; 
v_behavior_boxed_5128_ = lean_unbox(v_behavior_5127_);
v_res_5129_ = l_Lean_Parser_indexed(v_00_u03b1_5123_, v_map_5124_, v_c_5125_, v_s_5126_, v_behavior_boxed_5128_);
lean_dec(v_map_5124_);
return v_res_5129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_(lean_object* v_x_5130_, lean_object* v___y_5131_, lean_object* v___y_5132_){
_start:
{
lean_object* v___x_5133_; 
v___x_5133_ = l_Lean_Parser_whitespace(v___y_5131_, v___y_5132_);
return v___x_5133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed(lean_object* v_x_5134_, lean_object* v___y_5135_, lean_object* v___y_5136_){
_start:
{
lean_object* v_res_5137_; 
v_res_5137_ = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_(v_x_5134_, v___y_5135_, v___y_5136_);
lean_dec(v_x_5134_);
return v_res_5137_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5140_; lean_object* v___x_5141_; uint8_t v_tag_5142_; 
v___f_5140_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_));
v___x_5141_ = lean_st_mk_ref(v___f_5140_);
v_tag_5142_ = 0;
struct lean_results_1 _res = {v___x_5141_, v_tag_5142_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed(lean_object* v_a_5143_){
_start:
{
lean_object* v_res_5144_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_();
v_res_5144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5144_, 0, _res.v0);
}
return v_res_5144_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(lean_object* v___x_5145_){
_start:
{
lean_object* v___x_5147_; uint8_t v_tag_5148_; 
v___x_5147_ = lean_st_ref_get(v___x_5145_);
v_tag_5148_ = 0;
struct lean_results_1 _res = {v___x_5147_, v_tag_5148_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed(lean_object* v___x_5149_, lean_object* v___y_5150_){
_start:
{
lean_object* v_res_5151_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(v___x_5149_);
v_res_5151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5151_, 0, _res.v0);
}
lean_dec(v___x_5149_);
return v_res_5151_;
}
}
static lean_object* _init_l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5152_; lean_object* v___f_5153_; 
v___x_5152_ = l_Lean_Parser_categoryParserFnRef;
v___f_5153_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_5153_, 0, v___x_5152_);
return v___f_5153_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5160_; lean_object* v___x_5161_; lean_object* v___x_5162_; lean_object* v___x_5163_; uint8_t v___x_5164_; 
v___f_5160_ = lean_obj_once(&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_, &l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_);
v___x_5161_ = lean_box(0);
v___x_5162_ = lean_box(2);
v___x_5163_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_));
v___x_5164_ = 0;
return l_Lean_registerEnvExtension___redArg(v___f_5160_, v___x_5161_, v___x_5162_, v___x_5163_, v___x_5164_, v___x_5164_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed(lean_object* v_a_5167_){
_start:
{
lean_object* v_res_5168_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_();
v_res_5168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5168_, 0, _res.v0);
}
return v_res_5168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn___lam__0(lean_object* v_a_5169_, lean_object* v___y_5170_, lean_object* v___y_5171_){
_start:
{
lean_object* v___x_5172_; 
v___x_5172_ = l_Lean_Parser_instInhabitedParserFn___lam__0(v___y_5170_, v___y_5171_);
return v___x_5172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn___lam__0___boxed(lean_object* v_a_5173_, lean_object* v___y_5174_, lean_object* v___y_5175_){
_start:
{
lean_object* v_res_5176_; 
v_res_5176_ = l_Lean_Parser_categoryParserFn___lam__0(v_a_5173_, v___y_5174_, v___y_5175_);
lean_dec_ref(v___y_5175_);
lean_dec_ref(v___y_5174_);
lean_dec(v_a_5173_);
return v_res_5176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn(lean_object* v_catName_5180_, lean_object* v_ctx_5181_, lean_object* v_s_5182_){
_start:
{
lean_object* v_toParserModuleContext_5183_; lean_object* v_env_5184_; lean_object* v___x_5185_; lean_object* v_asyncMode_5186_; lean_object* v___f_5187_; lean_object* v___x_5188_; uint8_t v___x_5189_; lean_object* v___x_21__overap_5190_; lean_object* v___x_5191_; 
v_toParserModuleContext_5183_ = lean_ctor_get(v_ctx_5181_, 1);
v_env_5184_ = lean_ctor_get(v_toParserModuleContext_5183_, 0);
v___x_5185_ = l_Lean_Parser_categoryParserFnExtension;
v_asyncMode_5186_ = lean_ctor_get(v___x_5185_, 2);
v___f_5187_ = ((lean_object*)(l_Lean_Parser_categoryParserFn___closed__1));
v___x_5188_ = lean_box(0);
v___x_5189_ = 0;
v___x_21__overap_5190_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___f_5187_, v___x_5185_, v_env_5184_, v_asyncMode_5186_, v___x_5188_, v___x_5189_);
v___x_5191_ = lean_apply_3(v___x_21__overap_5190_, v_catName_5180_, v_ctx_5181_, v_s_5182_);
return v___x_5191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParser___lam__0(lean_object* v_prec_5192_, lean_object* v_x_5193_){
_start:
{
lean_object* v_quotDepth_5194_; uint8_t v_suppressInsideQuot_5195_; lean_object* v_savedPos_x3f_5196_; lean_object* v_forbiddenTks_5197_; lean_object* v___x_5199_; uint8_t v_isShared_5200_; uint8_t v_isSharedCheck_5204_; 
v_quotDepth_5194_ = lean_ctor_get(v_x_5193_, 1);
v_suppressInsideQuot_5195_ = lean_ctor_get_uint8(v_x_5193_, sizeof(void*)*4);
v_savedPos_x3f_5196_ = lean_ctor_get(v_x_5193_, 2);
v_forbiddenTks_5197_ = lean_ctor_get(v_x_5193_, 3);
v_isSharedCheck_5204_ = !lean_is_exclusive(v_x_5193_);
if (v_isSharedCheck_5204_ == 0)
{
lean_object* v_unused_5205_; 
v_unused_5205_ = lean_ctor_get(v_x_5193_, 0);
lean_dec(v_unused_5205_);
v___x_5199_ = v_x_5193_;
v_isShared_5200_ = v_isSharedCheck_5204_;
goto v_resetjp_5198_;
}
else
{
lean_inc(v_forbiddenTks_5197_);
lean_inc(v_savedPos_x3f_5196_);
lean_inc(v_quotDepth_5194_);
lean_dec(v_x_5193_);
v___x_5199_ = lean_box(0);
v_isShared_5200_ = v_isSharedCheck_5204_;
goto v_resetjp_5198_;
}
v_resetjp_5198_:
{
lean_object* v___x_5202_; 
if (v_isShared_5200_ == 0)
{
lean_ctor_set(v___x_5199_, 0, v_prec_5192_);
v___x_5202_ = v___x_5199_;
goto v_reusejp_5201_;
}
else
{
lean_object* v_reuseFailAlloc_5203_; 
v_reuseFailAlloc_5203_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_5203_, 0, v_prec_5192_);
lean_ctor_set(v_reuseFailAlloc_5203_, 1, v_quotDepth_5194_);
lean_ctor_set(v_reuseFailAlloc_5203_, 2, v_savedPos_x3f_5196_);
lean_ctor_set(v_reuseFailAlloc_5203_, 3, v_forbiddenTks_5197_);
lean_ctor_set_uint8(v_reuseFailAlloc_5203_, sizeof(void*)*4, v_suppressInsideQuot_5195_);
v___x_5202_ = v_reuseFailAlloc_5203_;
goto v_reusejp_5201_;
}
v_reusejp_5201_:
{
return v___x_5202_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParser(lean_object* v_catName_5206_, lean_object* v_prec_5207_){
_start:
{
lean_object* v___f_5208_; lean_object* v___x_5209_; lean_object* v___x_5210_; lean_object* v___x_5211_; lean_object* v___x_5212_; lean_object* v___x_5213_; 
v___f_5208_ = lean_alloc_closure((void*)(l_Lean_Parser_categoryParser___lam__0), 2, 1);
lean_closure_set(v___f_5208_, 0, v_prec_5207_);
v___x_5209_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
lean_inc(v_catName_5206_);
v___x_5210_ = lean_alloc_closure((void*)(l_Lean_Parser_categoryParserFn), 3, 1);
lean_closure_set(v___x_5210_, 0, v_catName_5206_);
v___x_5211_ = lean_alloc_closure((void*)(l_Lean_Parser_withCacheFn), 4, 2);
lean_closure_set(v___x_5211_, 0, v_catName_5206_);
lean_closure_set(v___x_5211_, 1, v___x_5210_);
v___x_5212_ = lean_alloc_closure((void*)(l_Lean_Parser_adaptCacheableContextFn), 4, 2);
lean_closure_set(v___x_5212_, 0, v___f_5208_);
lean_closure_set(v___x_5212_, 1, v___x_5211_);
v___x_5213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5213_, 0, v___x_5209_);
lean_ctor_set(v___x_5213_, 1, v___x_5212_);
return v___x_5213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_termParser(lean_object* v_prec_5217_){
_start:
{
lean_object* v___x_5218_; lean_object* v___x_5219_; 
v___x_5218_ = ((lean_object*)(l_Lean_Parser_termParser___closed__1));
v___x_5219_ = l_Lean_Parser_categoryParser(v___x_5218_, v_prec_5217_);
return v___x_5219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoImmediateColon___lam__0(lean_object* v_c_5221_, lean_object* v_s_5222_){
_start:
{
lean_object* v_stxStack_5223_; lean_object* v_pos_5224_; lean_object* v_prev_5225_; uint8_t v___x_5226_; 
v_stxStack_5223_ = lean_ctor_get(v_s_5222_, 0);
v_pos_5224_ = lean_ctor_get(v_s_5222_, 2);
v_prev_5225_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5223_);
v___x_5226_ = l_Lean_Parser_checkTailNoWs(v_prev_5225_);
lean_dec(v_prev_5225_);
if (v___x_5226_ == 0)
{
return v_s_5222_;
}
else
{
lean_object* v_toInputContext_5227_; uint8_t v___x_5228_; 
v_toInputContext_5227_ = lean_ctor_get(v_c_5221_, 0);
v___x_5228_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_5227_, v_pos_5224_);
if (v___x_5228_ == 0)
{
lean_object* v_inputString_5229_; uint32_t v_curr_5230_; uint32_t v___x_5231_; uint8_t v___x_5232_; 
v_inputString_5229_ = lean_ctor_get(v_toInputContext_5227_, 0);
v_curr_5230_ = lean_string_utf8_get_fast(v_inputString_5229_, v_pos_5224_);
v___x_5231_ = 58;
v___x_5232_ = lean_uint32_dec_eq(v_curr_5230_, v___x_5231_);
if (v___x_5232_ == 0)
{
return v_s_5222_;
}
else
{
lean_object* v___x_5233_; lean_object* v___x_5234_; lean_object* v___x_5235_; 
v___x_5233_ = ((lean_object*)(l_Lean_Parser_checkNoImmediateColon___lam__0___closed__0));
v___x_5234_ = lean_box(0);
v___x_5235_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5222_, v___x_5233_, v___x_5234_, v___x_5232_);
return v___x_5235_;
}
}
else
{
return v_s_5222_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoImmediateColon___lam__0___boxed(lean_object* v_c_5236_, lean_object* v_s_5237_){
_start:
{
lean_object* v_res_5238_; 
v_res_5238_ = l_Lean_Parser_checkNoImmediateColon___lam__0(v_c_5236_, v_s_5237_);
lean_dec_ref(v_c_5236_);
return v_res_5238_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1(){
_start:
{
lean_object* v___x_5251_; lean_object* v___x_5252_; 
v___x_5251_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__1));
v___x_5252_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_5251_, v___x_5252_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___boxed(lean_object* v_a_5255_){
_start:
{
lean_object* v_res_5256_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1();
v_res_5256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5256_, 0, _res.v0);
}
return v_res_5256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setExpectedFn(lean_object* v_expected_5257_, lean_object* v_p_5258_, lean_object* v_c_5259_, lean_object* v_s_5260_){
_start:
{
lean_object* v___x_5261_; lean_object* v_errorMsg_5262_; 
v___x_5261_ = lean_apply_2(v_p_5258_, v_c_5259_, v_s_5260_);
v_errorMsg_5262_ = lean_ctor_get(v___x_5261_, 4);
lean_inc(v_errorMsg_5262_);
if (lean_obj_tag(v_errorMsg_5262_) == 1)
{
lean_object* v_val_5263_; lean_object* v___x_5265_; uint8_t v_isShared_5266_; uint8_t v_isSharedCheck_5293_; 
v_val_5263_ = lean_ctor_get(v_errorMsg_5262_, 0);
v_isSharedCheck_5293_ = !lean_is_exclusive(v_errorMsg_5262_);
if (v_isSharedCheck_5293_ == 0)
{
v___x_5265_ = v_errorMsg_5262_;
v_isShared_5266_ = v_isSharedCheck_5293_;
goto v_resetjp_5264_;
}
else
{
lean_inc(v_val_5263_);
lean_dec(v_errorMsg_5262_);
v___x_5265_ = lean_box(0);
v_isShared_5266_ = v_isSharedCheck_5293_;
goto v_resetjp_5264_;
}
v_resetjp_5264_:
{
lean_object* v_stxStack_5267_; lean_object* v_lhsPrec_5268_; lean_object* v_pos_5269_; lean_object* v_cache_5270_; lean_object* v_recoveredErrors_5271_; lean_object* v___x_5273_; uint8_t v_isShared_5274_; uint8_t v_isSharedCheck_5291_; 
v_stxStack_5267_ = lean_ctor_get(v___x_5261_, 0);
v_lhsPrec_5268_ = lean_ctor_get(v___x_5261_, 1);
v_pos_5269_ = lean_ctor_get(v___x_5261_, 2);
v_cache_5270_ = lean_ctor_get(v___x_5261_, 3);
v_recoveredErrors_5271_ = lean_ctor_get(v___x_5261_, 5);
v_isSharedCheck_5291_ = !lean_is_exclusive(v___x_5261_);
if (v_isSharedCheck_5291_ == 0)
{
lean_object* v_unused_5292_; 
v_unused_5292_ = lean_ctor_get(v___x_5261_, 4);
lean_dec(v_unused_5292_);
v___x_5273_ = v___x_5261_;
v_isShared_5274_ = v_isSharedCheck_5291_;
goto v_resetjp_5272_;
}
else
{
lean_inc(v_recoveredErrors_5271_);
lean_inc(v_cache_5270_);
lean_inc(v_pos_5269_);
lean_inc(v_lhsPrec_5268_);
lean_inc(v_stxStack_5267_);
lean_dec(v___x_5261_);
v___x_5273_ = lean_box(0);
v_isShared_5274_ = v_isSharedCheck_5291_;
goto v_resetjp_5272_;
}
v_resetjp_5272_:
{
lean_object* v_unexpectedTk_5275_; lean_object* v_unexpected_5276_; lean_object* v___x_5278_; uint8_t v_isShared_5279_; uint8_t v_isSharedCheck_5289_; 
v_unexpectedTk_5275_ = lean_ctor_get(v_val_5263_, 0);
v_unexpected_5276_ = lean_ctor_get(v_val_5263_, 1);
v_isSharedCheck_5289_ = !lean_is_exclusive(v_val_5263_);
if (v_isSharedCheck_5289_ == 0)
{
lean_object* v_unused_5290_; 
v_unused_5290_ = lean_ctor_get(v_val_5263_, 2);
lean_dec(v_unused_5290_);
v___x_5278_ = v_val_5263_;
v_isShared_5279_ = v_isSharedCheck_5289_;
goto v_resetjp_5277_;
}
else
{
lean_inc(v_unexpected_5276_);
lean_inc(v_unexpectedTk_5275_);
lean_dec(v_val_5263_);
v___x_5278_ = lean_box(0);
v_isShared_5279_ = v_isSharedCheck_5289_;
goto v_resetjp_5277_;
}
v_resetjp_5277_:
{
lean_object* v___x_5281_; 
if (v_isShared_5279_ == 0)
{
lean_ctor_set(v___x_5278_, 2, v_expected_5257_);
v___x_5281_ = v___x_5278_;
goto v_reusejp_5280_;
}
else
{
lean_object* v_reuseFailAlloc_5288_; 
v_reuseFailAlloc_5288_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5288_, 0, v_unexpectedTk_5275_);
lean_ctor_set(v_reuseFailAlloc_5288_, 1, v_unexpected_5276_);
lean_ctor_set(v_reuseFailAlloc_5288_, 2, v_expected_5257_);
v___x_5281_ = v_reuseFailAlloc_5288_;
goto v_reusejp_5280_;
}
v_reusejp_5280_:
{
lean_object* v___x_5283_; 
if (v_isShared_5266_ == 0)
{
lean_ctor_set(v___x_5265_, 0, v___x_5281_);
v___x_5283_ = v___x_5265_;
goto v_reusejp_5282_;
}
else
{
lean_object* v_reuseFailAlloc_5287_; 
v_reuseFailAlloc_5287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5287_, 0, v___x_5281_);
v___x_5283_ = v_reuseFailAlloc_5287_;
goto v_reusejp_5282_;
}
v_reusejp_5282_:
{
lean_object* v___x_5285_; 
if (v_isShared_5274_ == 0)
{
lean_ctor_set(v___x_5273_, 4, v___x_5283_);
v___x_5285_ = v___x_5273_;
goto v_reusejp_5284_;
}
else
{
lean_object* v_reuseFailAlloc_5286_; 
v_reuseFailAlloc_5286_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5286_, 0, v_stxStack_5267_);
lean_ctor_set(v_reuseFailAlloc_5286_, 1, v_lhsPrec_5268_);
lean_ctor_set(v_reuseFailAlloc_5286_, 2, v_pos_5269_);
lean_ctor_set(v_reuseFailAlloc_5286_, 3, v_cache_5270_);
lean_ctor_set(v_reuseFailAlloc_5286_, 4, v___x_5283_);
lean_ctor_set(v_reuseFailAlloc_5286_, 5, v_recoveredErrors_5271_);
v___x_5285_ = v_reuseFailAlloc_5286_;
goto v_reusejp_5284_;
}
v_reusejp_5284_:
{
return v___x_5285_;
}
}
}
}
}
}
}
else
{
lean_dec(v_errorMsg_5262_);
lean_dec(v_expected_5257_);
return v___x_5261_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setExpected(lean_object* v_expected_5294_, lean_object* v_p_5295_){
_start:
{
lean_object* v_info_5296_; lean_object* v_fn_5297_; lean_object* v___x_5299_; uint8_t v_isShared_5300_; uint8_t v_isSharedCheck_5305_; 
v_info_5296_ = lean_ctor_get(v_p_5295_, 0);
v_fn_5297_ = lean_ctor_get(v_p_5295_, 1);
v_isSharedCheck_5305_ = !lean_is_exclusive(v_p_5295_);
if (v_isSharedCheck_5305_ == 0)
{
v___x_5299_ = v_p_5295_;
v_isShared_5300_ = v_isSharedCheck_5305_;
goto v_resetjp_5298_;
}
else
{
lean_inc(v_fn_5297_);
lean_inc(v_info_5296_);
lean_dec(v_p_5295_);
v___x_5299_ = lean_box(0);
v_isShared_5300_ = v_isSharedCheck_5305_;
goto v_resetjp_5298_;
}
v_resetjp_5298_:
{
lean_object* v___x_5301_; lean_object* v___x_5303_; 
v___x_5301_ = lean_alloc_closure((void*)(l_Lean_Parser_setExpectedFn), 4, 2);
lean_closure_set(v___x_5301_, 0, v_expected_5294_);
lean_closure_set(v___x_5301_, 1, v_fn_5297_);
if (v_isShared_5300_ == 0)
{
lean_ctor_set(v___x_5299_, 1, v___x_5301_);
v___x_5303_ = v___x_5299_;
goto v_reusejp_5302_;
}
else
{
lean_object* v_reuseFailAlloc_5304_; 
v_reuseFailAlloc_5304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5304_, 0, v_info_5296_);
lean_ctor_set(v_reuseFailAlloc_5304_, 1, v___x_5301_);
v___x_5303_ = v_reuseFailAlloc_5304_;
goto v_reusejp_5302_;
}
v_reusejp_5302_:
{
return v___x_5303_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_pushNone___lam__0(lean_object* v_x_5306_, lean_object* v_s_5307_){
_start:
{
lean_object* v___x_5308_; lean_object* v___x_5309_; 
v___x_5308_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__12));
v___x_5309_ = l_Lean_Parser_ParserState_pushSyntax(v_s_5307_, v___x_5308_);
return v___x_5309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_pushNone___lam__0___boxed(lean_object* v_x_5310_, lean_object* v_s_5311_){
_start:
{
lean_object* v_res_5312_; 
v_res_5312_ = l_Lean_Parser_pushNone___lam__0(v_x_5310_, v_s_5311_);
lean_dec_ref(v_x_5310_);
return v_res_5312_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__3(void){
_start:
{
lean_object* v___x_5322_; lean_object* v___x_5323_; 
v___x_5322_ = ((lean_object*)(l_Lean_Parser_antiquotNestedExpr___closed__2));
v___x_5323_ = l_Lean_Parser_symbolNoAntiquot(v___x_5322_);
return v___x_5323_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__4(void){
_start:
{
lean_object* v___x_5324_; lean_object* v___x_5325_; 
v___x_5324_ = lean_unsigned_to_nat(0u);
v___x_5325_ = l_Lean_Parser_termParser(v___x_5324_);
return v___x_5325_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__5(void){
_start:
{
lean_object* v___x_5326_; lean_object* v___x_5327_; 
v___x_5326_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__4, &l_Lean_Parser_antiquotNestedExpr___closed__4_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__4);
v___x_5327_ = l_Lean_Parser_decQuotDepth(v___x_5326_);
return v___x_5327_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__6(void){
_start:
{
lean_object* v___x_5328_; lean_object* v___x_5329_; 
v___x_5328_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__6));
v___x_5329_ = l_Lean_Parser_symbolNoAntiquot(v___x_5328_);
return v___x_5329_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__7(void){
_start:
{
lean_object* v___x_5330_; lean_object* v___x_5331_; lean_object* v___x_5332_; 
v___x_5330_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__6, &l_Lean_Parser_antiquotNestedExpr___closed__6_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__6);
v___x_5331_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__5, &l_Lean_Parser_antiquotNestedExpr___closed__5_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__5);
v___x_5332_ = l_Lean_Parser_andthen(v___x_5331_, v___x_5330_);
return v___x_5332_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__8(void){
_start:
{
lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; 
v___x_5333_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__7, &l_Lean_Parser_antiquotNestedExpr___closed__7_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__7);
v___x_5334_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__3, &l_Lean_Parser_antiquotNestedExpr___closed__3_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__3);
v___x_5335_ = l_Lean_Parser_andthen(v___x_5334_, v___x_5333_);
return v___x_5335_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__9(void){
_start:
{
lean_object* v___x_5336_; lean_object* v___x_5337_; lean_object* v___x_5338_; 
v___x_5336_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__8, &l_Lean_Parser_antiquotNestedExpr___closed__8_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__8);
v___x_5337_ = ((lean_object*)(l_Lean_Parser_antiquotNestedExpr___closed__1));
v___x_5338_ = l_Lean_Parser_node(v___x_5337_, v___x_5336_);
return v___x_5338_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr(void){
_start:
{
lean_object* v___x_5339_; 
v___x_5339_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__9, &l_Lean_Parser_antiquotNestedExpr___closed__9_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__9);
return v___x_5339_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr___closed__1(void){
_start:
{
lean_object* v___x_5341_; lean_object* v___x_5342_; 
v___x_5341_ = ((lean_object*)(l_Lean_Parser_antiquotExpr___closed__0));
v___x_5342_ = l_Lean_Parser_symbolNoAntiquot(v___x_5341_);
return v___x_5342_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr___closed__2(void){
_start:
{
lean_object* v___x_5343_; lean_object* v___x_5344_; lean_object* v___x_5345_; 
v___x_5343_ = l_Lean_Parser_antiquotNestedExpr;
v___x_5344_ = lean_obj_once(&l_Lean_Parser_antiquotExpr___closed__1, &l_Lean_Parser_antiquotExpr___closed__1_once, _init_l_Lean_Parser_antiquotExpr___closed__1);
v___x_5345_ = l_Lean_Parser_orelse(v___x_5344_, v___x_5343_);
return v___x_5345_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr___closed__3(void){
_start:
{
lean_object* v___x_5346_; lean_object* v___x_5347_; lean_object* v___x_5348_; 
v___x_5346_ = lean_obj_once(&l_Lean_Parser_antiquotExpr___closed__2, &l_Lean_Parser_antiquotExpr___closed__2_once, _init_l_Lean_Parser_antiquotExpr___closed__2);
v___x_5347_ = l_Lean_Parser_identNoAntiquot;
v___x_5348_ = l_Lean_Parser_orelse(v___x_5347_, v___x_5346_);
return v___x_5348_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr(void){
_start:
{
lean_object* v___x_5349_; 
v___x_5349_ = lean_obj_once(&l_Lean_Parser_antiquotExpr___closed__3, &l_Lean_Parser_antiquotExpr___closed__3_once, _init_l_Lean_Parser_antiquotExpr___closed__3);
return v___x_5349_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__1(void){
_start:
{
lean_object* v___x_5351_; lean_object* v___x_5352_; 
v___x_5351_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__0));
v___x_5352_ = l_Lean_Parser_checkNoWsBefore(v___x_5351_);
return v___x_5352_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__3(void){
_start:
{
lean_object* v___x_5354_; lean_object* v___x_5355_; 
v___x_5354_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__2));
v___x_5355_ = l_Lean_Parser_symbolNoAntiquot(v___x_5354_);
return v___x_5355_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__5(void){
_start:
{
lean_object* v___x_5357_; lean_object* v___x_5358_; 
v___x_5357_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__4));
v___x_5358_ = l_Lean_Parser_symbolNoAntiquot(v___x_5357_);
return v___x_5358_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__6(void){
_start:
{
lean_object* v___x_5359_; lean_object* v___x_5360_; lean_object* v___x_5361_; 
v___x_5359_ = l_Lean_Parser_antiquotExpr;
v___x_5360_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__1, &l_Lean_Parser_tokenAntiquotFn___closed__1_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__1);
v___x_5361_ = l_Lean_Parser_andthen(v___x_5360_, v___x_5359_);
return v___x_5361_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__7(void){
_start:
{
lean_object* v___x_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; 
v___x_5362_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__6, &l_Lean_Parser_tokenAntiquotFn___closed__6_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__6);
v___x_5363_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__5, &l_Lean_Parser_tokenAntiquotFn___closed__5_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__5);
v___x_5364_ = l_Lean_Parser_andthen(v___x_5363_, v___x_5362_);
return v___x_5364_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__8(void){
_start:
{
lean_object* v___x_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; 
v___x_5365_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__7, &l_Lean_Parser_tokenAntiquotFn___closed__7_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__7);
v___x_5366_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__3, &l_Lean_Parser_tokenAntiquotFn___closed__3_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__3);
v___x_5367_ = l_Lean_Parser_andthen(v___x_5366_, v___x_5365_);
return v___x_5367_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__9(void){
_start:
{
lean_object* v___x_5368_; lean_object* v___x_5369_; lean_object* v___x_5370_; 
v___x_5368_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__8, &l_Lean_Parser_tokenAntiquotFn___closed__8_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__8);
v___x_5369_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__1, &l_Lean_Parser_tokenAntiquotFn___closed__1_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__1);
v___x_5370_ = l_Lean_Parser_andthen(v___x_5369_, v___x_5368_);
return v___x_5370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenAntiquotFn(lean_object* v_c_5374_, lean_object* v_s_5375_){
_start:
{
lean_object* v_pos_5376_; lean_object* v_errorMsg_5377_; lean_object* v___x_5378_; uint8_t v___x_5379_; 
v_pos_5376_ = lean_ctor_get(v_s_5375_, 2);
v_errorMsg_5377_ = lean_ctor_get(v_s_5375_, 4);
v___x_5378_ = lean_box(0);
v___x_5379_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5377_, v___x_5378_);
if (v___x_5379_ == 0)
{
lean_dec_ref(v_c_5374_);
return v_s_5375_;
}
else
{
lean_object* v___x_5380_; lean_object* v_fn_5381_; lean_object* v_iniSz_5382_; lean_object* v_s_5383_; lean_object* v_errorMsg_5384_; uint8_t v___x_5385_; 
lean_inc(v_pos_5376_);
v___x_5380_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__9, &l_Lean_Parser_tokenAntiquotFn___closed__9_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__9);
v_fn_5381_ = lean_ctor_get(v___x_5380_, 1);
v_iniSz_5382_ = l_Lean_Parser_ParserState_stackSize(v_s_5375_);
lean_inc_ref(v_fn_5381_);
v_s_5383_ = lean_apply_2(v_fn_5381_, v_c_5374_, v_s_5375_);
v_errorMsg_5384_ = lean_ctor_get(v_s_5383_, 4);
lean_inc(v_errorMsg_5384_);
v___x_5385_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5384_, v___x_5378_);
lean_dec(v_errorMsg_5384_);
if (v___x_5385_ == 0)
{
lean_object* v___x_5386_; 
v___x_5386_ = l_Lean_Parser_ParserState_restore(v_s_5383_, v_iniSz_5382_, v_pos_5376_);
lean_dec(v_iniSz_5382_);
return v___x_5386_;
}
else
{
lean_object* v___x_5387_; lean_object* v___x_5388_; lean_object* v___x_5389_; lean_object* v___x_5390_; 
lean_dec(v_pos_5376_);
v___x_5387_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__11));
v___x_5388_ = lean_unsigned_to_nat(1u);
v___x_5389_ = lean_nat_sub(v_iniSz_5382_, v___x_5388_);
lean_dec(v_iniSz_5382_);
v___x_5390_ = l_Lean_Parser_ParserState_mkNode(v_s_5383_, v___x_5387_, v___x_5389_);
lean_dec(v___x_5389_);
return v___x_5390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenWithAntiquot___lam__0(lean_object* v_fn_5391_, lean_object* v___y_5392_, lean_object* v___y_5393_){
_start:
{
lean_object* v_toInputContext_5394_; lean_object* v_s_5395_; lean_object* v_pos_5396_; lean_object* v_inputString_5397_; uint32_t v___x_5398_; uint32_t v___x_5399_; uint8_t v___x_5400_; 
v_toInputContext_5394_ = lean_ctor_get(v___y_5392_, 0);
lean_inc_ref(v___y_5392_);
v_s_5395_ = lean_apply_2(v_fn_5391_, v___y_5392_, v___y_5393_);
v_pos_5396_ = lean_ctor_get(v_s_5395_, 2);
lean_inc(v_pos_5396_);
v_inputString_5397_ = lean_ctor_get(v_toInputContext_5394_, 0);
v___x_5398_ = lean_string_utf8_get(v_inputString_5397_, v_pos_5396_);
lean_dec(v_pos_5396_);
v___x_5399_ = 37;
v___x_5400_ = lean_uint32_dec_eq(v___x_5398_, v___x_5399_);
if (v___x_5400_ == 0)
{
lean_dec_ref(v___y_5392_);
return v_s_5395_;
}
else
{
lean_object* v___x_5401_; 
v___x_5401_ = l_Lean_Parser_tokenAntiquotFn(v___y_5392_, v_s_5395_);
return v___x_5401_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenWithAntiquot(lean_object* v_p_5402_){
_start:
{
lean_object* v_info_5403_; lean_object* v_fn_5404_; lean_object* v___x_5406_; uint8_t v_isShared_5407_; uint8_t v_isSharedCheck_5412_; 
v_info_5403_ = lean_ctor_get(v_p_5402_, 0);
v_fn_5404_ = lean_ctor_get(v_p_5402_, 1);
v_isSharedCheck_5412_ = !lean_is_exclusive(v_p_5402_);
if (v_isSharedCheck_5412_ == 0)
{
v___x_5406_ = v_p_5402_;
v_isShared_5407_ = v_isSharedCheck_5412_;
goto v_resetjp_5405_;
}
else
{
lean_inc(v_fn_5404_);
lean_inc(v_info_5403_);
lean_dec(v_p_5402_);
v___x_5406_ = lean_box(0);
v_isShared_5407_ = v_isSharedCheck_5412_;
goto v_resetjp_5405_;
}
v_resetjp_5405_:
{
lean_object* v___f_5408_; lean_object* v___x_5410_; 
v___f_5408_ = lean_alloc_closure((void*)(l_Lean_Parser_tokenWithAntiquot___lam__0), 3, 1);
lean_closure_set(v___f_5408_, 0, v_fn_5404_);
if (v_isShared_5407_ == 0)
{
lean_ctor_set(v___x_5406_, 1, v___f_5408_);
v___x_5410_ = v___x_5406_;
goto v_reusejp_5409_;
}
else
{
lean_object* v_reuseFailAlloc_5411_; 
v_reuseFailAlloc_5411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5411_, 0, v_info_5403_);
lean_ctor_set(v_reuseFailAlloc_5411_, 1, v___f_5408_);
v___x_5410_ = v_reuseFailAlloc_5411_;
goto v_reusejp_5409_;
}
v_reusejp_5409_:
{
return v___x_5410_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbol(lean_object* v_sym_5413_){
_start:
{
lean_object* v___x_5414_; lean_object* v___x_5415_; 
v___x_5414_ = l_Lean_Parser_symbolNoAntiquot(v_sym_5413_);
v___x_5415_ = l_Lean_Parser_tokenWithAntiquot(v___x_5414_);
return v___x_5415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbol(lean_object* v_sym_5418_, uint8_t v_includeIdent_5419_){
_start:
{
lean_object* v___x_5420_; lean_object* v___x_5421_; 
v___x_5420_ = l_Lean_Parser_nonReservedSymbolNoAntiquot(v_sym_5418_, v_includeIdent_5419_);
v___x_5421_ = l_Lean_Parser_tokenWithAntiquot(v___x_5420_);
return v___x_5421_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbol___boxed(lean_object* v_sym_5422_, lean_object* v_includeIdent_5423_){
_start:
{
uint8_t v_includeIdent_boxed_5424_; lean_object* v_res_5425_; 
v_includeIdent_boxed_5424_ = lean_unbox(v_includeIdent_5423_);
v_res_5425_ = l_Lean_Parser_nonReservedSymbol(v_sym_5422_, v_includeIdent_boxed_5424_);
return v_res_5425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol___redArg(lean_object* v_sym_5426_, lean_object* v_asciiSym_5427_){
_start:
{
lean_object* v___x_5428_; lean_object* v___x_5429_; 
v___x_5428_ = l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(v_sym_5426_, v_asciiSym_5427_);
v___x_5429_ = l_Lean_Parser_tokenWithAntiquot(v___x_5428_);
return v___x_5429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol(lean_object* v_sym_5430_, lean_object* v_asciiSym_5431_, uint8_t v_preserveForPP_5432_){
_start:
{
lean_object* v___x_5433_; 
v___x_5433_ = l_Lean_Parser_unicodeSymbol___redArg(v_sym_5430_, v_asciiSym_5431_);
return v___x_5433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol___boxed(lean_object* v_sym_5434_, lean_object* v_asciiSym_5435_, lean_object* v_preserveForPP_5436_){
_start:
{
uint8_t v_preserveForPP_boxed_5437_; lean_object* v_res_5438_; 
v_preserveForPP_boxed_5437_ = lean_unbox(v_preserveForPP_5436_);
v_res_5438_ = l_Lean_Parser_unicodeSymbol(v_sym_5434_, v_asciiSym_5435_, v_preserveForPP_boxed_5437_);
return v_res_5438_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__0(void){
_start:
{
lean_object* v___x_5439_; lean_object* v___x_5440_; 
v___x_5439_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__4));
v___x_5440_ = l_Lean_Parser_symbol(v___x_5439_);
return v___x_5440_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__1(void){
_start:
{
lean_object* v___x_5441_; lean_object* v___x_5442_; lean_object* v___x_5443_; 
v___x_5441_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__0, &l_Lean_Parser_mkAntiquot___closed__0_once, _init_l_Lean_Parser_mkAntiquot___closed__0);
v___x_5442_ = lean_box(0);
v___x_5443_ = l_Lean_Parser_setExpected(v___x_5442_, v___x_5441_);
return v___x_5443_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__2(void){
_start:
{
lean_object* v___x_5444_; lean_object* v___x_5445_; 
v___x_5444_ = ((lean_object*)(l_Lean_Parser_chFn___closed__1));
v___x_5445_ = l_Lean_Parser_checkNoWsBefore(v___x_5444_);
return v___x_5445_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__3(void){
_start:
{
lean_object* v___x_5446_; lean_object* v___x_5447_; lean_object* v___x_5448_; 
v___x_5446_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__0, &l_Lean_Parser_mkAntiquot___closed__0_once, _init_l_Lean_Parser_mkAntiquot___closed__0);
v___x_5447_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__2, &l_Lean_Parser_mkAntiquot___closed__2_once, _init_l_Lean_Parser_mkAntiquot___closed__2);
v___x_5448_ = l_Lean_Parser_andthen(v___x_5447_, v___x_5446_);
return v___x_5448_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__4(void){
_start:
{
lean_object* v___x_5449_; lean_object* v___x_5450_; 
v___x_5449_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__3, &l_Lean_Parser_mkAntiquot___closed__3_once, _init_l_Lean_Parser_mkAntiquot___closed__3);
v___x_5450_ = l_Lean_Parser_manyNoAntiquot(v___x_5449_);
return v___x_5450_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__6(void){
_start:
{
lean_object* v___x_5452_; lean_object* v___x_5453_; 
v___x_5452_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__5));
v___x_5453_ = l_Lean_Parser_checkNoWsBefore(v___x_5452_);
return v___x_5453_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__13(void){
_start:
{
lean_object* v___x_5462_; lean_object* v___x_5463_; 
v___x_5462_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__12));
v___x_5463_ = l_Lean_Parser_symbol(v___x_5462_);
return v___x_5463_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__14(void){
_start:
{
lean_object* v___x_5464_; lean_object* v___x_5465_; lean_object* v___x_5466_; 
v___x_5464_ = ((lean_object*)(l_Lean_Parser_pushNone));
v___x_5465_ = ((lean_object*)(l_Lean_Parser_checkNoImmediateColon));
v___x_5466_ = l_Lean_Parser_andthen(v___x_5465_, v___x_5464_);
return v___x_5466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquot(lean_object* v_name_5470_, lean_object* v_kind_5471_, uint8_t v_anonymous_5472_, uint8_t v_isPseudoKind_5473_){
_start:
{
lean_object* v___y_5475_; lean_object* v___y_5476_; lean_object* v___y_5489_; 
if (v_isPseudoKind_5473_ == 0)
{
lean_object* v___x_5507_; 
v___x_5507_ = lean_box(0);
v___y_5489_ = v___x_5507_;
goto v___jp_5488_;
}
else
{
lean_object* v___x_5508_; 
v___x_5508_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__16));
v___y_5489_ = v___x_5508_;
goto v___jp_5488_;
}
v___jp_5474_:
{
lean_object* v___x_5477_; lean_object* v___x_5478_; lean_object* v___x_5479_; lean_object* v___x_5480_; lean_object* v___x_5481_; lean_object* v___x_5482_; lean_object* v___x_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; lean_object* v___x_5486_; lean_object* v___x_5487_; 
v___x_5477_ = l_Lean_Parser_maxPrec;
v___x_5478_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__1, &l_Lean_Parser_mkAntiquot___closed__1_once, _init_l_Lean_Parser_mkAntiquot___closed__1);
v___x_5479_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__4, &l_Lean_Parser_mkAntiquot___closed__4_once, _init_l_Lean_Parser_mkAntiquot___closed__4);
v___x_5480_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__6, &l_Lean_Parser_mkAntiquot___closed__6_once, _init_l_Lean_Parser_mkAntiquot___closed__6);
v___x_5481_ = l_Lean_Parser_antiquotExpr;
v___x_5482_ = l_Lean_Parser_andthen(v___x_5481_, v___y_5476_);
v___x_5483_ = l_Lean_Parser_andthen(v___x_5480_, v___x_5482_);
v___x_5484_ = l_Lean_Parser_andthen(v___x_5479_, v___x_5483_);
v___x_5485_ = l_Lean_Parser_andthen(v___x_5478_, v___x_5484_);
v___x_5486_ = l_Lean_Parser_atomic(v___x_5485_);
v___x_5487_ = l_Lean_Parser_leadingNode(v___y_5475_, v___x_5477_, v___x_5486_);
return v___x_5487_;
}
v___jp_5488_:
{
lean_object* v___x_5490_; lean_object* v___x_5491_; lean_object* v_kind_5492_; lean_object* v___x_5493_; lean_object* v___x_5494_; lean_object* v___x_5495_; lean_object* v___x_5496_; lean_object* v___x_5497_; lean_object* v___x_5498_; lean_object* v___x_5499_; uint8_t v___x_5500_; lean_object* v___x_5501_; lean_object* v___x_5502_; lean_object* v___x_5503_; lean_object* v_nameP_5504_; 
lean_inc(v___y_5489_);
v___x_5490_ = l_Lean_Name_append(v_kind_5471_, v___y_5489_);
v___x_5491_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__8));
v_kind_5492_ = l_Lean_Name_append(v___x_5490_, v___x_5491_);
v___x_5493_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__10));
v___x_5494_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__11));
v___x_5495_ = lean_string_append(v___x_5494_, v_name_5470_);
v___x_5496_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_5497_ = lean_string_append(v___x_5495_, v___x_5496_);
v___x_5498_ = l_Lean_Parser_checkNoWsBefore(v___x_5497_);
v___x_5499_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__13, &l_Lean_Parser_mkAntiquot___closed__13_once, _init_l_Lean_Parser_mkAntiquot___closed__13);
v___x_5500_ = 0;
v___x_5501_ = l_Lean_Parser_nonReservedSymbol(v_name_5470_, v___x_5500_);
v___x_5502_ = l_Lean_Parser_andthen(v___x_5499_, v___x_5501_);
v___x_5503_ = l_Lean_Parser_andthen(v___x_5498_, v___x_5502_);
v_nameP_5504_ = l_Lean_Parser_node(v___x_5493_, v___x_5503_);
if (v_anonymous_5472_ == 0)
{
v___y_5475_ = v_kind_5492_;
v___y_5476_ = v_nameP_5504_;
goto v___jp_5474_;
}
else
{
lean_object* v___x_5505_; lean_object* v___x_5506_; 
v___x_5505_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__14, &l_Lean_Parser_mkAntiquot___closed__14_once, _init_l_Lean_Parser_mkAntiquot___closed__14);
v___x_5506_ = l_Lean_Parser_orelse(v_nameP_5504_, v___x_5505_);
v___y_5475_ = v_kind_5492_;
v___y_5476_ = v___x_5506_;
goto v___jp_5474_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquot___boxed(lean_object* v_name_5509_, lean_object* v_kind_5510_, lean_object* v_anonymous_5511_, lean_object* v_isPseudoKind_5512_){
_start:
{
uint8_t v_anonymous_boxed_5513_; uint8_t v_isPseudoKind_boxed_5514_; lean_object* v_res_5515_; 
v_anonymous_boxed_5513_ = lean_unbox(v_anonymous_5511_);
v_isPseudoKind_boxed_5514_ = lean_unbox(v_isPseudoKind_5512_);
v_res_5515_ = l_Lean_Parser_mkAntiquot(v_name_5509_, v_kind_5510_, v_anonymous_boxed_5513_, v_isPseudoKind_boxed_5514_);
return v_res_5515_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1(){
_start:
{
lean_object* v___x_5523_; lean_object* v___x_5524_; 
v___x_5523_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__1));
v___x_5524_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_5523_, v___x_5524_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___boxed(lean_object* v_a_5527_){
_start:
{
lean_object* v_res_5528_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1();
v_res_5528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5528_, 0, _res.v0);
}
return v_res_5528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotFn(lean_object* v_antiquotP_5529_, lean_object* v_p_5530_, uint8_t v_antiquotBehavior_5531_, lean_object* v_c_5532_, lean_object* v_s_5533_){
_start:
{
lean_object* v_toInputContext_5534_; lean_object* v_pos_5535_; lean_object* v_inputString_5536_; uint32_t v___x_5537_; uint32_t v___x_5538_; uint8_t v___x_5539_; 
v_toInputContext_5534_ = lean_ctor_get(v_c_5532_, 0);
v_pos_5535_ = lean_ctor_get(v_s_5533_, 2);
v_inputString_5536_ = lean_ctor_get(v_toInputContext_5534_, 0);
v___x_5537_ = lean_string_utf8_get(v_inputString_5536_, v_pos_5535_);
v___x_5538_ = 36;
v___x_5539_ = lean_uint32_dec_eq(v___x_5537_, v___x_5538_);
if (v___x_5539_ == 0)
{
lean_object* v___x_5540_; 
lean_dec_ref(v_antiquotP_5529_);
v___x_5540_ = lean_apply_2(v_p_5530_, v_c_5532_, v_s_5533_);
return v___x_5540_;
}
else
{
lean_object* v___x_5541_; 
v___x_5541_ = l_Lean_Parser_orelseFnCore(v_antiquotP_5529_, v_p_5530_, v_antiquotBehavior_5531_, v_c_5532_, v_s_5533_);
return v___x_5541_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotFn___boxed(lean_object* v_antiquotP_5542_, lean_object* v_p_5543_, lean_object* v_antiquotBehavior_5544_, lean_object* v_c_5545_, lean_object* v_s_5546_){
_start:
{
uint8_t v_antiquotBehavior_boxed_5547_; lean_object* v_res_5548_; 
v_antiquotBehavior_boxed_5547_ = lean_unbox(v_antiquotBehavior_5544_);
v_res_5548_ = l_Lean_Parser_withAntiquotFn(v_antiquotP_5542_, v_p_5543_, v_antiquotBehavior_boxed_5547_, v_c_5545_, v_s_5546_);
return v_res_5548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquot(lean_object* v_antiquotP_5549_, lean_object* v_p_5550_){
_start:
{
lean_object* v_info_5551_; lean_object* v_fn_5552_; lean_object* v_info_5553_; lean_object* v_fn_5554_; lean_object* v___x_5556_; uint8_t v_isShared_5557_; uint8_t v_isSharedCheck_5565_; 
v_info_5551_ = lean_ctor_get(v_antiquotP_5549_, 0);
lean_inc_ref(v_info_5551_);
v_fn_5552_ = lean_ctor_get(v_antiquotP_5549_, 1);
lean_inc_ref(v_fn_5552_);
lean_dec_ref(v_antiquotP_5549_);
v_info_5553_ = lean_ctor_get(v_p_5550_, 0);
v_fn_5554_ = lean_ctor_get(v_p_5550_, 1);
v_isSharedCheck_5565_ = !lean_is_exclusive(v_p_5550_);
if (v_isSharedCheck_5565_ == 0)
{
v___x_5556_ = v_p_5550_;
v_isShared_5557_ = v_isSharedCheck_5565_;
goto v_resetjp_5555_;
}
else
{
lean_inc(v_fn_5554_);
lean_inc(v_info_5553_);
lean_dec(v_p_5550_);
v___x_5556_ = lean_box(0);
v_isShared_5557_ = v_isSharedCheck_5565_;
goto v_resetjp_5555_;
}
v_resetjp_5555_:
{
lean_object* v___x_5558_; uint8_t v___x_5559_; lean_object* v___x_5560_; lean_object* v___x_5561_; lean_object* v___x_5563_; 
v___x_5558_ = l_Lean_Parser_orelseInfo(v_info_5551_, v_info_5553_);
v___x_5559_ = 1;
v___x_5560_ = lean_box(v___x_5559_);
v___x_5561_ = lean_alloc_closure((void*)(l_Lean_Parser_withAntiquotFn___boxed), 5, 3);
lean_closure_set(v___x_5561_, 0, v_fn_5552_);
lean_closure_set(v___x_5561_, 1, v_fn_5554_);
lean_closure_set(v___x_5561_, 2, v___x_5560_);
if (v_isShared_5557_ == 0)
{
lean_ctor_set(v___x_5556_, 1, v___x_5561_);
lean_ctor_set(v___x_5556_, 0, v___x_5558_);
v___x_5563_ = v___x_5556_;
goto v_reusejp_5562_;
}
else
{
lean_object* v_reuseFailAlloc_5564_; 
v_reuseFailAlloc_5564_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5564_, 0, v___x_5558_);
lean_ctor_set(v_reuseFailAlloc_5564_, 1, v___x_5561_);
v___x_5563_ = v_reuseFailAlloc_5564_;
goto v_reusejp_5562_;
}
v_reusejp_5562_:
{
return v___x_5563_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1(){
_start:
{
lean_object* v___x_5573_; lean_object* v___x_5574_; 
v___x_5573_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__1));
v___x_5574_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_5573_, v___x_5574_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___boxed(lean_object* v_a_5577_){
_start:
{
lean_object* v_res_5578_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1();
v_res_5578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5578_, 0, _res.v0);
}
return v_res_5578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotAcceptLhs(lean_object* v_antiquotP_5579_, lean_object* v_p_5580_){
_start:
{
lean_object* v_info_5581_; lean_object* v_fn_5582_; lean_object* v_info_5583_; lean_object* v_fn_5584_; lean_object* v___x_5586_; uint8_t v_isShared_5587_; uint8_t v_isSharedCheck_5595_; 
v_info_5581_ = lean_ctor_get(v_antiquotP_5579_, 0);
lean_inc_ref(v_info_5581_);
v_fn_5582_ = lean_ctor_get(v_antiquotP_5579_, 1);
lean_inc_ref(v_fn_5582_);
lean_dec_ref(v_antiquotP_5579_);
v_info_5583_ = lean_ctor_get(v_p_5580_, 0);
v_fn_5584_ = lean_ctor_get(v_p_5580_, 1);
v_isSharedCheck_5595_ = !lean_is_exclusive(v_p_5580_);
if (v_isSharedCheck_5595_ == 0)
{
v___x_5586_ = v_p_5580_;
v_isShared_5587_ = v_isSharedCheck_5595_;
goto v_resetjp_5585_;
}
else
{
lean_inc(v_fn_5584_);
lean_inc(v_info_5583_);
lean_dec(v_p_5580_);
v___x_5586_ = lean_box(0);
v_isShared_5587_ = v_isSharedCheck_5595_;
goto v_resetjp_5585_;
}
v_resetjp_5585_:
{
lean_object* v___x_5588_; uint8_t v___x_5589_; lean_object* v___x_5590_; lean_object* v___x_5591_; lean_object* v___x_5593_; 
v___x_5588_ = l_Lean_Parser_orelseInfo(v_info_5581_, v_info_5583_);
v___x_5589_ = 0;
v___x_5590_ = lean_box(v___x_5589_);
v___x_5591_ = lean_alloc_closure((void*)(l_Lean_Parser_withAntiquotFn___boxed), 5, 3);
lean_closure_set(v___x_5591_, 0, v_fn_5582_);
lean_closure_set(v___x_5591_, 1, v_fn_5584_);
lean_closure_set(v___x_5591_, 2, v___x_5590_);
if (v_isShared_5587_ == 0)
{
lean_ctor_set(v___x_5586_, 1, v___x_5591_);
lean_ctor_set(v___x_5586_, 0, v___x_5588_);
v___x_5593_ = v___x_5586_;
goto v_reusejp_5592_;
}
else
{
lean_object* v_reuseFailAlloc_5594_; 
v_reuseFailAlloc_5594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5594_, 0, v___x_5588_);
lean_ctor_set(v_reuseFailAlloc_5594_, 1, v___x_5591_);
v___x_5593_ = v_reuseFailAlloc_5594_;
goto v_reusejp_5592_;
}
v_reusejp_5592_:
{
return v___x_5593_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1(){
_start:
{
lean_object* v___x_5603_; lean_object* v___x_5604_; 
v___x_5603_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__1));
v___x_5604_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_5603_, v___x_5604_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___boxed(lean_object* v_a_5607_){
_start:
{
lean_object* v_res_5608_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1();
v_res_5608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5608_, 0, _res.v0);
}
return v_res_5608_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutInfo(lean_object* v_p_5609_){
_start:
{
lean_object* v_fn_5610_; lean_object* v___x_5612_; uint8_t v_isShared_5613_; uint8_t v_isSharedCheck_5618_; 
v_fn_5610_ = lean_ctor_get(v_p_5609_, 1);
v_isSharedCheck_5618_ = !lean_is_exclusive(v_p_5609_);
if (v_isSharedCheck_5618_ == 0)
{
lean_object* v_unused_5619_; 
v_unused_5619_ = lean_ctor_get(v_p_5609_, 0);
lean_dec(v_unused_5619_);
v___x_5612_ = v_p_5609_;
v_isShared_5613_ = v_isSharedCheck_5618_;
goto v_resetjp_5611_;
}
else
{
lean_inc(v_fn_5610_);
lean_dec(v_p_5609_);
v___x_5612_ = lean_box(0);
v_isShared_5613_ = v_isSharedCheck_5618_;
goto v_resetjp_5611_;
}
v_resetjp_5611_:
{
lean_object* v___x_5614_; lean_object* v___x_5616_; 
v___x_5614_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
if (v_isShared_5613_ == 0)
{
lean_ctor_set(v___x_5612_, 0, v___x_5614_);
v___x_5616_ = v___x_5612_;
goto v_reusejp_5615_;
}
else
{
lean_object* v_reuseFailAlloc_5617_; 
v_reuseFailAlloc_5617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5617_, 0, v___x_5614_);
lean_ctor_set(v_reuseFailAlloc_5617_, 1, v_fn_5610_);
v___x_5616_ = v_reuseFailAlloc_5617_;
goto v_reusejp_5615_;
}
v_reusejp_5615_:
{
return v___x_5616_;
}
}
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquotSplice___closed__2(void){
_start:
{
lean_object* v___x_5623_; lean_object* v___x_5624_; 
v___x_5623_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__1));
v___x_5624_ = l_Lean_Parser_symbol(v___x_5623_);
return v___x_5624_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquotSplice___closed__3(void){
_start:
{
lean_object* v___x_5625_; lean_object* v___x_5626_; 
v___x_5625_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__2));
v___x_5626_ = l_Lean_Parser_symbol(v___x_5625_);
return v___x_5626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquotSplice(lean_object* v_kind_5627_, lean_object* v_p_5628_, lean_object* v_suffix_5629_){
_start:
{
lean_object* v___x_5630_; lean_object* v_kind_5631_; lean_object* v___x_5632_; lean_object* v___x_5633_; lean_object* v___x_5634_; lean_object* v___x_5635_; lean_object* v___x_5636_; lean_object* v___x_5637_; lean_object* v___x_5638_; lean_object* v___x_5639_; lean_object* v___x_5640_; lean_object* v___x_5641_; lean_object* v___x_5642_; lean_object* v___x_5643_; lean_object* v___x_5644_; lean_object* v___x_5645_; lean_object* v___x_5646_; lean_object* v___x_5647_; 
v___x_5630_ = ((lean_object*)(l_Lean_Parser_mkAntiquotSplice___closed__1));
v_kind_5631_ = l_Lean_Name_append(v_kind_5627_, v___x_5630_);
v___x_5632_ = l_Lean_Parser_maxPrec;
v___x_5633_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__1, &l_Lean_Parser_mkAntiquot___closed__1_once, _init_l_Lean_Parser_mkAntiquot___closed__1);
v___x_5634_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__4, &l_Lean_Parser_mkAntiquot___closed__4_once, _init_l_Lean_Parser_mkAntiquot___closed__4);
v___x_5635_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__6, &l_Lean_Parser_mkAntiquot___closed__6_once, _init_l_Lean_Parser_mkAntiquot___closed__6);
v___x_5636_ = lean_obj_once(&l_Lean_Parser_mkAntiquotSplice___closed__2, &l_Lean_Parser_mkAntiquotSplice___closed__2_once, _init_l_Lean_Parser_mkAntiquotSplice___closed__2);
v___x_5637_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_5638_ = l_Lean_Parser_node(v___x_5637_, v_p_5628_);
v___x_5639_ = lean_obj_once(&l_Lean_Parser_mkAntiquotSplice___closed__3, &l_Lean_Parser_mkAntiquotSplice___closed__3_once, _init_l_Lean_Parser_mkAntiquotSplice___closed__3);
v___x_5640_ = l_Lean_Parser_andthen(v___x_5639_, v_suffix_5629_);
v___x_5641_ = l_Lean_Parser_andthen(v___x_5638_, v___x_5640_);
v___x_5642_ = l_Lean_Parser_andthen(v___x_5636_, v___x_5641_);
v___x_5643_ = l_Lean_Parser_andthen(v___x_5635_, v___x_5642_);
v___x_5644_ = l_Lean_Parser_andthen(v___x_5634_, v___x_5643_);
v___x_5645_ = l_Lean_Parser_andthen(v___x_5633_, v___x_5644_);
v___x_5646_ = l_Lean_Parser_atomic(v___x_5645_);
v___x_5647_ = l_Lean_Parser_leadingNode(v_kind_5631_, v___x_5632_, v___x_5646_);
return v___x_5647_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1(){
_start:
{
lean_object* v___x_5655_; lean_object* v___x_5656_; 
v___x_5655_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__1));
v___x_5656_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_5655_, v___x_5656_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___boxed(lean_object* v_a_5659_){
_start:
{
lean_object* v_res_5660_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1();
v_res_5660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5660_, 0, _res.v0);
}
return v_res_5660_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn(lean_object* v_kind_5664_, lean_object* v_suffix_5665_, lean_object* v_c_5666_, lean_object* v_s_5667_){
_start:
{
lean_object* v_pos_5668_; lean_object* v_iniSz_5669_; lean_object* v_s_5670_; lean_object* v_stxStack_5671_; lean_object* v_errorMsg_5672_; lean_object* v___x_5673_; uint8_t v___x_5674_; 
v_pos_5668_ = lean_ctor_get(v_s_5667_, 2);
lean_inc(v_pos_5668_);
v_iniSz_5669_ = l_Lean_Parser_ParserState_stackSize(v_s_5667_);
v_s_5670_ = lean_apply_2(v_suffix_5665_, v_c_5666_, v_s_5667_);
v_stxStack_5671_ = lean_ctor_get(v_s_5670_, 0);
lean_inc_ref(v_stxStack_5671_);
v_errorMsg_5672_ = lean_ctor_get(v_s_5670_, 4);
lean_inc(v_errorMsg_5672_);
v___x_5673_ = lean_box(0);
v___x_5674_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5672_, v___x_5673_);
lean_dec(v_errorMsg_5672_);
if (v___x_5674_ == 0)
{
lean_object* v___x_5675_; 
lean_dec_ref(v_stxStack_5671_);
lean_dec(v_kind_5664_);
v___x_5675_ = l_Lean_Parser_ParserState_restore(v_s_5670_, v_iniSz_5669_, v_pos_5668_);
lean_dec(v_iniSz_5669_);
return v___x_5675_;
}
else
{
lean_object* v___x_5676_; lean_object* v___x_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; lean_object* v___x_5681_; 
lean_dec(v_iniSz_5669_);
lean_dec(v_pos_5668_);
v___x_5676_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn___closed__1));
v___x_5677_ = l_Lean_Name_append(v_kind_5664_, v___x_5676_);
v___x_5678_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5671_);
lean_dec_ref(v_stxStack_5671_);
v___x_5679_ = lean_unsigned_to_nat(2u);
v___x_5680_ = lean_nat_sub(v___x_5678_, v___x_5679_);
lean_dec(v___x_5678_);
v___x_5681_ = l_Lean_Parser_ParserState_mkNode(v_s_5670_, v___x_5677_, v___x_5680_);
lean_dec(v___x_5680_);
return v___x_5681_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSuffixSplice___lam__0(lean_object* v_fn_5682_, lean_object* v_kind_5683_, lean_object* v_fn_5684_, lean_object* v_c_5685_, lean_object* v_s_5686_){
_start:
{
lean_object* v_s_5687_; lean_object* v_stxStack_5688_; lean_object* v_errorMsg_5689_; lean_object* v___x_5690_; uint8_t v___x_5691_; 
lean_inc_ref(v_c_5685_);
v_s_5687_ = lean_apply_2(v_fn_5682_, v_c_5685_, v_s_5686_);
v_stxStack_5688_ = lean_ctor_get(v_s_5687_, 0);
lean_inc_ref(v_stxStack_5688_);
v_errorMsg_5689_ = lean_ctor_get(v_s_5687_, 4);
lean_inc(v_errorMsg_5689_);
v___x_5690_ = lean_box(0);
v___x_5691_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5689_, v___x_5690_);
lean_dec(v_errorMsg_5689_);
if (v___x_5691_ == 0)
{
lean_dec_ref(v_stxStack_5688_);
lean_dec_ref(v_c_5685_);
lean_dec_ref(v_fn_5684_);
lean_dec(v_kind_5683_);
return v_s_5687_;
}
else
{
lean_object* v___x_5692_; uint8_t v___x_5693_; 
v___x_5692_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5688_);
lean_dec_ref(v_stxStack_5688_);
v___x_5693_ = l_Lean_Syntax_isAntiquots(v___x_5692_);
if (v___x_5693_ == 0)
{
lean_dec_ref(v_c_5685_);
lean_dec_ref(v_fn_5684_);
lean_dec(v_kind_5683_);
return v_s_5687_;
}
else
{
lean_object* v___x_5694_; 
v___x_5694_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn(v_kind_5683_, v_fn_5684_, v_c_5685_, v_s_5687_);
return v___x_5694_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSuffixSplice(lean_object* v_kind_5695_, lean_object* v_p_5696_, lean_object* v_suffix_5697_){
_start:
{
lean_object* v_info_5698_; lean_object* v_fn_5699_; lean_object* v_info_5700_; lean_object* v_fn_5701_; lean_object* v___x_5703_; uint8_t v_isShared_5704_; uint8_t v_isSharedCheck_5710_; 
v_info_5698_ = lean_ctor_get(v_p_5696_, 0);
lean_inc_ref(v_info_5698_);
v_fn_5699_ = lean_ctor_get(v_p_5696_, 1);
lean_inc_ref(v_fn_5699_);
lean_dec_ref(v_p_5696_);
v_info_5700_ = lean_ctor_get(v_suffix_5697_, 0);
v_fn_5701_ = lean_ctor_get(v_suffix_5697_, 1);
v_isSharedCheck_5710_ = !lean_is_exclusive(v_suffix_5697_);
if (v_isSharedCheck_5710_ == 0)
{
v___x_5703_ = v_suffix_5697_;
v_isShared_5704_ = v_isSharedCheck_5710_;
goto v_resetjp_5702_;
}
else
{
lean_inc(v_fn_5701_);
lean_inc(v_info_5700_);
lean_dec(v_suffix_5697_);
v___x_5703_ = lean_box(0);
v_isShared_5704_ = v_isSharedCheck_5710_;
goto v_resetjp_5702_;
}
v_resetjp_5702_:
{
lean_object* v___f_5705_; lean_object* v___x_5706_; lean_object* v___x_5708_; 
v___f_5705_ = lean_alloc_closure((void*)(l_Lean_Parser_withAntiquotSuffixSplice___lam__0), 5, 3);
lean_closure_set(v___f_5705_, 0, v_fn_5699_);
lean_closure_set(v___f_5705_, 1, v_kind_5695_);
lean_closure_set(v___f_5705_, 2, v_fn_5701_);
v___x_5706_ = l_Lean_Parser_andthenInfo(v_info_5698_, v_info_5700_);
if (v_isShared_5704_ == 0)
{
lean_ctor_set(v___x_5703_, 1, v___f_5705_);
lean_ctor_set(v___x_5703_, 0, v___x_5706_);
v___x_5708_ = v___x_5703_;
goto v_reusejp_5707_;
}
else
{
lean_object* v_reuseFailAlloc_5709_; 
v_reuseFailAlloc_5709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5709_, 0, v___x_5706_);
lean_ctor_set(v_reuseFailAlloc_5709_, 1, v___f_5705_);
v___x_5708_ = v_reuseFailAlloc_5709_;
goto v_reusejp_5707_;
}
v_reusejp_5707_:
{
return v___x_5708_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1(){
_start:
{
lean_object* v___x_5718_; lean_object* v___x_5719_; 
v___x_5718_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__1));
v___x_5719_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__2));
return l_Lean_addBuiltinDocString(v___x_5718_, v___x_5719_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___boxed(lean_object* v_a_5722_){
_start:
{
lean_object* v_res_5723_; 
{
struct lean_results_1 _res = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1();
v_res_5723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5723_, 0, _res.v0);
}
return v_res_5723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSpliceAndSuffix(lean_object* v_kind_5724_, lean_object* v_p_5725_, lean_object* v_suffix_5726_){
_start:
{
lean_object* v___x_5727_; lean_object* v___x_5728_; lean_object* v___x_5729_; lean_object* v___x_5730_; 
lean_inc_ref(v_p_5725_);
v___x_5727_ = l_Lean_Parser_withoutInfo(v_p_5725_);
lean_inc_ref(v_suffix_5726_);
lean_inc(v_kind_5724_);
v___x_5728_ = l_Lean_Parser_mkAntiquotSplice(v_kind_5724_, v___x_5727_, v_suffix_5726_);
v___x_5729_ = l_Lean_Parser_withAntiquotSuffixSplice(v_kind_5724_, v_p_5725_, v_suffix_5726_);
v___x_5730_ = l_Lean_Parser_withAntiquot(v___x_5728_, v___x_5729_);
return v___x_5730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nodeWithAntiquot(lean_object* v_name_5731_, lean_object* v_kind_5732_, lean_object* v_p_5733_, uint8_t v_anonymous_5734_){
_start:
{
uint8_t v___x_5735_; lean_object* v___x_5736_; lean_object* v___x_5737_; lean_object* v___x_5738_; 
v___x_5735_ = 0;
lean_inc(v_kind_5732_);
v___x_5736_ = l_Lean_Parser_mkAntiquot(v_name_5731_, v_kind_5732_, v_anonymous_5734_, v___x_5735_);
v___x_5737_ = l_Lean_Parser_node(v_kind_5732_, v_p_5733_);
v___x_5738_ = l_Lean_Parser_withAntiquot(v___x_5736_, v___x_5737_);
return v___x_5738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nodeWithAntiquot___boxed(lean_object* v_name_5739_, lean_object* v_kind_5740_, lean_object* v_p_5741_, lean_object* v_anonymous_5742_){
_start:
{
uint8_t v_anonymous_boxed_5743_; lean_object* v_res_5744_; 
v_anonymous_boxed_5743_ = lean_unbox(v_anonymous_5742_);
v_res_5744_ = l_Lean_Parser_nodeWithAntiquot(v_name_5739_, v_kind_5740_, v_p_5741_, v_anonymous_boxed_5743_);
return v_res_5744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByElemParser(lean_object* v_p_5749_, lean_object* v_sep_5750_){
_start:
{
lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v___x_5753_; lean_object* v___x_5754_; lean_object* v_str_5755_; lean_object* v_startInclusive_5756_; lean_object* v_endExclusive_5757_; lean_object* v___x_5758_; lean_object* v___x_5759_; lean_object* v___x_5760_; lean_object* v___x_5761_; lean_object* v___x_5762_; lean_object* v___x_5763_; 
v___x_5751_ = lean_unsigned_to_nat(0u);
v___x_5752_ = lean_string_utf8_byte_size(v_sep_5750_);
v___x_5753_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5753_, 0, v_sep_5750_);
lean_ctor_set(v___x_5753_, 1, v___x_5751_);
lean_ctor_set(v___x_5753_, 2, v___x_5752_);
v___x_5754_ = l_String_Slice_trimAscii(v___x_5753_);
v_str_5755_ = lean_ctor_get(v___x_5754_, 0);
lean_inc_ref(v_str_5755_);
v_startInclusive_5756_ = lean_ctor_get(v___x_5754_, 1);
lean_inc(v_startInclusive_5756_);
v_endExclusive_5757_ = lean_ctor_get(v___x_5754_, 2);
lean_inc(v_endExclusive_5757_);
lean_dec_ref(v___x_5754_);
v___x_5758_ = ((lean_object*)(l_Lean_Parser_sepByElemParser___closed__1));
v___x_5759_ = lean_string_utf8_extract_fast(v_str_5755_, v_startInclusive_5756_, v_endExclusive_5757_);
lean_dec(v_endExclusive_5757_);
lean_dec(v_startInclusive_5756_);
lean_dec_ref(v_str_5755_);
v___x_5760_ = ((lean_object*)(l_Lean_Parser_sepByElemParser___closed__2));
v___x_5761_ = lean_string_append(v___x_5759_, v___x_5760_);
v___x_5762_ = l_Lean_Parser_symbol(v___x_5761_);
v___x_5763_ = l_Lean_Parser_withAntiquotSpliceAndSuffix(v___x_5758_, v_p_5749_, v___x_5762_);
return v___x_5763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy(lean_object* v_p_5764_, lean_object* v_sep_5765_, lean_object* v_psep_5766_, uint8_t v_allowTrailingSep_5767_){
_start:
{
lean_object* v___x_5768_; lean_object* v___x_5769_; 
v___x_5768_ = l_Lean_Parser_sepByElemParser(v_p_5764_, v_sep_5765_);
v___x_5769_ = l_Lean_Parser_sepByNoAntiquot(v___x_5768_, v_psep_5766_, v_allowTrailingSep_5767_);
return v___x_5769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy___boxed(lean_object* v_p_5770_, lean_object* v_sep_5771_, lean_object* v_psep_5772_, lean_object* v_allowTrailingSep_5773_){
_start:
{
uint8_t v_allowTrailingSep_boxed_5774_; lean_object* v_res_5775_; 
v_allowTrailingSep_boxed_5774_ = lean_unbox(v_allowTrailingSep_5773_);
v_res_5775_ = l_Lean_Parser_sepBy(v_p_5770_, v_sep_5771_, v_psep_5772_, v_allowTrailingSep_boxed_5774_);
return v_res_5775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1(lean_object* v_p_5776_, lean_object* v_sep_5777_, lean_object* v_psep_5778_, uint8_t v_allowTrailingSep_5779_){
_start:
{
lean_object* v___x_5780_; lean_object* v___x_5781_; 
v___x_5780_ = l_Lean_Parser_sepByElemParser(v_p_5776_, v_sep_5777_);
v___x_5781_ = l_Lean_Parser_sepBy1NoAntiquot(v___x_5780_, v_psep_5778_, v_allowTrailingSep_5779_);
return v___x_5781_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1___boxed(lean_object* v_p_5782_, lean_object* v_sep_5783_, lean_object* v_psep_5784_, lean_object* v_allowTrailingSep_5785_){
_start:
{
uint8_t v_allowTrailingSep_boxed_5786_; lean_object* v_res_5787_; 
v_allowTrailingSep_boxed_5786_ = lean_unbox(v_allowTrailingSep_5785_);
v_res_5787_ = l_Lean_Parser_sepBy1(v_p_5782_, v_sep_5783_, v_psep_5784_, v_allowTrailingSep_boxed_5786_);
return v_res_5787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult(lean_object* v_s_5788_, lean_object* v_iniSz_5789_){
_start:
{
lean_object* v___x_5790_; lean_object* v___x_5791_; lean_object* v___x_5792_; uint8_t v___x_5793_; 
v___x_5790_ = l_Lean_Parser_ParserState_stackSize(v_s_5788_);
v___x_5791_ = lean_unsigned_to_nat(1u);
v___x_5792_ = lean_nat_add(v_iniSz_5789_, v___x_5791_);
v___x_5793_ = lean_nat_dec_eq(v___x_5790_, v___x_5792_);
lean_dec(v___x_5792_);
lean_dec(v___x_5790_);
if (v___x_5793_ == 0)
{
lean_object* v___x_5794_; lean_object* v___x_5795_; 
v___x_5794_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_5795_ = l_Lean_Parser_ParserState_mkNode(v_s_5788_, v___x_5794_, v_iniSz_5789_);
return v___x_5795_;
}
else
{
return v_s_5788_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult___boxed(lean_object* v_s_5796_, lean_object* v_iniSz_5797_){
_start:
{
lean_object* v_res_5798_; 
v_res_5798_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult(v_s_5796_, v_iniSz_5797_);
lean_dec(v_iniSz_5797_);
return v_res_5798_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParserAux(lean_object* v_kind_5799_, lean_object* v_tables_5800_, uint8_t v_behavior_5801_, lean_object* v_c_5802_, lean_object* v_s_5803_){
_start:
{
lean_object* v_leadingTable_5804_; lean_object* v_leadingParsers_5805_; lean_object* v_iniSz_5806_; lean_object* v___x_5807_; lean_object* v_fst_5808_; lean_object* v_snd_5809_; lean_object* v___x_5811_; uint8_t v_isShared_5812_; uint8_t v_isSharedCheck_5830_; 
v_leadingTable_5804_ = lean_ctor_get(v_tables_5800_, 0);
lean_inc(v_leadingTable_5804_);
v_leadingParsers_5805_ = lean_ctor_get(v_tables_5800_, 1);
lean_inc(v_leadingParsers_5805_);
lean_dec_ref(v_tables_5800_);
v_iniSz_5806_ = l_Lean_Parser_ParserState_stackSize(v_s_5803_);
lean_inc_ref(v_c_5802_);
v___x_5807_ = l_Lean_Parser_indexed___redArg(v_leadingTable_5804_, v_c_5802_, v_s_5803_, v_behavior_5801_);
lean_dec(v_leadingTable_5804_);
v_fst_5808_ = lean_ctor_get(v___x_5807_, 0);
v_snd_5809_ = lean_ctor_get(v___x_5807_, 1);
v_isSharedCheck_5830_ = !lean_is_exclusive(v___x_5807_);
if (v_isSharedCheck_5830_ == 0)
{
v___x_5811_ = v___x_5807_;
v_isShared_5812_ = v_isSharedCheck_5830_;
goto v_resetjp_5810_;
}
else
{
lean_inc(v_snd_5809_);
lean_inc(v_fst_5808_);
lean_dec(v___x_5807_);
v___x_5811_ = lean_box(0);
v_isShared_5812_ = v_isSharedCheck_5830_;
goto v_resetjp_5810_;
}
v_resetjp_5810_:
{
lean_object* v_errorMsg_5813_; lean_object* v___x_5814_; uint8_t v___x_5815_; 
v_errorMsg_5813_ = lean_ctor_get(v_fst_5808_, 4);
v___x_5814_ = lean_box(0);
v___x_5815_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5813_, v___x_5814_);
if (v___x_5815_ == 0)
{
lean_del_object(v___x_5811_);
lean_dec(v_snd_5809_);
lean_dec(v_iniSz_5806_);
lean_dec(v_leadingParsers_5805_);
lean_dec_ref(v_c_5802_);
lean_dec(v_kind_5799_);
return v_fst_5808_;
}
else
{
lean_object* v_ps_5816_; uint8_t v___x_5817_; 
v_ps_5816_ = l_List_appendTR___redArg(v_leadingParsers_5805_, v_snd_5809_);
v___x_5817_ = l_List_isEmpty___redArg(v_ps_5816_);
if (v___x_5817_ == 0)
{
lean_object* v_s_5818_; lean_object* v___x_5819_; 
lean_del_object(v___x_5811_);
lean_dec(v_kind_5799_);
v_s_5818_ = l_Lean_Parser_longestMatchFn(v___x_5814_, v_ps_5816_, v_c_5802_, v_fst_5808_);
v___x_5819_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult(v_s_5818_, v_iniSz_5806_);
lean_dec(v_iniSz_5806_);
return v___x_5819_;
}
else
{
lean_object* v___x_5820_; lean_object* v___x_5821_; lean_object* v___x_5823_; 
lean_dec(v_ps_5816_);
lean_dec(v_iniSz_5806_);
v___x_5820_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_5799_, v___x_5817_);
v___x_5821_ = lean_box(0);
lean_inc_ref(v___x_5820_);
if (v_isShared_5812_ == 0)
{
lean_ctor_set_tag(v___x_5811_, 1);
lean_ctor_set(v___x_5811_, 1, v___x_5821_);
lean_ctor_set(v___x_5811_, 0, v___x_5820_);
v___x_5823_ = v___x_5811_;
goto v_reusejp_5822_;
}
else
{
lean_object* v_reuseFailAlloc_5829_; 
v_reuseFailAlloc_5829_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5829_, 0, v___x_5820_);
lean_ctor_set(v_reuseFailAlloc_5829_, 1, v___x_5821_);
v___x_5823_ = v_reuseFailAlloc_5829_;
goto v_reusejp_5822_;
}
v_reusejp_5822_:
{
lean_object* v_s_5824_; lean_object* v_errorMsg_5825_; uint8_t v___x_5826_; 
v_s_5824_ = l_Lean_Parser_tokenFn(v___x_5823_, v_c_5802_, v_fst_5808_);
v_errorMsg_5825_ = lean_ctor_get(v_s_5824_, 4);
v___x_5826_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5825_, v___x_5814_);
if (v___x_5826_ == 0)
{
lean_dec_ref(v___x_5820_);
return v_s_5824_;
}
else
{
lean_object* v___x_5827_; lean_object* v___x_5828_; 
v___x_5827_ = lean_unsigned_to_nat(0u);
v___x_5828_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_5824_, v___x_5820_, v___x_5827_);
return v___x_5828_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParserAux___boxed(lean_object* v_kind_5831_, lean_object* v_tables_5832_, lean_object* v_behavior_5833_, lean_object* v_c_5834_, lean_object* v_s_5835_){
_start:
{
uint8_t v_behavior_boxed_5836_; lean_object* v_res_5837_; 
v_behavior_boxed_5836_ = lean_unbox(v_behavior_5833_);
v_res_5837_ = l_Lean_Parser_leadingParserAux(v_kind_5831_, v_tables_5832_, v_behavior_boxed_5836_, v_c_5834_, v_s_5835_);
return v_res_5837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParser(lean_object* v_kind_5838_, lean_object* v_tables_5839_, uint8_t v_behavior_5840_, lean_object* v_antiquotParser_5841_, lean_object* v_a_5842_, lean_object* v_a_5843_){
_start:
{
lean_object* v___x_5844_; lean_object* v___x_5845_; uint8_t v___x_5846_; lean_object* v___x_5847_; 
v___x_5844_ = lean_box(v_behavior_5840_);
v___x_5845_ = lean_alloc_closure((void*)(l_Lean_Parser_leadingParserAux___boxed), 5, 3);
lean_closure_set(v___x_5845_, 0, v_kind_5838_);
lean_closure_set(v___x_5845_, 1, v_tables_5839_);
lean_closure_set(v___x_5845_, 2, v___x_5844_);
v___x_5846_ = 0;
v___x_5847_ = l_Lean_Parser_withAntiquotFn(v_antiquotParser_5841_, v___x_5845_, v___x_5846_, v_a_5842_, v_a_5843_);
return v___x_5847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParser___boxed(lean_object* v_kind_5848_, lean_object* v_tables_5849_, lean_object* v_behavior_5850_, lean_object* v_antiquotParser_5851_, lean_object* v_a_5852_, lean_object* v_a_5853_){
_start:
{
uint8_t v_behavior_boxed_5854_; lean_object* v_res_5855_; 
v_behavior_boxed_5854_ = lean_unbox(v_behavior_5850_);
v_res_5855_ = l_Lean_Parser_leadingParser(v_kind_5848_, v_tables_5849_, v_behavior_boxed_5854_, v_antiquotParser_5851_, v_a_5852_, v_a_5853_);
return v_res_5855_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingLoopStep(lean_object* v_tables_5856_, lean_object* v_left_5857_, lean_object* v_ps_5858_, lean_object* v_c_5859_, lean_object* v_s_5860_){
_start:
{
lean_object* v_trailingParsers_5861_; lean_object* v___x_5862_; lean_object* v___x_5863_; lean_object* v___x_5864_; 
v_trailingParsers_5861_ = lean_ctor_get(v_tables_5856_, 3);
lean_inc(v_trailingParsers_5861_);
lean_dec_ref(v_tables_5856_);
v___x_5862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5862_, 0, v_left_5857_);
v___x_5863_ = l_List_appendTR___redArg(v_ps_5858_, v_trailingParsers_5861_);
v___x_5864_ = l_Lean_Parser_longestMatchFn(v___x_5862_, v___x_5863_, v_c_5859_, v_s_5860_);
return v___x_5864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingLoop(lean_object* v_tables_5865_, lean_object* v_c_5866_, lean_object* v_s_5867_){
_start:
{
lean_object* v_pos_5868_; lean_object* v_trailingTable_5869_; lean_object* v_trailingParsers_5870_; lean_object* v_iniSz_5871_; uint8_t v___x_5872_; lean_object* v___x_5873_; lean_object* v_fst_5874_; lean_object* v_snd_5875_; lean_object* v_stxStack_5876_; lean_object* v_errorMsg_5877_; lean_object* v___x_5892_; uint8_t v___x_5893_; 
v_pos_5868_ = lean_ctor_get(v_s_5867_, 2);
lean_inc(v_pos_5868_);
v_trailingTable_5869_ = lean_ctor_get(v_tables_5865_, 2);
v_trailingParsers_5870_ = lean_ctor_get(v_tables_5865_, 3);
v_iniSz_5871_ = l_Lean_Parser_ParserState_stackSize(v_s_5867_);
v___x_5872_ = 0;
lean_inc_ref(v_c_5866_);
v___x_5873_ = l_Lean_Parser_indexed___redArg(v_trailingTable_5869_, v_c_5866_, v_s_5867_, v___x_5872_);
v_fst_5874_ = lean_ctor_get(v___x_5873_, 0);
lean_inc(v_fst_5874_);
v_snd_5875_ = lean_ctor_get(v___x_5873_, 1);
lean_inc(v_snd_5875_);
lean_dec_ref(v___x_5873_);
v_stxStack_5876_ = lean_ctor_get(v_fst_5874_, 0);
v_errorMsg_5877_ = lean_ctor_get(v_fst_5874_, 4);
v___x_5892_ = lean_box(0);
v___x_5893_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5877_, v___x_5892_);
if (v___x_5893_ == 0)
{
lean_object* v___x_5894_; 
lean_dec(v_snd_5875_);
lean_dec_ref(v_c_5866_);
lean_dec_ref(v_tables_5865_);
v___x_5894_ = l_Lean_Parser_ParserState_restore(v_fst_5874_, v_iniSz_5871_, v_pos_5868_);
lean_dec(v_iniSz_5871_);
return v___x_5894_;
}
else
{
uint8_t v___x_5895_; 
v___x_5895_ = l_List_isEmpty___redArg(v_snd_5875_);
if (v___x_5895_ == 0)
{
goto v___jp_5878_;
}
else
{
uint8_t v___x_5896_; 
v___x_5896_ = l_List_isEmpty___redArg(v_trailingParsers_5870_);
if (v___x_5896_ == 0)
{
goto v___jp_5878_;
}
else
{
lean_dec(v_snd_5875_);
lean_dec(v_iniSz_5871_);
lean_dec(v_pos_5868_);
lean_dec_ref(v_c_5866_);
lean_dec_ref(v_tables_5865_);
return v_fst_5874_;
}
}
}
v___jp_5878_:
{
lean_object* v_left_5879_; lean_object* v_s_5880_; lean_object* v_s_5881_; lean_object* v_pos_5882_; lean_object* v_errorMsg_5883_; lean_object* v___x_5884_; uint8_t v___x_5885_; 
v_left_5879_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5876_);
v_s_5880_ = l_Lean_Parser_ParserState_popSyntax(v_fst_5874_);
lean_inc_ref(v_c_5866_);
lean_inc(v_left_5879_);
lean_inc_ref(v_tables_5865_);
v_s_5881_ = l_Lean_Parser_trailingLoopStep(v_tables_5865_, v_left_5879_, v_snd_5875_, v_c_5866_, v_s_5880_);
v_pos_5882_ = lean_ctor_get(v_s_5881_, 2);
v_errorMsg_5883_ = lean_ctor_get(v_s_5881_, 4);
v___x_5884_ = lean_box(0);
v___x_5885_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5883_, v___x_5884_);
if (v___x_5885_ == 0)
{
uint8_t v_decide_5886_; 
lean_dec_ref(v_c_5866_);
lean_dec_ref(v_tables_5865_);
v_decide_5886_ = lean_nat_dec_eq(v_pos_5882_, v_pos_5868_);
if (v_decide_5886_ == 0)
{
lean_dec(v_left_5879_);
lean_dec(v_iniSz_5871_);
lean_dec(v_pos_5868_);
return v_s_5881_;
}
else
{
lean_object* v___x_5887_; lean_object* v___x_5888_; lean_object* v___x_5889_; lean_object* v___x_5890_; 
v___x_5887_ = lean_unsigned_to_nat(1u);
v___x_5888_ = lean_nat_sub(v_iniSz_5871_, v___x_5887_);
lean_dec(v_iniSz_5871_);
v___x_5889_ = l_Lean_Parser_ParserState_restore(v_s_5881_, v___x_5888_, v_pos_5868_);
lean_dec(v___x_5888_);
v___x_5890_ = l_Lean_Parser_ParserState_pushSyntax(v___x_5889_, v_left_5879_);
return v___x_5890_;
}
}
else
{
lean_dec(v_left_5879_);
lean_dec(v_iniSz_5871_);
lean_dec(v_pos_5868_);
v_s_5867_ = v_s_5881_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_prattParser(lean_object* v_kind_5897_, lean_object* v_tables_5898_, uint8_t v_behavior_5899_, lean_object* v_antiquotParser_5900_, lean_object* v_c_5901_, lean_object* v_s_5902_){
_start:
{
lean_object* v_s_5903_; lean_object* v_errorMsg_5904_; lean_object* v___x_5905_; uint8_t v___x_5906_; 
lean_inc_ref(v_c_5901_);
lean_inc_ref(v_tables_5898_);
v_s_5903_ = l_Lean_Parser_leadingParser(v_kind_5897_, v_tables_5898_, v_behavior_5899_, v_antiquotParser_5900_, v_c_5901_, v_s_5902_);
v_errorMsg_5904_ = lean_ctor_get(v_s_5903_, 4);
v___x_5905_ = lean_box(0);
v___x_5906_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5904_, v___x_5905_);
if (v___x_5906_ == 0)
{
lean_dec_ref(v_c_5901_);
lean_dec_ref(v_tables_5898_);
return v_s_5903_;
}
else
{
lean_object* v___x_5907_; 
v___x_5907_ = l_Lean_Parser_trailingLoop(v_tables_5898_, v_c_5901_, v_s_5903_);
return v___x_5907_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_prattParser___boxed(lean_object* v_kind_5908_, lean_object* v_tables_5909_, lean_object* v_behavior_5910_, lean_object* v_antiquotParser_5911_, lean_object* v_c_5912_, lean_object* v_s_5913_){
_start:
{
uint8_t v_behavior_boxed_5914_; lean_object* v_res_5915_; 
v_behavior_boxed_5914_ = lean_unbox(v_behavior_5910_);
v_res_5915_ = l_Lean_Parser_prattParser(v_kind_5908_, v_tables_5909_, v_behavior_boxed_5914_, v_antiquotParser_5911_, v_c_5912_, v_s_5913_);
return v_res_5915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_fieldIdxFn(lean_object* v_c_5920_, lean_object* v_s_5921_){
_start:
{
lean_object* v_toInputContext_5922_; lean_object* v_pos_5923_; lean_object* v_inputString_5924_; lean_object* v_initStackSz_5925_; uint32_t v_curr_5930_; uint32_t v___x_5931_; uint8_t v___x_5932_; 
v_toInputContext_5922_ = lean_ctor_get(v_c_5920_, 0);
v_pos_5923_ = lean_ctor_get(v_s_5921_, 2);
lean_inc(v_pos_5923_);
v_inputString_5924_ = lean_ctor_get(v_toInputContext_5922_, 0);
v_initStackSz_5925_ = l_Lean_Parser_ParserState_stackSize(v_s_5921_);
v_curr_5930_ = lean_string_utf8_get(v_inputString_5924_, v_pos_5923_);
v___x_5931_ = 48;
v___x_5932_ = lean_uint32_dec_le(v___x_5931_, v_curr_5930_);
if (v___x_5932_ == 0)
{
lean_dec_ref(v_c_5920_);
goto v___jp_5926_;
}
else
{
uint32_t v___x_5933_; uint8_t v___x_5934_; 
v___x_5933_ = 57;
v___x_5934_ = lean_uint32_dec_le(v_curr_5930_, v___x_5933_);
if (v___x_5934_ == 0)
{
lean_dec_ref(v_c_5920_);
goto v___jp_5926_;
}
else
{
uint8_t v___x_5935_; 
v___x_5935_ = lean_uint32_dec_eq(v_curr_5930_, v___x_5931_);
if (v___x_5935_ == 0)
{
lean_object* v___f_5936_; lean_object* v_s_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; 
lean_dec(v_initStackSz_5925_);
v___f_5936_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v_s_5937_ = l_Lean_Parser_takeWhileFn(v___f_5936_, v_c_5920_, v_s_5921_);
v___x_5938_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__2));
v___x_5939_ = l_Lean_Parser_mkNodeToken(v___x_5938_, v_pos_5923_, v___x_5934_, v_c_5920_, v_s_5937_);
return v___x_5939_;
}
else
{
lean_dec_ref(v_c_5920_);
goto v___jp_5926_;
}
}
}
v___jp_5926_:
{
lean_object* v___x_5927_; lean_object* v___x_5928_; lean_object* v___x_5929_; 
v___x_5927_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__0));
v___x_5928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5928_, 0, v_initStackSz_5925_);
v___x_5929_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_5921_, v___x_5927_, v_pos_5923_, v___x_5928_);
lean_dec_ref_known(v___x_5928_, 1);
return v___x_5929_;
}
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__0(void){
_start:
{
uint8_t v___x_5940_; uint8_t v___x_5941_; lean_object* v___x_5942_; lean_object* v___x_5943_; lean_object* v___x_5944_; 
v___x_5940_ = 0;
v___x_5941_ = 1;
v___x_5942_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__2));
v___x_5943_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__1));
v___x_5944_ = l_Lean_Parser_mkAntiquot(v___x_5943_, v___x_5942_, v___x_5941_, v___x_5940_);
return v___x_5944_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__1(void){
_start:
{
lean_object* v___x_5945_; lean_object* v___x_5946_; 
v___x_5945_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__1));
v___x_5946_ = l_Lean_Parser_mkAtomicInfo(v___x_5945_);
return v___x_5946_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__2(void){
_start:
{
lean_object* v___x_5947_; lean_object* v___x_5948_; lean_object* v___x_5949_; 
v___x_5947_ = lean_alloc_closure((void*)(l_Lean_Parser_fieldIdxFn), 2, 0);
v___x_5948_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__1, &l_Lean_Parser_fieldIdx___closed__1_once, _init_l_Lean_Parser_fieldIdx___closed__1);
v___x_5949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5949_, 0, v___x_5948_);
lean_ctor_set(v___x_5949_, 1, v___x_5947_);
return v___x_5949_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__3(void){
_start:
{
lean_object* v___x_5950_; lean_object* v___x_5951_; lean_object* v___x_5952_; 
v___x_5950_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__2, &l_Lean_Parser_fieldIdx___closed__2_once, _init_l_Lean_Parser_fieldIdx___closed__2);
v___x_5951_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__0, &l_Lean_Parser_fieldIdx___closed__0_once, _init_l_Lean_Parser_fieldIdx___closed__0);
v___x_5952_ = l_Lean_Parser_withAntiquot(v___x_5951_, v___x_5950_);
return v___x_5952_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx(void){
_start:
{
lean_object* v___x_5953_; 
v___x_5953_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__3, &l_Lean_Parser_fieldIdx___closed__3_once, _init_l_Lean_Parser_fieldIdx___closed__3);
return v___x_5953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_skip___lam__0(lean_object* v_x_5954_, lean_object* v_s_5955_){
_start:
{
lean_inc_ref(v_s_5955_);
return v_s_5955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_skip___lam__0___boxed(lean_object* v_x_5956_, lean_object* v_s_5957_){
_start:
{
lean_object* v_res_5958_; 
v_res_5958_ = l_Lean_Parser_skip___lam__0(v_x_5956_, v_s_5957_);
lean_dec_ref(v_s_5957_);
lean_dec_ref(v_x_5956_);
return v_res_5958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___redArg(lean_object* v_inst_5964_, lean_object* v_s_5965_, lean_object* v_f_5966_, lean_object* v_b_5967_){
_start:
{
lean_object* v_toApplicative_5968_; lean_object* v_toPure_5969_; lean_object* v___x_5970_; lean_object* v___x_5971_; lean_object* v___x_5972_; uint8_t v___x_5973_; 
v_toApplicative_5968_ = lean_ctor_get(v_inst_5964_, 0);
v_toPure_5969_ = lean_ctor_get(v_toApplicative_5968_, 1);
v___x_5970_ = l_Lean_Syntax_getArgs(v_s_5965_);
v___x_5971_ = lean_unsigned_to_nat(0u);
v___x_5972_ = lean_array_get_size(v___x_5970_);
v___x_5973_ = lean_nat_dec_lt(v___x_5971_, v___x_5972_);
if (v___x_5973_ == 0)
{
lean_object* v___x_5974_; 
lean_inc(v_toPure_5969_);
lean_dec_ref(v___x_5970_);
lean_dec(v_f_5966_);
lean_dec_ref(v_inst_5964_);
v___x_5974_ = lean_apply_2(v_toPure_5969_, lean_box(0), v_b_5967_);
return v___x_5974_;
}
else
{
lean_object* v___x_5975_; size_t v___x_5976_; size_t v___x_5977_; lean_object* v___x_5978_; 
v___x_5975_ = lean_alloc_closure((void*)(l_flip), 6, 4);
lean_closure_set(v___x_5975_, 0, lean_box(0));
lean_closure_set(v___x_5975_, 1, lean_box(0));
lean_closure_set(v___x_5975_, 2, lean_box(0));
lean_closure_set(v___x_5975_, 3, v_f_5966_);
v___x_5976_ = ((size_t)0ULL);
v___x_5977_ = lean_usize_of_nat(v___x_5972_);
v___x_5978_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_5964_, v___x_5975_, v___x_5970_, v___x_5976_, v___x_5977_, v_b_5967_);
return v___x_5978_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___redArg___boxed(lean_object* v_inst_5979_, lean_object* v_s_5980_, lean_object* v_f_5981_, lean_object* v_b_5982_){
_start:
{
lean_object* v_res_5983_; 
v_res_5983_ = l_Lean_Syntax_foldArgsM___redArg(v_inst_5979_, v_s_5980_, v_f_5981_, v_b_5982_);
lean_dec(v_s_5980_);
return v_res_5983_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM(lean_object* v_m_5984_, lean_object* v_inst_5985_, lean_object* v_00_u03b2_5986_, lean_object* v_s_5987_, lean_object* v_f_5988_, lean_object* v_b_5989_){
_start:
{
lean_object* v___x_5990_; 
v___x_5990_ = l_Lean_Syntax_foldArgsM___redArg(v_inst_5985_, v_s_5987_, v_f_5988_, v_b_5989_);
return v___x_5990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___boxed(lean_object* v_m_5991_, lean_object* v_inst_5992_, lean_object* v_00_u03b2_5993_, lean_object* v_s_5994_, lean_object* v_f_5995_, lean_object* v_b_5996_){
_start:
{
lean_object* v_res_5997_; 
v_res_5997_ = l_Lean_Syntax_foldArgsM(v_m_5991_, v_inst_5992_, v_00_u03b2_5993_, v_s_5994_, v_f_5995_, v_b_5996_);
lean_dec(v_s_5994_);
return v_res_5997_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg___lam__0(lean_object* v_f_5998_, lean_object* v_x1_5999_, lean_object* v_x2_6000_){
_start:
{
lean_object* v___x_6001_; 
v___x_6001_ = lean_apply_2(v_f_5998_, v_x1_5999_, v_x2_6000_);
return v___x_6001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(lean_object* v_f_6002_, lean_object* v_as_6003_, size_t v_i_6004_, size_t v_stop_6005_, lean_object* v_b_6006_){
_start:
{
uint8_t v___x_6007_; 
v___x_6007_ = lean_usize_dec_eq(v_i_6004_, v_stop_6005_);
if (v___x_6007_ == 0)
{
lean_object* v___x_6008_; lean_object* v___x_6009_; size_t v___x_6010_; size_t v___x_6011_; 
v___x_6008_ = lean_array_uget_borrowed(v_as_6003_, v_i_6004_);
lean_inc(v_f_6002_);
lean_inc(v___x_6008_);
v___x_6009_ = lean_apply_2(v_f_6002_, v___x_6008_, v_b_6006_);
v___x_6010_ = ((size_t)1ULL);
v___x_6011_ = lean_usize_add(v_i_6004_, v___x_6010_);
v_i_6004_ = v___x_6011_;
v_b_6006_ = v___x_6009_;
goto _start;
}
else
{
lean_dec(v_f_6002_);
return v_b_6006_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg___boxed(lean_object* v_f_6013_, lean_object* v_as_6014_, lean_object* v_i_6015_, lean_object* v_stop_6016_, lean_object* v_b_6017_){
_start:
{
size_t v_i_boxed_6018_; size_t v_stop_boxed_6019_; lean_object* v_res_6020_; 
v_i_boxed_6018_ = lean_unbox_usize(v_i_6015_);
lean_dec(v_i_6015_);
v_stop_boxed_6019_ = lean_unbox_usize(v_stop_6016_);
lean_dec(v_stop_6016_);
v_res_6020_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(v_f_6013_, v_as_6014_, v_i_boxed_6018_, v_stop_boxed_6019_, v_b_6017_);
lean_dec_ref(v_as_6014_);
return v_res_6020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(lean_object* v_s_6021_, lean_object* v_f_6022_, lean_object* v_b_6023_){
_start:
{
lean_object* v___x_6024_; lean_object* v___x_6025_; lean_object* v___x_6026_; uint8_t v___x_6027_; 
v___x_6024_ = l_Lean_Syntax_getArgs(v_s_6021_);
v___x_6025_ = lean_unsigned_to_nat(0u);
v___x_6026_ = lean_array_get_size(v___x_6024_);
v___x_6027_ = lean_nat_dec_lt(v___x_6025_, v___x_6026_);
if (v___x_6027_ == 0)
{
lean_dec_ref(v___x_6024_);
lean_dec(v_f_6022_);
return v_b_6023_;
}
else
{
size_t v___x_6028_; size_t v___x_6029_; lean_object* v___x_6030_; 
v___x_6028_ = ((size_t)0ULL);
v___x_6029_ = lean_usize_of_nat(v___x_6026_);
v___x_6030_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(v_f_6022_, v___x_6024_, v___x_6028_, v___x_6029_, v_b_6023_);
lean_dec_ref(v___x_6024_);
return v___x_6030_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg___boxed(lean_object* v_s_6031_, lean_object* v_f_6032_, lean_object* v_b_6033_){
_start:
{
lean_object* v_res_6034_; 
v_res_6034_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(v_s_6031_, v_f_6032_, v_b_6033_);
lean_dec(v_s_6031_);
return v_res_6034_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg(lean_object* v_s_6035_, lean_object* v_f_6036_, lean_object* v_b_6037_){
_start:
{
lean_object* v___f_6038_; lean_object* v___x_6039_; 
v___f_6038_ = lean_alloc_closure((void*)(l_Lean_Syntax_foldArgs___redArg___lam__0), 3, 1);
lean_closure_set(v___f_6038_, 0, v_f_6036_);
v___x_6039_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(v_s_6035_, v___f_6038_, v_b_6037_);
return v___x_6039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg___boxed(lean_object* v_s_6040_, lean_object* v_f_6041_, lean_object* v_b_6042_){
_start:
{
lean_object* v_res_6043_; 
v_res_6043_ = l_Lean_Syntax_foldArgs___redArg(v_s_6040_, v_f_6041_, v_b_6042_);
lean_dec(v_s_6040_);
return v_res_6043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs(lean_object* v_00_u03b2_6044_, lean_object* v_s_6045_, lean_object* v_f_6046_, lean_object* v_b_6047_){
_start:
{
lean_object* v___x_6048_; 
v___x_6048_ = l_Lean_Syntax_foldArgs___redArg(v_s_6045_, v_f_6046_, v_b_6047_);
return v___x_6048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___boxed(lean_object* v_00_u03b2_6049_, lean_object* v_s_6050_, lean_object* v_f_6051_, lean_object* v_b_6052_){
_start:
{
lean_object* v_res_6053_; 
v_res_6053_ = l_Lean_Syntax_foldArgs(v_00_u03b2_6049_, v_s_6050_, v_f_6051_, v_b_6052_);
lean_dec(v_s_6050_);
return v_res_6053_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0(lean_object* v_00_u03b2_6054_, lean_object* v_s_6055_, lean_object* v_f_6056_, lean_object* v_b_6057_){
_start:
{
lean_object* v___x_6058_; 
v___x_6058_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(v_s_6055_, v_f_6056_, v_b_6057_);
return v___x_6058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___boxed(lean_object* v_00_u03b2_6059_, lean_object* v_s_6060_, lean_object* v_f_6061_, lean_object* v_b_6062_){
_start:
{
lean_object* v_res_6063_; 
v_res_6063_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0(v_00_u03b2_6059_, v_s_6060_, v_f_6061_, v_b_6062_);
lean_dec(v_s_6060_);
return v_res_6063_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0(lean_object* v_00_u03b2_6064_, lean_object* v_f_6065_, lean_object* v_as_6066_, size_t v_i_6067_, size_t v_stop_6068_, lean_object* v_b_6069_){
_start:
{
lean_object* v___x_6070_; 
v___x_6070_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(v_f_6065_, v_as_6066_, v_i_6067_, v_stop_6068_, v_b_6069_);
return v___x_6070_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___boxed(lean_object* v_00_u03b2_6071_, lean_object* v_f_6072_, lean_object* v_as_6073_, lean_object* v_i_6074_, lean_object* v_stop_6075_, lean_object* v_b_6076_){
_start:
{
size_t v_i_boxed_6077_; size_t v_stop_boxed_6078_; lean_object* v_res_6079_; 
v_i_boxed_6077_ = lean_unbox_usize(v_i_6074_);
lean_dec(v_i_6074_);
v_stop_boxed_6078_ = lean_unbox_usize(v_stop_6075_);
lean_dec(v_stop_6075_);
v_res_6079_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0(v_00_u03b2_6071_, v_f_6072_, v_as_6073_, v_i_boxed_6077_, v_stop_boxed_6078_, v_b_6076_);
lean_dec_ref(v_as_6073_);
return v_res_6079_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg___lam__0(lean_object* v_f_6080_, lean_object* v_s_6081_, lean_object* v_x_6082_){
_start:
{
lean_object* v___x_6083_; 
v___x_6083_ = lean_apply_1(v_f_6080_, v_s_6081_);
return v___x_6083_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg(lean_object* v_inst_6084_, lean_object* v_s_6085_, lean_object* v_f_6086_){
_start:
{
lean_object* v___f_6087_; lean_object* v___x_6088_; lean_object* v___x_6089_; 
v___f_6087_ = lean_alloc_closure((void*)(l_Lean_Syntax_forArgsM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_6087_, 0, v_f_6086_);
v___x_6088_ = lean_box(0);
v___x_6089_ = l_Lean_Syntax_foldArgsM___redArg(v_inst_6084_, v_s_6085_, v___f_6087_, v___x_6088_);
return v___x_6089_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg___boxed(lean_object* v_inst_6090_, lean_object* v_s_6091_, lean_object* v_f_6092_){
_start:
{
lean_object* v_res_6093_; 
v_res_6093_ = l_Lean_Syntax_forArgsM___redArg(v_inst_6090_, v_s_6091_, v_f_6092_);
lean_dec(v_s_6091_);
return v_res_6093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM(lean_object* v_m_6094_, lean_object* v_inst_6095_, lean_object* v_s_6096_, lean_object* v_f_6097_){
_start:
{
lean_object* v___x_6098_; 
v___x_6098_ = l_Lean_Syntax_forArgsM___redArg(v_inst_6095_, v_s_6096_, v_f_6097_);
return v___x_6098_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___boxed(lean_object* v_m_6099_, lean_object* v_inst_6100_, lean_object* v_s_6101_, lean_object* v_f_6102_){
_start:
{
lean_object* v_res_6103_; 
v_res_6103_ = l_Lean_Syntax_forArgsM(v_m_6099_, v_inst_6100_, v_s_6101_, v_f_6102_);
lean_dec(v_s_6101_);
return v_res_6103_;
}
}
lean_object* runtime_initialize_Lean_Parser_Types(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Parser_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Parser_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Parser_numLitNoAntiquot = _init_l_Lean_Parser_numLitNoAntiquot();
lean_mark_persistent(l_Lean_Parser_numLitNoAntiquot);
l_Lean_Parser_hexnumNoAntiquot = _init_l_Lean_Parser_hexnumNoAntiquot();
lean_mark_persistent(l_Lean_Parser_hexnumNoAntiquot);
l_Lean_Parser_scientificLitNoAntiquot = _init_l_Lean_Parser_scientificLitNoAntiquot();
lean_mark_persistent(l_Lean_Parser_scientificLitNoAntiquot);
l_Lean_Parser_strLitNoAntiquot = _init_l_Lean_Parser_strLitNoAntiquot();
lean_mark_persistent(l_Lean_Parser_strLitNoAntiquot);
l_Lean_Parser_charLitNoAntiquot = _init_l_Lean_Parser_charLitNoAntiquot();
lean_mark_persistent(l_Lean_Parser_charLitNoAntiquot);
l_Lean_Parser_byteStrLitNoAntiquot = _init_l_Lean_Parser_byteStrLitNoAntiquot();
lean_mark_persistent(l_Lean_Parser_byteStrLitNoAntiquot);
l_Lean_Parser_nameLitNoAntiquot = _init_l_Lean_Parser_nameLitNoAntiquot();
lean_mark_persistent(l_Lean_Parser_nameLitNoAntiquot);
l_Lean_Parser_identNoAntiquot = _init_l_Lean_Parser_identNoAntiquot();
lean_mark_persistent(l_Lean_Parser_identNoAntiquot);
l_Lean_Parser_hygieneInfoNoAntiquot = _init_l_Lean_Parser_hygieneInfoNoAntiquot();
lean_mark_persistent(l_Lean_Parser_hygieneInfoNoAntiquot);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Parser_eoi = _init_l_Lean_Parser_eoi();
lean_mark_persistent(l_Lean_Parser_eoi);
l_Lean_Parser_instInhabitedLeadingIdentBehavior_default = _init_l_Lean_Parser_instInhabitedLeadingIdentBehavior_default();
l_Lean_Parser_instInhabitedLeadingIdentBehavior = _init_l_Lean_Parser_instInhabitedLeadingIdentBehavior();
l_Lean_Parser_instInhabitedParserCategory_default = _init_l_Lean_Parser_instInhabitedParserCategory_default();
lean_mark_persistent(l_Lean_Parser_instInhabitedParserCategory_default);
l_Lean_Parser_instInhabitedParserCategory = _init_l_Lean_Parser_instInhabitedParserCategory();
lean_mark_persistent(l_Lean_Parser_instInhabitedParserCategory);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_categoryParserFnRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_categoryParserFnRef);
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_categoryParserFnExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_categoryParserFnExtension);
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Parser_antiquotNestedExpr = _init_l_Lean_Parser_antiquotNestedExpr();
lean_mark_persistent(l_Lean_Parser_antiquotNestedExpr);
l_Lean_Parser_antiquotExpr = _init_l_Lean_Parser_antiquotExpr();
lean_mark_persistent(l_Lean_Parser_antiquotExpr);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Parser_fieldIdx = _init_l_Lean_Parser_fieldIdx();
lean_mark_persistent(l_Lean_Parser_fieldIdx);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Parser_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_Parser_withForbiddens___auto__1 = _init_l_Lean_Parser_withForbiddens___auto__1();
lean_mark_persistent(l_Lean_Parser_withForbiddens___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Parser_Types(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Parser_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Parser_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Parser_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Parser_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Parser_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
