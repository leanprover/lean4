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
lean_object* l_Lean_addBuiltinDocString(lean_object*, lean_object*);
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
lean_object* l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFnRef;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "categoryParserFnExtension"};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__1_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(116, 13, 93, 89, 143, 213, 101, 64)}};
static const lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1();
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
if (lean_obj_tag(v_x_8_) == 0)
{
return v_x_7_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0(lean_object* v_x_24_){
_start:
{
if (lean_obj_tag(v_x_24_) == 0)
{
lean_object* v___x_25_; 
v___x_25_ = ((lean_object*)(l_List_toString___at___00Lean_Parser_dbgTraceStateFn_spec__0___closed__0));
return v___x_25_;
}
else
{
lean_object* v_tail_26_; 
v_tail_26_ = lean_ctor_get(v_x_24_, 1);
if (lean_obj_tag(v_tail_26_) == 0)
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
else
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
if (lean_obj_tag(v_errorMsg_65_) == 0)
{
lean_object* v___x_87_; 
v___x_87_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__4));
v___y_75_ = v___x_87_;
goto v___jp_74_;
}
else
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
if (lean_obj_tag(v_x_145_) == 0)
{
if (lean_obj_tag(v_x_146_) == 0)
{
uint8_t v___x_147_; 
v___x_147_ = 1;
return v___x_147_;
}
else
{
uint8_t v___x_148_; 
v___x_148_ = 0;
return v___x_148_;
}
}
else
{
if (lean_obj_tag(v_x_146_) == 0)
{
uint8_t v___x_149_; 
v___x_149_ = 0;
return v___x_149_;
}
else
{
lean_object* v_val_150_; lean_object* v_val_151_; uint8_t v___x_152_; 
v_val_150_ = lean_ctor_get(v_x_145_, 0);
v_val_151_ = lean_ctor_get(v_x_146_, 0);
v___x_152_ = l_Lean_Parser_instBEqError_beq(v_val_150_, v_val_151_);
return v___x_152_;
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
if (lean_obj_tag(v_savedPos_x3f_292_) == 0)
{
lean_dec_ref(v_c_289_);
lean_dec_ref(v_msg_287_);
return v_s_290_;
}
else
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1(){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v___x_329_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__3));
v___x_330_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___closed__4));
v___x_331_ = l_Lean_addBuiltinDocString(v___x_329_, v___x_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1___boxed(lean_object* v_a_332_){
_start:
{
lean_object* v_res_333_; 
v_res_333_ = l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1();
return v_res_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkPrecFn(lean_object* v_prec_335_, lean_object* v_c_336_, lean_object* v_s_337_){
_start:
{
lean_object* v_toCacheableParserContext_338_; lean_object* v_prec_339_; uint8_t v___x_340_; 
v_toCacheableParserContext_338_ = lean_ctor_get(v_c_336_, 2);
v_prec_339_ = lean_ctor_get(v_toCacheableParserContext_338_, 0);
v___x_340_ = lean_nat_dec_le(v_prec_339_, v_prec_335_);
if (v___x_340_ == 0)
{
lean_object* v___x_341_; lean_object* v___x_342_; uint8_t v___x_343_; lean_object* v___x_344_; 
v___x_341_ = ((lean_object*)(l_Lean_Parser_checkPrecFn___closed__0));
v___x_342_ = lean_box(0);
v___x_343_ = 1;
v___x_344_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_337_, v___x_341_, v___x_342_, v___x_343_);
return v___x_344_;
}
else
{
return v_s_337_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkPrecFn___boxed(lean_object* v_prec_345_, lean_object* v_c_346_, lean_object* v_s_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l_Lean_Parser_checkPrecFn(v_prec_345_, v_c_346_, v_s_347_);
lean_dec_ref(v_c_346_);
lean_dec(v_prec_345_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkPrec(lean_object* v_prec_349_){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_350_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_351_ = lean_alloc_closure((void*)(l_Lean_Parser_checkPrecFn___boxed), 3, 1);
lean_closure_set(v___x_351_, 0, v_prec_349_);
v___x_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_350_);
lean_ctor_set(v___x_352_, 1, v___x_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn___redArg(lean_object* v_prec_353_, lean_object* v_s_354_){
_start:
{
lean_object* v_lhsPrec_355_; uint8_t v___x_356_; 
v_lhsPrec_355_ = lean_ctor_get(v_s_354_, 1);
v___x_356_ = lean_nat_dec_le(v_prec_353_, v_lhsPrec_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; lean_object* v___x_358_; uint8_t v___x_359_; lean_object* v___x_360_; 
v___x_357_ = ((lean_object*)(l_Lean_Parser_checkPrecFn___closed__0));
v___x_358_ = lean_box(0);
v___x_359_ = 1;
v___x_360_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_354_, v___x_357_, v___x_358_, v___x_359_);
return v___x_360_;
}
else
{
return v_s_354_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn___redArg___boxed(lean_object* v_prec_361_, lean_object* v_s_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_Lean_Parser_checkLhsPrecFn___redArg(v_prec_361_, v_s_362_);
lean_dec(v_prec_361_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn(lean_object* v_prec_364_, lean_object* v_x_365_, lean_object* v_s_366_){
_start:
{
lean_object* v___x_367_; 
v___x_367_ = l_Lean_Parser_checkLhsPrecFn___redArg(v_prec_364_, v_s_366_);
return v___x_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrecFn___boxed(lean_object* v_prec_368_, lean_object* v_x_369_, lean_object* v_s_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Lean_Parser_checkLhsPrecFn(v_prec_368_, v_x_369_, v_s_370_);
lean_dec_ref(v_x_369_);
lean_dec(v_prec_368_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLhsPrec(lean_object* v_prec_372_){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_373_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_374_ = lean_alloc_closure((void*)(l_Lean_Parser_checkLhsPrecFn___boxed), 3, 1);
lean_closure_set(v___x_374_, 0, v_prec_372_);
v___x_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_373_);
lean_ctor_set(v___x_375_, 1, v___x_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrecFn___redArg(lean_object* v_prec_376_, lean_object* v_s_377_){
_start:
{
lean_object* v_stxStack_378_; lean_object* v_pos_379_; lean_object* v_cache_380_; lean_object* v_errorMsg_381_; lean_object* v_recoveredErrors_382_; lean_object* v___x_383_; uint8_t v___x_384_; 
v_stxStack_378_ = lean_ctor_get(v_s_377_, 0);
v_pos_379_ = lean_ctor_get(v_s_377_, 2);
v_cache_380_ = lean_ctor_get(v_s_377_, 3);
v_errorMsg_381_ = lean_ctor_get(v_s_377_, 4);
v_recoveredErrors_382_ = lean_ctor_get(v_s_377_, 5);
v___x_383_ = lean_box(0);
v___x_384_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_381_, v___x_383_);
if (v___x_384_ == 0)
{
lean_dec(v_prec_376_);
return v_s_377_;
}
else
{
lean_object* v___x_386_; uint8_t v_isShared_387_; uint8_t v_isSharedCheck_391_; 
lean_inc_ref(v_recoveredErrors_382_);
lean_inc(v_errorMsg_381_);
lean_inc_ref(v_cache_380_);
lean_inc(v_pos_379_);
lean_inc_ref(v_stxStack_378_);
v_isSharedCheck_391_ = !lean_is_exclusive(v_s_377_);
if (v_isSharedCheck_391_ == 0)
{
lean_object* v_unused_392_; lean_object* v_unused_393_; lean_object* v_unused_394_; lean_object* v_unused_395_; lean_object* v_unused_396_; lean_object* v_unused_397_; 
v_unused_392_ = lean_ctor_get(v_s_377_, 5);
lean_dec(v_unused_392_);
v_unused_393_ = lean_ctor_get(v_s_377_, 4);
lean_dec(v_unused_393_);
v_unused_394_ = lean_ctor_get(v_s_377_, 3);
lean_dec(v_unused_394_);
v_unused_395_ = lean_ctor_get(v_s_377_, 2);
lean_dec(v_unused_395_);
v_unused_396_ = lean_ctor_get(v_s_377_, 1);
lean_dec(v_unused_396_);
v_unused_397_ = lean_ctor_get(v_s_377_, 0);
lean_dec(v_unused_397_);
v___x_386_ = v_s_377_;
v_isShared_387_ = v_isSharedCheck_391_;
goto v_resetjp_385_;
}
else
{
lean_dec(v_s_377_);
v___x_386_ = lean_box(0);
v_isShared_387_ = v_isSharedCheck_391_;
goto v_resetjp_385_;
}
v_resetjp_385_:
{
lean_object* v___x_389_; 
if (v_isShared_387_ == 0)
{
lean_ctor_set(v___x_386_, 1, v_prec_376_);
v___x_389_ = v___x_386_;
goto v_reusejp_388_;
}
else
{
lean_object* v_reuseFailAlloc_390_; 
v_reuseFailAlloc_390_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_390_, 0, v_stxStack_378_);
lean_ctor_set(v_reuseFailAlloc_390_, 1, v_prec_376_);
lean_ctor_set(v_reuseFailAlloc_390_, 2, v_pos_379_);
lean_ctor_set(v_reuseFailAlloc_390_, 3, v_cache_380_);
lean_ctor_set(v_reuseFailAlloc_390_, 4, v_errorMsg_381_);
lean_ctor_set(v_reuseFailAlloc_390_, 5, v_recoveredErrors_382_);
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
}
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrecFn(lean_object* v_prec_398_, lean_object* v_x_399_, lean_object* v_s_400_){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = l_Lean_Parser_setLhsPrecFn___redArg(v_prec_398_, v_s_400_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrecFn___boxed(lean_object* v_prec_402_, lean_object* v_x_403_, lean_object* v_s_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l_Lean_Parser_setLhsPrecFn(v_prec_402_, v_x_403_, v_s_404_);
lean_dec_ref(v_x_403_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setLhsPrec(lean_object* v_prec_406_){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_407_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_408_ = lean_alloc_closure((void*)(l_Lean_Parser_setLhsPrecFn___boxed), 3, 1);
lean_closure_set(v___x_408_, 0, v_prec_406_);
v___x_409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_407_);
lean_ctor_set(v___x_409_, 1, v___x_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth_spec__0(lean_object* v_a_410_){
_start:
{
lean_object* v___x_411_; 
v___x_411_ = lean_nat_to_int(v_a_410_);
return v___x_411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0(lean_object* v_i_412_, lean_object* v_c_413_){
_start:
{
lean_object* v_prec_414_; lean_object* v_quotDepth_415_; uint8_t v_suppressInsideQuot_416_; lean_object* v_savedPos_x3f_417_; lean_object* v_forbiddenTks_418_; lean_object* v___x_420_; uint8_t v_isShared_421_; uint8_t v_isSharedCheck_428_; 
v_prec_414_ = lean_ctor_get(v_c_413_, 0);
v_quotDepth_415_ = lean_ctor_get(v_c_413_, 1);
v_suppressInsideQuot_416_ = lean_ctor_get_uint8(v_c_413_, sizeof(void*)*4);
v_savedPos_x3f_417_ = lean_ctor_get(v_c_413_, 2);
v_forbiddenTks_418_ = lean_ctor_get(v_c_413_, 3);
v_isSharedCheck_428_ = !lean_is_exclusive(v_c_413_);
if (v_isSharedCheck_428_ == 0)
{
v___x_420_ = v_c_413_;
v_isShared_421_ = v_isSharedCheck_428_;
goto v_resetjp_419_;
}
else
{
lean_inc(v_forbiddenTks_418_);
lean_inc(v_savedPos_x3f_417_);
lean_inc(v_quotDepth_415_);
lean_inc(v_prec_414_);
lean_dec(v_c_413_);
v___x_420_ = lean_box(0);
v_isShared_421_ = v_isSharedCheck_428_;
goto v_resetjp_419_;
}
v_resetjp_419_:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_426_; 
v___x_422_ = lean_nat_to_int(v_quotDepth_415_);
v___x_423_ = lean_int_add(v___x_422_, v_i_412_);
lean_dec(v___x_422_);
v___x_424_ = l_Int_toNat(v___x_423_);
lean_dec(v___x_423_);
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 1, v___x_424_);
v___x_426_ = v___x_420_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v_prec_414_);
lean_ctor_set(v_reuseFailAlloc_427_, 1, v___x_424_);
lean_ctor_set(v_reuseFailAlloc_427_, 2, v_savedPos_x3f_417_);
lean_ctor_set(v_reuseFailAlloc_427_, 3, v_forbiddenTks_418_);
lean_ctor_set_uint8(v_reuseFailAlloc_427_, sizeof(void*)*4, v_suppressInsideQuot_416_);
v___x_426_ = v_reuseFailAlloc_427_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
return v___x_426_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0___boxed(lean_object* v_i_429_, lean_object* v_c_430_){
_start:
{
lean_object* v_res_431_; 
v_res_431_ = l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0(v_i_429_, v_c_430_);
lean_dec(v_i_429_);
return v_res_431_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth(lean_object* v_i_432_, lean_object* v_p_433_){
_start:
{
lean_object* v___f_434_; lean_object* v___x_435_; 
v___f_434_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0___boxed), 2, 1);
lean_closure_set(v___f_434_, 0, v_i_432_);
v___x_435_ = l_Lean_Parser_adaptCacheableContext(v___f_434_, v_p_433_);
return v___x_435_;
}
}
static lean_object* _init_l_Lean_Parser_incQuotDepth___closed__0(void){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = lean_unsigned_to_nat(1u);
v___x_437_ = lean_nat_to_int(v___x_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_incQuotDepth(lean_object* v_p_438_){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_439_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___x_440_ = l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth(v___x_439_, v_p_438_);
return v___x_440_;
}
}
static lean_object* _init_l_Lean_Parser_decQuotDepth___closed__0(void){
_start:
{
lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_441_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___x_442_ = lean_int_neg(v___x_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_decQuotDepth(lean_object* v_p_443_){
_start:
{
lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_444_ = lean_obj_once(&l_Lean_Parser_decQuotDepth___closed__0, &l_Lean_Parser_decQuotDepth___closed__0_once, _init_l_Lean_Parser_decQuotDepth___closed__0);
v___x_445_ = l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth(v___x_444_, v_p_443_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_suppressInsideQuot___lam__0(lean_object* v_c_446_){
_start:
{
lean_object* v_prec_447_; lean_object* v_quotDepth_448_; lean_object* v_savedPos_x3f_449_; lean_object* v_forbiddenTks_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v_prec_447_ = lean_ctor_get(v_c_446_, 0);
v_quotDepth_448_ = lean_ctor_get(v_c_446_, 1);
v_savedPos_x3f_449_ = lean_ctor_get(v_c_446_, 2);
v_forbiddenTks_450_ = lean_ctor_get(v_c_446_, 3);
v___x_451_ = lean_unsigned_to_nat(0u);
v___x_452_ = lean_nat_dec_eq(v_quotDepth_448_, v___x_451_);
if (v___x_452_ == 0)
{
return v_c_446_;
}
else
{
lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_459_; 
lean_inc_ref(v_forbiddenTks_450_);
lean_inc(v_savedPos_x3f_449_);
lean_inc(v_quotDepth_448_);
lean_inc(v_prec_447_);
v_isSharedCheck_459_ = !lean_is_exclusive(v_c_446_);
if (v_isSharedCheck_459_ == 0)
{
lean_object* v_unused_460_; lean_object* v_unused_461_; lean_object* v_unused_462_; lean_object* v_unused_463_; 
v_unused_460_ = lean_ctor_get(v_c_446_, 3);
lean_dec(v_unused_460_);
v_unused_461_ = lean_ctor_get(v_c_446_, 2);
lean_dec(v_unused_461_);
v_unused_462_ = lean_ctor_get(v_c_446_, 1);
lean_dec(v_unused_462_);
v_unused_463_ = lean_ctor_get(v_c_446_, 0);
lean_dec(v_unused_463_);
v___x_454_ = v_c_446_;
v_isShared_455_ = v_isSharedCheck_459_;
goto v_resetjp_453_;
}
else
{
lean_dec(v_c_446_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_459_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v___x_457_; 
if (v_isShared_455_ == 0)
{
v___x_457_ = v___x_454_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_prec_447_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v_quotDepth_448_);
lean_ctor_set(v_reuseFailAlloc_458_, 2, v_savedPos_x3f_449_);
lean_ctor_set(v_reuseFailAlloc_458_, 3, v_forbiddenTks_450_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
lean_ctor_set_uint8(v___x_457_, sizeof(void*)*4, v___x_452_);
return v___x_457_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_suppressInsideQuot(lean_object* v_a_465_){
_start:
{
lean_object* v___f_466_; lean_object* v___x_467_; 
v___f_466_ = ((lean_object*)(l_Lean_Parser_suppressInsideQuot___closed__0));
v___x_467_ = l_Lean_Parser_adaptCacheableContext(v___f_466_, v_a_465_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingNode(lean_object* v_n_468_, lean_object* v_prec_469_, lean_object* v_p_470_){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
lean_inc(v_prec_469_);
v___x_471_ = l_Lean_Parser_checkPrec(v_prec_469_);
v___x_472_ = l_Lean_Parser_node(v_n_468_, v_p_470_);
v___x_473_ = l_Lean_Parser_setLhsPrec(v_prec_469_);
v___x_474_ = l_Lean_Parser_andthen(v___x_472_, v___x_473_);
v___x_475_ = l_Lean_Parser_andthen(v___x_471_, v___x_474_);
return v___x_475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingNodeAux(lean_object* v_n_476_, lean_object* v_p_477_){
_start:
{
lean_object* v_info_478_; lean_object* v_fn_479_; lean_object* v___x_481_; uint8_t v_isShared_482_; uint8_t v_isSharedCheck_488_; 
v_info_478_ = lean_ctor_get(v_p_477_, 0);
v_fn_479_ = lean_ctor_get(v_p_477_, 1);
v_isSharedCheck_488_ = !lean_is_exclusive(v_p_477_);
if (v_isSharedCheck_488_ == 0)
{
v___x_481_ = v_p_477_;
v_isShared_482_ = v_isSharedCheck_488_;
goto v_resetjp_480_;
}
else
{
lean_inc(v_fn_479_);
lean_inc(v_info_478_);
lean_dec(v_p_477_);
v___x_481_ = lean_box(0);
v_isShared_482_ = v_isSharedCheck_488_;
goto v_resetjp_480_;
}
v_resetjp_480_:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_486_; 
lean_inc(v_n_476_);
v___x_483_ = l_Lean_Parser_nodeInfo(v_n_476_, v_info_478_);
v___x_484_ = lean_alloc_closure((void*)(l_Lean_Parser_trailingNodeFn), 4, 2);
lean_closure_set(v___x_484_, 0, v_n_476_);
lean_closure_set(v___x_484_, 1, v_fn_479_);
if (v_isShared_482_ == 0)
{
lean_ctor_set(v___x_481_, 1, v___x_484_);
lean_ctor_set(v___x_481_, 0, v___x_483_);
v___x_486_ = v___x_481_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v___x_483_);
lean_ctor_set(v_reuseFailAlloc_487_, 1, v___x_484_);
v___x_486_ = v_reuseFailAlloc_487_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
return v___x_486_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingNode(lean_object* v_n_489_, lean_object* v_prec_490_, lean_object* v_lhsPrec_491_, lean_object* v_p_492_){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; 
lean_inc(v_prec_490_);
v___x_493_ = l_Lean_Parser_checkPrec(v_prec_490_);
v___x_494_ = l_Lean_Parser_checkLhsPrec(v_lhsPrec_491_);
v___x_495_ = l_Lean_Parser_trailingNodeAux(v_n_489_, v_p_492_);
v___x_496_ = l_Lean_Parser_setLhsPrec(v_prec_490_);
v___x_497_ = l_Lean_Parser_andthen(v___x_495_, v___x_496_);
v___x_498_ = l_Lean_Parser_andthen(v___x_494_, v___x_497_);
v___x_499_ = l_Lean_Parser_andthen(v___x_493_, v___x_498_);
return v___x_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mergeOrElseErrors(lean_object* v_s_500_, lean_object* v_error1_501_, lean_object* v_iniPos_502_, uint8_t v_mergeErrors_503_){
_start:
{
lean_object* v_stxStack_504_; lean_object* v_lhsPrec_505_; lean_object* v_pos_506_; lean_object* v_cache_507_; lean_object* v_errorMsg_508_; lean_object* v_recoveredErrors_509_; lean_object* v___y_511_; 
v_stxStack_504_ = lean_ctor_get(v_s_500_, 0);
v_lhsPrec_505_ = lean_ctor_get(v_s_500_, 1);
v_pos_506_ = lean_ctor_get(v_s_500_, 2);
v_cache_507_ = lean_ctor_get(v_s_500_, 3);
v_errorMsg_508_ = lean_ctor_get(v_s_500_, 4);
v_recoveredErrors_509_ = lean_ctor_get(v_s_500_, 5);
if (lean_obj_tag(v_errorMsg_508_) == 1)
{
lean_object* v_val_514_; uint8_t v_decide_515_; 
v_val_514_ = lean_ctor_get(v_errorMsg_508_, 0);
v_decide_515_ = lean_nat_dec_eq(v_pos_506_, v_iniPos_502_);
if (v_decide_515_ == 0)
{
lean_dec_ref(v_error1_501_);
return v_s_500_;
}
else
{
lean_inc(v_val_514_);
lean_inc_ref(v_recoveredErrors_509_);
lean_inc_ref(v_cache_507_);
lean_inc(v_pos_506_);
lean_inc(v_lhsPrec_505_);
lean_inc_ref(v_stxStack_504_);
lean_dec_ref(v_s_500_);
if (v_mergeErrors_503_ == 0)
{
lean_dec_ref(v_error1_501_);
v___y_511_ = v_val_514_;
goto v___jp_510_;
}
else
{
lean_object* v___x_516_; 
v___x_516_ = l_Lean_Parser_Error_merge(v_error1_501_, v_val_514_);
v___y_511_ = v___x_516_;
goto v___jp_510_;
}
}
}
else
{
lean_dec_ref(v_error1_501_);
return v_s_500_;
}
v___jp_510_:
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_512_, 0, v___y_511_);
v___x_513_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_513_, 0, v_stxStack_504_);
lean_ctor_set(v___x_513_, 1, v_lhsPrec_505_);
lean_ctor_set(v___x_513_, 2, v_pos_506_);
lean_ctor_set(v___x_513_, 3, v_cache_507_);
lean_ctor_set(v___x_513_, 4, v___x_512_);
lean_ctor_set(v___x_513_, 5, v_recoveredErrors_509_);
return v___x_513_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mergeOrElseErrors___boxed(lean_object* v_s_517_, lean_object* v_error1_518_, lean_object* v_iniPos_519_, lean_object* v_mergeErrors_520_){
_start:
{
uint8_t v_mergeErrors_boxed_521_; lean_object* v_res_522_; 
v_mergeErrors_boxed_521_ = lean_unbox(v_mergeErrors_520_);
v_res_522_ = l_Lean_Parser_mergeOrElseErrors(v_s_517_, v_error1_518_, v_iniPos_519_, v_mergeErrors_boxed_521_);
lean_dec(v_iniPos_519_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorIdx___impl(uint8_t v_x_523_){
_start:
{
lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_524_ = lean_box(v_x_523_);
v___x_525_ = lean_obj_tag_nat(v___x_524_);
lean_dec(v___x_524_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorIdx___impl___boxed(lean_object* v_x_526_){
_start:
{
uint8_t v_x_4__boxed_527_; lean_object* v_res_528_; 
v_x_4__boxed_527_ = lean_unbox(v_x_526_);
v_res_528_ = l_Lean_Parser_OrElseOnAntiquotBehavior_ctorIdx___impl(v_x_4__boxed_527_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg(lean_object* v_k_529_){
_start:
{
lean_inc(v_k_529_);
return v_k_529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg___boxed(lean_object* v_k_530_){
_start:
{
lean_object* v_res_531_; 
v_res_531_ = l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___redArg(v_k_530_);
lean_dec(v_k_530_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim(lean_object* v_motive_532_, lean_object* v_ctorIdx_533_, uint8_t v_t_534_, lean_object* v_h_535_, lean_object* v_k_536_){
_start:
{
lean_inc(v_k_536_);
return v_k_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim___boxed(lean_object* v_motive_537_, lean_object* v_ctorIdx_538_, lean_object* v_t_539_, lean_object* v_h_540_, lean_object* v_k_541_){
_start:
{
uint8_t v_t_boxed_542_; lean_object* v_res_543_; 
v_t_boxed_542_ = lean_unbox(v_t_539_);
v_res_543_ = l_Lean_Parser_OrElseOnAntiquotBehavior_ctorElim(v_motive_537_, v_ctorIdx_538_, v_t_boxed_542_, v_h_540_, v_k_541_);
lean_dec(v_k_541_);
lean_dec(v_ctorIdx_538_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg(lean_object* v_acceptLhs_544_){
_start:
{
lean_inc(v_acceptLhs_544_);
return v_acceptLhs_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg___boxed(lean_object* v_acceptLhs_545_){
_start:
{
lean_object* v_res_546_; 
v_res_546_ = l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___redArg(v_acceptLhs_545_);
lean_dec(v_acceptLhs_545_);
return v_res_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim(lean_object* v_motive_547_, uint8_t v_t_548_, lean_object* v_h_549_, lean_object* v_acceptLhs_550_){
_start:
{
lean_inc(v_acceptLhs_550_);
return v_acceptLhs_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim___boxed(lean_object* v_motive_551_, lean_object* v_t_552_, lean_object* v_h_553_, lean_object* v_acceptLhs_554_){
_start:
{
uint8_t v_t_boxed_555_; lean_object* v_res_556_; 
v_t_boxed_555_ = lean_unbox(v_t_552_);
v_res_556_ = l_Lean_Parser_OrElseOnAntiquotBehavior_acceptLhs_elim(v_motive_551_, v_t_boxed_555_, v_h_553_, v_acceptLhs_554_);
lean_dec(v_acceptLhs_554_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg(lean_object* v_takeLongest_557_){
_start:
{
lean_inc(v_takeLongest_557_);
return v_takeLongest_557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg___boxed(lean_object* v_takeLongest_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___redArg(v_takeLongest_558_);
lean_dec(v_takeLongest_558_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim(lean_object* v_motive_560_, uint8_t v_t_561_, lean_object* v_h_562_, lean_object* v_takeLongest_563_){
_start:
{
lean_inc(v_takeLongest_563_);
return v_takeLongest_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim___boxed(lean_object* v_motive_564_, lean_object* v_t_565_, lean_object* v_h_566_, lean_object* v_takeLongest_567_){
_start:
{
uint8_t v_t_boxed_568_; lean_object* v_res_569_; 
v_t_boxed_568_ = lean_unbox(v_t_565_);
v_res_569_ = l_Lean_Parser_OrElseOnAntiquotBehavior_takeLongest_elim(v_motive_564_, v_t_boxed_568_, v_h_566_, v_takeLongest_567_);
lean_dec(v_takeLongest_567_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg(lean_object* v_merge_570_){
_start:
{
lean_inc(v_merge_570_);
return v_merge_570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg___boxed(lean_object* v_merge_571_){
_start:
{
lean_object* v_res_572_; 
v_res_572_ = l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___redArg(v_merge_571_);
lean_dec(v_merge_571_);
return v_res_572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim(lean_object* v_motive_573_, uint8_t v_t_574_, lean_object* v_h_575_, lean_object* v_merge_576_){
_start:
{
lean_inc(v_merge_576_);
return v_merge_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim___boxed(lean_object* v_motive_577_, lean_object* v_t_578_, lean_object* v_h_579_, lean_object* v_merge_580_){
_start:
{
uint8_t v_t_boxed_581_; lean_object* v_res_582_; 
v_t_boxed_581_ = lean_unbox(v_t_578_);
v_res_582_ = l_Lean_Parser_OrElseOnAntiquotBehavior_merge_elim(v_motive_577_, v_t_boxed_581_, v_h_579_, v_merge_580_);
lean_dec(v_merge_580_);
return v_res_582_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(uint8_t v_x_583_, uint8_t v_y_584_){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_585_ = lean_box(v_x_583_);
v___x_586_ = lean_obj_tag_nat(v___x_585_);
lean_dec(v___x_585_);
v___x_587_ = lean_box(v_y_584_);
v___x_588_ = lean_obj_tag_nat(v___x_587_);
lean_dec(v___x_587_);
v___x_589_ = lean_nat_dec_eq(v___x_586_, v___x_588_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq___boxed(lean_object* v_x_590_, lean_object* v_y_591_){
_start:
{
uint8_t v_x_24__boxed_592_; uint8_t v_y_25__boxed_593_; uint8_t v_res_594_; lean_object* v_r_595_; 
v_x_24__boxed_592_ = lean_unbox(v_x_590_);
v_y_25__boxed_593_ = lean_unbox(v_y_591_);
v_res_594_ = l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(v_x_24__boxed_592_, v_y_25__boxed_593_);
v_r_595_ = lean_box(v_res_594_);
return v_r_595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFnCore___lam__0(lean_object* v_stx_601_, lean_object* v_s_602_){
_start:
{
lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_603_ = ((lean_object*)(l_Lean_Parser_orelseFnCore___lam__0___closed__1));
lean_inc(v_stx_601_);
v___x_604_ = l_Lean_Syntax_isOfKind(v_stx_601_, v___x_603_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; 
v___x_605_ = l_Lean_Parser_ParserState_pushSyntax(v_s_602_, v_stx_601_);
return v___x_605_;
}
else
{
lean_object* v_stxStack_606_; lean_object* v_lhsPrec_607_; lean_object* v_pos_608_; lean_object* v_cache_609_; lean_object* v_errorMsg_610_; lean_object* v_recoveredErrors_611_; lean_object* v___x_613_; uint8_t v_isShared_614_; uint8_t v_isSharedCheck_629_; 
v_stxStack_606_ = lean_ctor_get(v_s_602_, 0);
v_lhsPrec_607_ = lean_ctor_get(v_s_602_, 1);
v_pos_608_ = lean_ctor_get(v_s_602_, 2);
v_cache_609_ = lean_ctor_get(v_s_602_, 3);
v_errorMsg_610_ = lean_ctor_get(v_s_602_, 4);
v_recoveredErrors_611_ = lean_ctor_get(v_s_602_, 5);
v_isSharedCheck_629_ = !lean_is_exclusive(v_s_602_);
if (v_isSharedCheck_629_ == 0)
{
v___x_613_ = v_s_602_;
v_isShared_614_ = v_isSharedCheck_629_;
goto v_resetjp_612_;
}
else
{
lean_inc(v_recoveredErrors_611_);
lean_inc(v_errorMsg_610_);
lean_inc(v_cache_609_);
lean_inc(v_pos_608_);
lean_inc(v_lhsPrec_607_);
lean_inc(v_stxStack_606_);
lean_dec(v_s_602_);
v___x_613_ = lean_box(0);
v_isShared_614_ = v_isSharedCheck_629_;
goto v_resetjp_612_;
}
v_resetjp_612_:
{
lean_object* v_raw_615_; lean_object* v_drop_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_628_; 
v_raw_615_ = lean_ctor_get(v_stxStack_606_, 0);
v_drop_616_ = lean_ctor_get(v_stxStack_606_, 1);
v_isSharedCheck_628_ = !lean_is_exclusive(v_stxStack_606_);
if (v_isSharedCheck_628_ == 0)
{
v___x_618_ = v_stxStack_606_;
v_isShared_619_ = v_isSharedCheck_628_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_drop_616_);
lean_inc(v_raw_615_);
lean_dec(v_stxStack_606_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_628_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_623_; 
v___x_620_ = l_Lean_Syntax_getArgs(v_stx_601_);
lean_dec(v_stx_601_);
v___x_621_ = l_Array_append___redArg(v_raw_615_, v___x_620_);
lean_dec_ref(v___x_620_);
if (v_isShared_619_ == 0)
{
lean_ctor_set(v___x_618_, 0, v___x_621_);
v___x_623_ = v___x_618_;
goto v_reusejp_622_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v___x_621_);
lean_ctor_set(v_reuseFailAlloc_627_, 1, v_drop_616_);
v___x_623_ = v_reuseFailAlloc_627_;
goto v_reusejp_622_;
}
v_reusejp_622_:
{
lean_object* v___x_625_; 
if (v_isShared_614_ == 0)
{
lean_ctor_set(v___x_613_, 0, v___x_623_);
v___x_625_ = v___x_613_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v___x_623_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v_lhsPrec_607_);
lean_ctor_set(v_reuseFailAlloc_626_, 2, v_pos_608_);
lean_ctor_set(v_reuseFailAlloc_626_, 3, v_cache_609_);
lean_ctor_set(v_reuseFailAlloc_626_, 4, v_errorMsg_610_);
lean_ctor_set(v_reuseFailAlloc_626_, 5, v_recoveredErrors_611_);
v___x_625_ = v_reuseFailAlloc_626_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
return v___x_625_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFnCore(lean_object* v_p_630_, lean_object* v_q_631_, uint8_t v_antiquotBehavior_632_, lean_object* v_c_633_, lean_object* v_s_634_){
_start:
{
lean_object* v_pos_635_; lean_object* v_iniSz_636_; lean_object* v_s_637_; lean_object* v_errorMsg_638_; 
v_pos_635_ = lean_ctor_get(v_s_634_, 2);
lean_inc(v_pos_635_);
v_iniSz_636_ = l_Lean_Parser_ParserState_stackSize(v_s_634_);
lean_inc_ref(v_c_633_);
v_s_637_ = lean_apply_2(v_p_630_, v_c_633_, v_s_634_);
v_errorMsg_638_ = lean_ctor_get(v_s_637_, 4);
lean_inc(v_errorMsg_638_);
if (lean_obj_tag(v_errorMsg_638_) == 0)
{
lean_object* v_stxStack_639_; lean_object* v_pos_640_; uint8_t v___x_641_; uint8_t v___x_642_; 
v_stxStack_639_ = lean_ctor_get(v_s_637_, 0);
lean_inc_ref(v_stxStack_639_);
v_pos_640_ = lean_ctor_get(v_s_637_, 2);
lean_inc(v_pos_640_);
v___x_641_ = 0;
v___x_642_ = l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(v_antiquotBehavior_632_, v___x_641_);
if (v___x_642_ == 0)
{
lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; uint8_t v___x_646_; 
v___x_643_ = l_Lean_Parser_ParserState_stackSize(v_s_637_);
v___x_644_ = lean_unsigned_to_nat(1u);
v___x_645_ = lean_nat_add(v_iniSz_636_, v___x_644_);
v___x_646_ = lean_nat_dec_eq(v___x_643_, v___x_645_);
lean_dec(v___x_643_);
if (v___x_646_ == 0)
{
lean_dec(v___x_645_);
lean_dec(v_pos_640_);
lean_dec_ref(v_stxStack_639_);
lean_dec(v_iniSz_636_);
lean_dec(v_pos_635_);
lean_dec_ref(v_c_633_);
lean_dec_ref(v_q_631_);
return v_s_637_;
}
else
{
lean_object* v_pBack_647_; uint8_t v___x_648_; 
v_pBack_647_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_639_);
lean_dec_ref(v_stxStack_639_);
lean_inc(v_pBack_647_);
v___x_648_ = l_Lean_Syntax_isAntiquots(v_pBack_647_);
if (v___x_648_ == 0)
{
lean_dec(v_pBack_647_);
lean_dec(v___x_645_);
lean_dec(v_pos_640_);
lean_dec(v_iniSz_636_);
lean_dec(v_pos_635_);
lean_dec_ref(v_c_633_);
lean_dec_ref(v_q_631_);
return v_s_637_;
}
else
{
lean_object* v_s_649_; lean_object* v_s_650_; lean_object* v_stxStack_654_; lean_object* v_pos_655_; lean_object* v_errorMsg_656_; uint8_t v___x_657_; 
v_s_649_ = l_Lean_Parser_ParserState_restore(v_s_637_, v_iniSz_636_, v_pos_635_);
v_s_650_ = lean_apply_2(v_q_631_, v_c_633_, v_s_649_);
v_stxStack_654_ = lean_ctor_get(v_s_650_, 0);
lean_inc_ref(v_stxStack_654_);
v_pos_655_ = lean_ctor_get(v_s_650_, 2);
lean_inc(v_pos_655_);
v_errorMsg_656_ = lean_ctor_get(v_s_650_, 4);
lean_inc(v_errorMsg_656_);
v___x_657_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_656_, v_errorMsg_638_);
lean_dec(v_errorMsg_656_);
if (v___x_657_ == 0)
{
lean_object* v___x_658_; lean_object* v___x_659_; 
lean_dec(v_pos_655_);
lean_dec_ref(v_stxStack_654_);
lean_dec(v___x_645_);
v___x_658_ = l_Lean_Parser_ParserState_restore(v_s_650_, v_iniSz_636_, v_pos_640_);
lean_dec(v_iniSz_636_);
v___x_659_ = l_Lean_Parser_ParserState_pushSyntax(v___x_658_, v_pBack_647_);
return v___x_659_;
}
else
{
lean_object* v___x_660_; uint8_t v___x_661_; 
v___x_660_ = lean_nat_add(v_pos_640_, v___x_644_);
v___x_661_ = lean_nat_dec_le(v___x_660_, v_pos_655_);
lean_dec(v___x_660_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; uint8_t v___x_663_; 
v___x_662_ = lean_nat_add(v_pos_655_, v___x_644_);
lean_dec(v_pos_655_);
v___x_663_ = lean_nat_dec_le(v___x_662_, v_pos_640_);
lean_dec(v___x_662_);
if (v___x_663_ == 0)
{
uint8_t v___x_664_; uint8_t v___x_665_; 
v___x_664_ = 2;
v___x_665_ = l_Lean_Parser_instBEqOrElseOnAntiquotBehavior_beq(v_antiquotBehavior_632_, v___x_664_);
if (v___x_665_ == 0)
{
lean_dec_ref(v_stxStack_654_);
lean_dec(v___x_645_);
goto v___jp_651_;
}
else
{
lean_object* v___x_666_; uint8_t v___x_667_; 
v___x_666_ = l_Lean_Parser_ParserState_stackSize(v_s_650_);
v___x_667_ = lean_nat_dec_eq(v___x_666_, v___x_645_);
lean_dec(v___x_645_);
lean_dec(v___x_666_);
if (v___x_667_ == 0)
{
lean_dec_ref(v_stxStack_654_);
goto v___jp_651_;
}
else
{
lean_object* v___x_668_; uint8_t v___x_669_; 
v___x_668_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_654_);
lean_dec_ref(v_stxStack_654_);
lean_inc(v___x_668_);
v___x_669_ = l_Lean_Syntax_isAntiquots(v___x_668_);
if (v___x_669_ == 0)
{
lean_dec(v___x_668_);
goto v___jp_651_;
}
else
{
lean_object* v_s_670_; lean_object* v_s_671_; lean_object* v_s_672_; lean_object* v___x_673_; lean_object* v___x_674_; 
lean_dec(v_pos_640_);
v_s_670_ = l_Lean_Parser_ParserState_popSyntax(v_s_650_);
v_s_671_ = l_Lean_Parser_orelseFnCore___lam__0(v_pBack_647_, v_s_670_);
v_s_672_ = l_Lean_Parser_orelseFnCore___lam__0(v___x_668_, v_s_671_);
v___x_673_ = ((lean_object*)(l_Lean_Parser_orelseFnCore___lam__0___closed__1));
v___x_674_ = l_Lean_Parser_ParserState_mkNode(v_s_672_, v___x_673_, v_iniSz_636_);
lean_dec(v_iniSz_636_);
return v___x_674_;
}
}
}
}
else
{
lean_dec_ref(v_stxStack_654_);
lean_dec(v___x_645_);
goto v___jp_651_;
}
}
else
{
lean_dec(v_pos_655_);
lean_dec_ref(v_stxStack_654_);
lean_dec(v_pBack_647_);
lean_dec(v___x_645_);
lean_dec(v_pos_640_);
lean_dec(v_iniSz_636_);
return v_s_650_;
}
}
v___jp_651_:
{
lean_object* v___x_652_; lean_object* v___x_653_; 
v___x_652_ = l_Lean_Parser_ParserState_restore(v_s_650_, v_iniSz_636_, v_pos_640_);
lean_dec(v_iniSz_636_);
v___x_653_ = l_Lean_Parser_ParserState_pushSyntax(v___x_652_, v_pBack_647_);
return v___x_653_;
}
}
}
}
else
{
lean_dec(v_pos_640_);
lean_dec_ref(v_stxStack_639_);
lean_dec(v_iniSz_636_);
lean_dec(v_pos_635_);
lean_dec_ref(v_c_633_);
lean_dec_ref(v_q_631_);
return v_s_637_;
}
}
else
{
lean_object* v_pos_675_; lean_object* v_val_676_; uint8_t v_decide_677_; 
v_pos_675_ = lean_ctor_get(v_s_637_, 2);
lean_inc(v_pos_675_);
v_val_676_ = lean_ctor_get(v_errorMsg_638_, 0);
lean_inc(v_val_676_);
lean_dec_ref_known(v_errorMsg_638_, 1);
v_decide_677_ = lean_nat_dec_eq(v_pos_675_, v_pos_635_);
lean_dec(v_pos_675_);
if (v_decide_677_ == 0)
{
lean_dec(v_val_676_);
lean_dec(v_iniSz_636_);
lean_dec(v_pos_635_);
lean_dec_ref(v_c_633_);
lean_dec_ref(v_q_631_);
return v_s_637_;
}
else
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
lean_inc(v_pos_635_);
v___x_678_ = l_Lean_Parser_ParserState_restore(v_s_637_, v_iniSz_636_, v_pos_635_);
lean_dec(v_iniSz_636_);
v___x_679_ = lean_apply_2(v_q_631_, v_c_633_, v___x_678_);
v___x_680_ = l_Lean_Parser_mergeOrElseErrors(v___x_679_, v_val_676_, v_pos_635_, v_decide_677_);
lean_dec(v_pos_635_);
return v___x_680_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFnCore___boxed(lean_object* v_p_681_, lean_object* v_q_682_, lean_object* v_antiquotBehavior_683_, lean_object* v_c_684_, lean_object* v_s_685_){
_start:
{
uint8_t v_antiquotBehavior_boxed_686_; lean_object* v_res_687_; 
v_antiquotBehavior_boxed_686_ = lean_unbox(v_antiquotBehavior_683_);
v_res_687_ = l_Lean_Parser_orelseFnCore(v_p_681_, v_q_682_, v_antiquotBehavior_boxed_686_, v_c_684_, v_s_685_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseFn(lean_object* v_p_688_, lean_object* v_q_689_, lean_object* v_a_690_, lean_object* v_a_691_){
_start:
{
uint8_t v___x_692_; lean_object* v___x_693_; 
v___x_692_ = 2;
v___x_693_ = l_Lean_Parser_orelseFnCore(v_p_688_, v_q_689_, v___x_692_, v_a_690_, v_a_691_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelseInfo(lean_object* v_p_694_, lean_object* v_q_695_){
_start:
{
lean_object* v_collectTokens_696_; lean_object* v_collectKinds_697_; lean_object* v_firstTokens_698_; lean_object* v_collectTokens_699_; lean_object* v_collectKinds_700_; lean_object* v_firstTokens_701_; lean_object* v___x_703_; uint8_t v_isShared_704_; uint8_t v_isSharedCheck_711_; 
v_collectTokens_696_ = lean_ctor_get(v_p_694_, 0);
lean_inc_ref(v_collectTokens_696_);
v_collectKinds_697_ = lean_ctor_get(v_p_694_, 1);
lean_inc_ref(v_collectKinds_697_);
v_firstTokens_698_ = lean_ctor_get(v_p_694_, 2);
lean_inc(v_firstTokens_698_);
lean_dec_ref(v_p_694_);
v_collectTokens_699_ = lean_ctor_get(v_q_695_, 0);
v_collectKinds_700_ = lean_ctor_get(v_q_695_, 1);
v_firstTokens_701_ = lean_ctor_get(v_q_695_, 2);
v_isSharedCheck_711_ = !lean_is_exclusive(v_q_695_);
if (v_isSharedCheck_711_ == 0)
{
v___x_703_ = v_q_695_;
v_isShared_704_ = v_isSharedCheck_711_;
goto v_resetjp_702_;
}
else
{
lean_inc(v_firstTokens_701_);
lean_inc(v_collectKinds_700_);
lean_inc(v_collectTokens_699_);
lean_dec(v_q_695_);
v___x_703_ = lean_box(0);
v_isShared_704_ = v_isSharedCheck_711_;
goto v_resetjp_702_;
}
v_resetjp_702_:
{
lean_object* v___f_705_; lean_object* v___f_706_; lean_object* v___x_707_; lean_object* v___x_709_; 
v___f_705_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__0), 3, 2);
lean_closure_set(v___f_705_, 0, v_collectKinds_700_);
lean_closure_set(v___f_705_, 1, v_collectKinds_697_);
v___f_706_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__1), 3, 2);
lean_closure_set(v___f_706_, 0, v_collectTokens_699_);
lean_closure_set(v___f_706_, 1, v_collectTokens_696_);
v___x_707_ = l_Lean_Parser_FirstTokens_merge(v_firstTokens_698_, v_firstTokens_701_);
if (v_isShared_704_ == 0)
{
lean_ctor_set(v___x_703_, 2, v___x_707_);
lean_ctor_set(v___x_703_, 1, v___f_705_);
lean_ctor_set(v___x_703_, 0, v___f_706_);
v___x_709_ = v___x_703_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___f_706_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v___f_705_);
lean_ctor_set(v_reuseFailAlloc_710_, 2, v___x_707_);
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
LEAN_EXPORT lean_object* l_Lean_Parser_instOrElseParserFn___lam__0(lean_object* v_p1_712_, lean_object* v_p2_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_716_ = lean_box(0);
v___x_717_ = lean_apply_1(v_p2_713_, v___x_716_);
v___x_718_ = l_Lean_Parser_orelseFn(v_p1_712_, v___x_717_, v___y_714_, v___y_715_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_orelse(lean_object* v_p_721_, lean_object* v_q_722_){
_start:
{
lean_object* v_info_723_; lean_object* v_fn_724_; lean_object* v_info_725_; lean_object* v_fn_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_735_; 
v_info_723_ = lean_ctor_get(v_p_721_, 0);
lean_inc_ref(v_info_723_);
v_fn_724_ = lean_ctor_get(v_p_721_, 1);
lean_inc_ref(v_fn_724_);
lean_dec_ref(v_p_721_);
v_info_725_ = lean_ctor_get(v_q_722_, 0);
v_fn_726_ = lean_ctor_get(v_q_722_, 1);
v_isSharedCheck_735_ = !lean_is_exclusive(v_q_722_);
if (v_isSharedCheck_735_ == 0)
{
v___x_728_ = v_q_722_;
v_isShared_729_ = v_isSharedCheck_735_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_fn_726_);
lean_inc(v_info_725_);
lean_dec(v_q_722_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_735_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_733_; 
v___x_730_ = l_Lean_Parser_orelseInfo(v_info_723_, v_info_725_);
v___x_731_ = lean_alloc_closure((void*)(l_Lean_Parser_orelseFn), 4, 2);
lean_closure_set(v___x_731_, 0, v_fn_724_);
lean_closure_set(v___x_731_, 1, v_fn_726_);
if (v_isShared_729_ == 0)
{
lean_ctor_set(v___x_728_, 1, v___x_731_);
lean_ctor_set(v___x_728_, 0, v___x_730_);
v___x_733_ = v___x_728_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_734_; 
v_reuseFailAlloc_734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_734_, 0, v___x_730_);
lean_ctor_set(v_reuseFailAlloc_734_, 1, v___x_731_);
v___x_733_ = v_reuseFailAlloc_734_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
return v___x_733_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1(){
_start:
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
v___x_743_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__1));
v___x_744_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___closed__2));
v___x_745_ = l_Lean_addBuiltinDocString(v___x_743_, v___x_744_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1___boxed(lean_object* v_a_746_){
_start:
{
lean_object* v_res_747_; 
v_res_747_ = l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1(){
_start:
{
lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_804_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__1));
v___x_805_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___closed__2));
v___x_806_ = l_Lean_addBuiltinDocString(v___x_804_, v___x_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1___boxed(lean_object* v_a_807_){
_start:
{
lean_object* v_res_808_; 
v_res_808_ = l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1();
return v_res_808_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqRecoveryContext_beq(lean_object* v_x_809_, lean_object* v_x_810_){
_start:
{
lean_object* v_initialPos_811_; lean_object* v_initialSize_812_; lean_object* v_initialPos_813_; lean_object* v_initialSize_814_; uint8_t v_decide_815_; 
v_initialPos_811_ = lean_ctor_get(v_x_809_, 0);
v_initialSize_812_ = lean_ctor_get(v_x_809_, 1);
v_initialPos_813_ = lean_ctor_get(v_x_810_, 0);
v_initialSize_814_ = lean_ctor_get(v_x_810_, 1);
v_decide_815_ = lean_nat_dec_eq(v_initialPos_811_, v_initialPos_813_);
if (v_decide_815_ == 0)
{
return v_decide_815_;
}
else
{
uint8_t v___x_816_; 
v___x_816_ = lean_nat_dec_eq(v_initialSize_812_, v_initialSize_814_);
return v___x_816_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqRecoveryContext_beq___boxed(lean_object* v_x_817_, lean_object* v_x_818_){
_start:
{
uint8_t v_res_819_; lean_object* v_r_820_; 
v_res_819_ = l_Lean_Parser_instBEqRecoveryContext_beq(v_x_817_, v_x_818_);
lean_dec_ref(v_x_818_);
lean_dec_ref(v_x_817_);
v_r_820_ = lean_box(v_res_819_);
return v_r_820_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instDecidableEqRecoveryContext_decEq(lean_object* v_x_823_, lean_object* v_x_824_){
_start:
{
lean_object* v_initialPos_825_; lean_object* v_initialSize_826_; lean_object* v_initialPos_827_; lean_object* v_initialSize_828_; uint8_t v_decide_829_; 
v_initialPos_825_ = lean_ctor_get(v_x_823_, 0);
v_initialSize_826_ = lean_ctor_get(v_x_823_, 1);
v_initialPos_827_ = lean_ctor_get(v_x_824_, 0);
v_initialSize_828_ = lean_ctor_get(v_x_824_, 1);
v_decide_829_ = lean_nat_dec_eq(v_initialPos_825_, v_initialPos_827_);
if (v_decide_829_ == 0)
{
return v_decide_829_;
}
else
{
uint8_t v___x_830_; 
v___x_830_ = lean_nat_dec_eq(v_initialSize_826_, v_initialSize_828_);
return v___x_830_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instDecidableEqRecoveryContext_decEq___boxed(lean_object* v_x_831_, lean_object* v_x_832_){
_start:
{
uint8_t v_res_833_; lean_object* v_r_834_; 
v_res_833_ = l_Lean_Parser_instDecidableEqRecoveryContext_decEq(v_x_831_, v_x_832_);
lean_dec_ref(v_x_832_);
lean_dec_ref(v_x_831_);
v_r_834_ = lean_box(v_res_833_);
return v_r_834_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instDecidableEqRecoveryContext(lean_object* v_x_835_, lean_object* v_x_836_){
_start:
{
uint8_t v___x_837_; 
v___x_837_ = l_Lean_Parser_instDecidableEqRecoveryContext_decEq(v_x_835_, v_x_836_);
return v___x_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instDecidableEqRecoveryContext___boxed(lean_object* v_x_838_, lean_object* v_x_839_){
_start:
{
uint8_t v_res_840_; lean_object* v_r_841_; 
v_res_840_ = l_Lean_Parser_instDecidableEqRecoveryContext(v_x_838_, v_x_839_);
lean_dec_ref(v_x_839_);
lean_dec_ref(v_x_838_);
v_r_841_ = lean_box(v_res_840_);
return v_r_841_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_855_ = lean_unsigned_to_nat(14u);
v___x_856_ = lean_nat_to_int(v___x_855_);
return v___x_856_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_869_; lean_object* v___x_870_; 
v___x_869_ = lean_unsigned_to_nat(15u);
v___x_870_ = lean_nat_to_int(v___x_869_);
return v___x_870_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_871_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__0));
v___x_872_ = lean_string_length(v___x_871_);
return v___x_872_;
}
}
static lean_object* _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18(void){
_start:
{
lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_873_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__17);
v___x_874_ = lean_nat_to_int(v___x_873_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr___redArg(lean_object* v_x_877_){
_start:
{
lean_object* v_initialPos_878_; lean_object* v_initialSize_879_; lean_object* v___x_881_; uint8_t v_isShared_882_; uint8_t v_isSharedCheck_917_; 
v_initialPos_878_ = lean_ctor_get(v_x_877_, 0);
v_initialSize_879_ = lean_ctor_get(v_x_877_, 1);
v_isSharedCheck_917_ = !lean_is_exclusive(v_x_877_);
if (v_isSharedCheck_917_ == 0)
{
v___x_881_ = v_x_877_;
v_isShared_882_ = v_isSharedCheck_917_;
goto v_resetjp_880_;
}
else
{
lean_inc(v_initialSize_879_);
lean_inc(v_initialPos_878_);
lean_dec(v_x_877_);
v___x_881_ = lean_box(0);
v_isShared_882_ = v_isSharedCheck_917_;
goto v_resetjp_880_;
}
v_resetjp_880_:
{
lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_890_; 
v___x_883_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__5));
v___x_884_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__6));
v___x_885_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__7);
v___x_886_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__9));
v___x_887_ = l_Nat_reprFast(v_initialPos_878_);
lean_dec(v_initialPos_878_);
v___x_888_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_888_, 0, v___x_887_);
if (v_isShared_882_ == 0)
{
lean_ctor_set_tag(v___x_881_, 5);
lean_ctor_set(v___x_881_, 1, v___x_888_);
lean_ctor_set(v___x_881_, 0, v___x_886_);
v___x_890_ = v___x_881_;
goto v_reusejp_889_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v___x_886_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v___x_888_);
v___x_890_ = v_reuseFailAlloc_916_;
goto v_reusejp_889_;
}
v_reusejp_889_:
{
lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; uint8_t v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_891_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__11));
v___x_892_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_892_, 0, v___x_890_);
lean_ctor_set(v___x_892_, 1, v___x_891_);
v___x_893_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_893_, 0, v___x_885_);
lean_ctor_set(v___x_893_, 1, v___x_892_);
v___x_894_ = 0;
v___x_895_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_895_, 0, v___x_893_);
lean_ctor_set_uint8(v___x_895_, sizeof(void*)*1, v___x_894_);
v___x_896_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_896_, 0, v___x_884_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
v___x_897_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__13));
v___x_898_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_896_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
v___x_899_ = lean_box(1);
v___x_900_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_898_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
v___x_901_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__15));
v___x_902_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_900_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
v___x_903_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_903_, 0, v___x_902_);
lean_ctor_set(v___x_903_, 1, v___x_883_);
v___x_904_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__16);
v___x_905_ = l_Nat_reprFast(v_initialSize_879_);
lean_dec(v_initialSize_879_);
v___x_906_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_906_, 0, v___x_905_);
v___x_907_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_904_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
v___x_908_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_908_, 0, v___x_907_);
lean_ctor_set_uint8(v___x_908_, sizeof(void*)*1, v___x_894_);
v___x_909_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_909_, 0, v___x_903_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
v___x_910_ = lean_obj_once(&l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18, &l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18_once, _init_l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__18);
v___x_911_ = ((lean_object*)(l_Lean_Parser_instReprRecoveryContext_repr___redArg___closed__19));
v___x_912_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_912_, 0, v___x_911_);
lean_ctor_set(v___x_912_, 1, v___x_909_);
v___x_913_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_913_, 0, v___x_912_);
lean_ctor_set(v___x_913_, 1, v___x_891_);
v___x_914_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_914_, 0, v___x_910_);
lean_ctor_set(v___x_914_, 1, v___x_913_);
v___x_915_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_915_, 0, v___x_914_);
lean_ctor_set_uint8(v___x_915_, sizeof(void*)*1, v___x_894_);
return v___x_915_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr(lean_object* v_x_918_, lean_object* v_prec_919_){
_start:
{
lean_object* v___x_920_; 
v___x_920_ = l_Lean_Parser_instReprRecoveryContext_repr___redArg(v_x_918_);
return v___x_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprRecoveryContext_repr___boxed(lean_object* v_x_921_, lean_object* v_prec_922_){
_start:
{
lean_object* v_res_923_; 
v_res_923_ = l_Lean_Parser_instReprRecoveryContext_repr(v_x_921_, v_prec_922_);
lean_dec(v_prec_922_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recoverFn(lean_object* v_p_926_, lean_object* v_recover_927_, lean_object* v_c_928_, lean_object* v_s_929_){
_start:
{
lean_object* v_stxStack_930_; lean_object* v_pos_931_; lean_object* v_s_932_; lean_object* v_errorMsg_933_; 
v_stxStack_930_ = lean_ctor_get(v_s_929_, 0);
lean_inc_ref(v_stxStack_930_);
v_pos_931_ = lean_ctor_get(v_s_929_, 2);
lean_inc(v_pos_931_);
lean_inc_ref(v_c_928_);
v_s_932_ = lean_apply_2(v_p_926_, v_c_928_, v_s_929_);
v_errorMsg_933_ = lean_ctor_get(v_s_932_, 4);
lean_inc(v_errorMsg_933_);
if (lean_obj_tag(v_errorMsg_933_) == 1)
{
lean_object* v_stxStack_934_; lean_object* v_lhsPrec_935_; lean_object* v_pos_936_; lean_object* v_cache_937_; lean_object* v_recoveredErrors_938_; lean_object* v_val_939_; lean_object* v_iniSz_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v_s_x27_944_; lean_object* v_stxStack_945_; lean_object* v_pos_946_; lean_object* v_errorMsg_947_; lean_object* v___x_949_; uint8_t v_isShared_950_; uint8_t v_isSharedCheck_958_; 
v_stxStack_934_ = lean_ctor_get(v_s_932_, 0);
lean_inc_ref(v_stxStack_934_);
v_lhsPrec_935_ = lean_ctor_get(v_s_932_, 1);
lean_inc_n(v_lhsPrec_935_, 2);
v_pos_936_ = lean_ctor_get(v_s_932_, 2);
lean_inc(v_pos_936_);
v_cache_937_ = lean_ctor_get(v_s_932_, 3);
lean_inc_ref_n(v_cache_937_, 2);
v_recoveredErrors_938_ = lean_ctor_get(v_s_932_, 5);
lean_inc_ref_n(v_recoveredErrors_938_, 2);
v_val_939_ = lean_ctor_get(v_errorMsg_933_, 0);
lean_inc(v_val_939_);
lean_dec_ref_known(v_errorMsg_933_, 1);
v_iniSz_940_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_930_);
lean_dec_ref(v_stxStack_930_);
v___x_941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_941_, 0, v_pos_931_);
lean_ctor_set(v___x_941_, 1, v_iniSz_940_);
v___x_942_ = lean_box(0);
v___x_943_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_943_, 0, v_stxStack_934_);
lean_ctor_set(v___x_943_, 1, v_lhsPrec_935_);
lean_ctor_set(v___x_943_, 2, v_pos_936_);
lean_ctor_set(v___x_943_, 3, v_cache_937_);
lean_ctor_set(v___x_943_, 4, v___x_942_);
lean_ctor_set(v___x_943_, 5, v_recoveredErrors_938_);
v_s_x27_944_ = lean_apply_3(v_recover_927_, v___x_941_, v_c_928_, v___x_943_);
v_stxStack_945_ = lean_ctor_get(v_s_x27_944_, 0);
v_pos_946_ = lean_ctor_get(v_s_x27_944_, 2);
v_errorMsg_947_ = lean_ctor_get(v_s_x27_944_, 4);
v_isSharedCheck_958_ = !lean_is_exclusive(v_s_x27_944_);
if (v_isSharedCheck_958_ == 0)
{
lean_object* v_unused_959_; lean_object* v_unused_960_; lean_object* v_unused_961_; 
v_unused_959_ = lean_ctor_get(v_s_x27_944_, 5);
lean_dec(v_unused_959_);
v_unused_960_ = lean_ctor_get(v_s_x27_944_, 3);
lean_dec(v_unused_960_);
v_unused_961_ = lean_ctor_get(v_s_x27_944_, 1);
lean_dec(v_unused_961_);
v___x_949_ = v_s_x27_944_;
v_isShared_950_ = v_isSharedCheck_958_;
goto v_resetjp_948_;
}
else
{
lean_inc(v_errorMsg_947_);
lean_inc(v_pos_946_);
lean_inc(v_stxStack_945_);
lean_dec(v_s_x27_944_);
v___x_949_ = lean_box(0);
v_isShared_950_ = v_isSharedCheck_958_;
goto v_resetjp_948_;
}
v_resetjp_948_:
{
uint8_t v___x_951_; 
v___x_951_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_947_, v___x_942_);
lean_dec(v_errorMsg_947_);
if (v___x_951_ == 0)
{
lean_del_object(v___x_949_);
lean_dec(v_pos_946_);
lean_dec_ref(v_stxStack_945_);
lean_dec(v_val_939_);
lean_dec_ref(v_recoveredErrors_938_);
lean_dec_ref(v_cache_937_);
lean_dec(v_lhsPrec_935_);
return v_s_932_;
}
else
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_956_; 
lean_dec_ref(v_s_932_);
lean_inc_ref(v_stxStack_945_);
v___x_952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_952_, 0, v_stxStack_945_);
lean_ctor_set(v___x_952_, 1, v_val_939_);
lean_inc(v_pos_946_);
v___x_953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_953_, 0, v_pos_946_);
lean_ctor_set(v___x_953_, 1, v___x_952_);
v___x_954_ = lean_array_push(v_recoveredErrors_938_, v___x_953_);
if (v_isShared_950_ == 0)
{
lean_ctor_set(v___x_949_, 5, v___x_954_);
lean_ctor_set(v___x_949_, 4, v___x_942_);
lean_ctor_set(v___x_949_, 3, v_cache_937_);
lean_ctor_set(v___x_949_, 1, v_lhsPrec_935_);
v___x_956_ = v___x_949_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v_stxStack_945_);
lean_ctor_set(v_reuseFailAlloc_957_, 1, v_lhsPrec_935_);
lean_ctor_set(v_reuseFailAlloc_957_, 2, v_pos_946_);
lean_ctor_set(v_reuseFailAlloc_957_, 3, v_cache_937_);
lean_ctor_set(v_reuseFailAlloc_957_, 4, v___x_942_);
lean_ctor_set(v_reuseFailAlloc_957_, 5, v___x_954_);
v___x_956_ = v_reuseFailAlloc_957_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
return v___x_956_;
}
}
}
}
else
{
lean_dec(v_errorMsg_933_);
lean_dec(v_pos_931_);
lean_dec_ref(v_stxStack_930_);
lean_dec_ref(v_c_928_);
lean_dec_ref(v_recover_927_);
return v_s_932_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover_x27___lam__0(lean_object* v_handler_962_, lean_object* v_s_963_, lean_object* v___y_964_, lean_object* v___y_965_){
_start:
{
lean_object* v___x_966_; lean_object* v_fn_967_; lean_object* v___x_968_; 
v___x_966_ = lean_apply_1(v_handler_962_, v_s_963_);
v_fn_967_ = lean_ctor_get(v___x_966_, 1);
lean_inc_ref(v_fn_967_);
lean_dec_ref(v___x_966_);
v___x_968_ = lean_apply_2(v_fn_967_, v___y_964_, v___y_965_);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover_x27(lean_object* v_parser_969_, lean_object* v_handler_970_){
_start:
{
lean_object* v_info_971_; lean_object* v_fn_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_981_; 
v_info_971_ = lean_ctor_get(v_parser_969_, 0);
v_fn_972_ = lean_ctor_get(v_parser_969_, 1);
v_isSharedCheck_981_ = !lean_is_exclusive(v_parser_969_);
if (v_isSharedCheck_981_ == 0)
{
v___x_974_ = v_parser_969_;
v_isShared_975_ = v_isSharedCheck_981_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_fn_972_);
lean_inc(v_info_971_);
lean_dec(v_parser_969_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_981_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___f_976_; lean_object* v___x_977_; lean_object* v___x_979_; 
v___f_976_ = lean_alloc_closure((void*)(l_Lean_Parser_recover_x27___lam__0), 4, 1);
lean_closure_set(v___f_976_, 0, v_handler_970_);
v___x_977_ = lean_alloc_closure((void*)(l_Lean_Parser_recoverFn), 4, 2);
lean_closure_set(v___x_977_, 0, v_fn_972_);
lean_closure_set(v___x_977_, 1, v___f_976_);
if (v_isShared_975_ == 0)
{
lean_ctor_set(v___x_974_, 1, v___x_977_);
v___x_979_ = v___x_974_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v_info_971_);
lean_ctor_set(v_reuseFailAlloc_980_, 1, v___x_977_);
v___x_979_ = v_reuseFailAlloc_980_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
return v___x_979_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1(){
_start:
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_989_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__1));
v___x_990_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___closed__2));
v___x_991_ = l_Lean_addBuiltinDocString(v___x_989_, v___x_990_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1___boxed(lean_object* v_a_992_){
_start:
{
lean_object* v_res_993_; 
v_res_993_ = l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1();
return v_res_993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover___lam__0(lean_object* v_handler_994_, lean_object* v_x_995_){
_start:
{
lean_inc_ref(v_handler_994_);
return v_handler_994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover___lam__0___boxed(lean_object* v_handler_996_, lean_object* v_x_997_){
_start:
{
lean_object* v_res_998_; 
v_res_998_ = l_Lean_Parser_recover___lam__0(v_handler_996_, v_x_997_);
lean_dec_ref(v_x_997_);
lean_dec_ref(v_handler_996_);
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_recover(lean_object* v_parser_999_, lean_object* v_handler_1000_){
_start:
{
lean_object* v___f_1001_; lean_object* v___x_1002_; 
v___f_1001_ = lean_alloc_closure((void*)(l_Lean_Parser_recover___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1001_, 0, v_handler_1000_);
v___x_1002_ = l_Lean_Parser_recover_x27(v_parser_999_, v___f_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1(){
_start:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v___x_1010_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__1));
v___x_1011_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___closed__2));
v___x_1012_ = l_Lean_addBuiltinDocString(v___x_1010_, v___x_1011_);
return v___x_1012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1___boxed(lean_object* v_a_1013_){
_start:
{
lean_object* v_res_1014_; 
v_res_1014_ = l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1();
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_optionalFn(lean_object* v_p_1018_, lean_object* v_c_1019_, lean_object* v_s_1020_){
_start:
{
lean_object* v_pos_1021_; lean_object* v_iniSz_1022_; lean_object* v___y_1024_; lean_object* v_s_1027_; lean_object* v_pos_1028_; lean_object* v_errorMsg_1029_; lean_object* v___x_1030_; uint8_t v___x_1031_; 
v_pos_1021_ = lean_ctor_get(v_s_1020_, 2);
lean_inc(v_pos_1021_);
v_iniSz_1022_ = l_Lean_Parser_ParserState_stackSize(v_s_1020_);
v_s_1027_ = lean_apply_2(v_p_1018_, v_c_1019_, v_s_1020_);
v_pos_1028_ = lean_ctor_get(v_s_1027_, 2);
lean_inc(v_pos_1028_);
v_errorMsg_1029_ = lean_ctor_get(v_s_1027_, 4);
lean_inc(v_errorMsg_1029_);
v___x_1030_ = lean_box(0);
v___x_1031_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1029_, v___x_1030_);
lean_dec(v_errorMsg_1029_);
if (v___x_1031_ == 0)
{
uint8_t v_decide_1032_; 
v_decide_1032_ = lean_nat_dec_eq(v_pos_1028_, v_pos_1021_);
lean_dec(v_pos_1028_);
if (v_decide_1032_ == 0)
{
lean_dec(v_pos_1021_);
v___y_1024_ = v_s_1027_;
goto v___jp_1023_;
}
else
{
lean_object* v___x_1033_; 
v___x_1033_ = l_Lean_Parser_ParserState_restore(v_s_1027_, v_iniSz_1022_, v_pos_1021_);
v___y_1024_ = v___x_1033_;
goto v___jp_1023_;
}
}
else
{
lean_dec(v_pos_1028_);
lean_dec(v_pos_1021_);
v___y_1024_ = v_s_1027_;
goto v___jp_1023_;
}
v___jp_1023_:
{
lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1025_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1026_ = l_Lean_Parser_ParserState_mkNode(v___y_1024_, v___x_1025_, v_iniSz_1022_);
lean_dec(v_iniSz_1022_);
return v___x_1026_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_optionalInfo(lean_object* v_p_1034_){
_start:
{
lean_object* v_collectTokens_1035_; lean_object* v_collectKinds_1036_; lean_object* v_firstTokens_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1045_; 
v_collectTokens_1035_ = lean_ctor_get(v_p_1034_, 0);
v_collectKinds_1036_ = lean_ctor_get(v_p_1034_, 1);
v_firstTokens_1037_ = lean_ctor_get(v_p_1034_, 2);
v_isSharedCheck_1045_ = !lean_is_exclusive(v_p_1034_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_1039_ = v_p_1034_;
v_isShared_1040_ = v_isSharedCheck_1045_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_firstTokens_1037_);
lean_inc(v_collectKinds_1036_);
lean_inc(v_collectTokens_1035_);
lean_dec(v_p_1034_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1045_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
lean_object* v___x_1041_; lean_object* v___x_1043_; 
v___x_1041_ = l_Lean_Parser_FirstTokens_toOptional(v_firstTokens_1037_);
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 2, v___x_1041_);
v___x_1043_ = v___x_1039_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v_collectTokens_1035_);
lean_ctor_set(v_reuseFailAlloc_1044_, 1, v_collectKinds_1036_);
lean_ctor_set(v_reuseFailAlloc_1044_, 2, v___x_1041_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
return v___x_1043_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_optionalNoAntiquot(lean_object* v_p_1046_){
_start:
{
lean_object* v_info_1047_; lean_object* v_fn_1048_; lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1057_; 
v_info_1047_ = lean_ctor_get(v_p_1046_, 0);
v_fn_1048_ = lean_ctor_get(v_p_1046_, 1);
v_isSharedCheck_1057_ = !lean_is_exclusive(v_p_1046_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1050_ = v_p_1046_;
v_isShared_1051_ = v_isSharedCheck_1057_;
goto v_resetjp_1049_;
}
else
{
lean_inc(v_fn_1048_);
lean_inc(v_info_1047_);
lean_dec(v_p_1046_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1057_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1055_; 
v___x_1052_ = l_Lean_Parser_optionalInfo(v_info_1047_);
v___x_1053_ = lean_alloc_closure((void*)(l_Lean_Parser_optionalFn), 3, 1);
lean_closure_set(v___x_1053_, 0, v_fn_1048_);
if (v_isShared_1051_ == 0)
{
lean_ctor_set(v___x_1050_, 1, v___x_1053_);
lean_ctor_set(v___x_1050_, 0, v___x_1052_);
v___x_1055_ = v___x_1050_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v___x_1052_);
lean_ctor_set(v_reuseFailAlloc_1056_, 1, v___x_1053_);
v___x_1055_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
return v___x_1055_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_lookaheadFn(lean_object* v_p_1058_, lean_object* v_c_1059_, lean_object* v_s_1060_){
_start:
{
lean_object* v_pos_1061_; lean_object* v_iniSz_1062_; lean_object* v_s_1063_; lean_object* v_errorMsg_1064_; lean_object* v___x_1065_; uint8_t v___x_1066_; 
v_pos_1061_ = lean_ctor_get(v_s_1060_, 2);
lean_inc(v_pos_1061_);
v_iniSz_1062_ = l_Lean_Parser_ParserState_stackSize(v_s_1060_);
v_s_1063_ = lean_apply_2(v_p_1058_, v_c_1059_, v_s_1060_);
v_errorMsg_1064_ = lean_ctor_get(v_s_1063_, 4);
lean_inc(v_errorMsg_1064_);
v___x_1065_ = lean_box(0);
v___x_1066_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1064_, v___x_1065_);
lean_dec(v_errorMsg_1064_);
if (v___x_1066_ == 0)
{
lean_dec(v_iniSz_1062_);
lean_dec(v_pos_1061_);
return v_s_1063_;
}
else
{
lean_object* v___x_1067_; 
v___x_1067_ = l_Lean_Parser_ParserState_restore(v_s_1063_, v_iniSz_1062_, v_pos_1061_);
lean_dec(v_iniSz_1062_);
return v___x_1067_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_lookahead(lean_object* v_p_1068_){
_start:
{
lean_object* v_info_1069_; lean_object* v_fn_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1078_; 
v_info_1069_ = lean_ctor_get(v_p_1068_, 0);
v_fn_1070_ = lean_ctor_get(v_p_1068_, 1);
v_isSharedCheck_1078_ = !lean_is_exclusive(v_p_1068_);
if (v_isSharedCheck_1078_ == 0)
{
v___x_1072_ = v_p_1068_;
v_isShared_1073_ = v_isSharedCheck_1078_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_fn_1070_);
lean_inc(v_info_1069_);
lean_dec(v_p_1068_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1078_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1074_; lean_object* v___x_1076_; 
v___x_1074_ = lean_alloc_closure((void*)(l_Lean_Parser_lookaheadFn), 3, 1);
lean_closure_set(v___x_1074_, 0, v_fn_1070_);
if (v_isShared_1073_ == 0)
{
lean_ctor_set(v___x_1072_, 1, v___x_1074_);
v___x_1076_ = v___x_1072_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1077_; 
v_reuseFailAlloc_1077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1077_, 0, v_info_1069_);
lean_ctor_set(v_reuseFailAlloc_1077_, 1, v___x_1074_);
v___x_1076_ = v_reuseFailAlloc_1077_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
return v___x_1076_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1(){
_start:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1086_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__1));
v___x_1087_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___closed__2));
v___x_1088_ = l_Lean_addBuiltinDocString(v___x_1086_, v___x_1087_);
return v___x_1088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1___boxed(lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1();
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedByFn(lean_object* v_p_1092_, lean_object* v_msg_1093_, lean_object* v_c_1094_, lean_object* v_s_1095_){
_start:
{
lean_object* v_pos_1096_; lean_object* v_iniSz_1097_; lean_object* v_s_1098_; lean_object* v_errorMsg_1099_; lean_object* v___x_1100_; uint8_t v___x_1101_; 
v_pos_1096_ = lean_ctor_get(v_s_1095_, 2);
lean_inc(v_pos_1096_);
v_iniSz_1097_ = l_Lean_Parser_ParserState_stackSize(v_s_1095_);
v_s_1098_ = lean_apply_2(v_p_1092_, v_c_1094_, v_s_1095_);
v_errorMsg_1099_ = lean_ctor_get(v_s_1098_, 4);
lean_inc(v_errorMsg_1099_);
v___x_1100_ = lean_box(0);
v___x_1101_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1099_, v___x_1100_);
lean_dec(v_errorMsg_1099_);
if (v___x_1101_ == 0)
{
lean_object* v___x_1102_; 
v___x_1102_ = l_Lean_Parser_ParserState_restore(v_s_1098_, v_iniSz_1097_, v_pos_1096_);
lean_dec(v_iniSz_1097_);
return v___x_1102_;
}
else
{
lean_object* v_s_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; 
v_s_1103_ = l_Lean_Parser_ParserState_restore(v_s_1098_, v_iniSz_1097_, v_pos_1096_);
lean_dec(v_iniSz_1097_);
v___x_1104_ = ((lean_object*)(l_Lean_Parser_notFollowedByFn___closed__0));
v___x_1105_ = lean_string_append(v___x_1104_, v_msg_1093_);
v___x_1106_ = lean_box(0);
v___x_1107_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1103_, v___x_1105_, v___x_1106_, v___x_1101_);
return v___x_1107_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedByFn___boxed(lean_object* v_p_1108_, lean_object* v_msg_1109_, lean_object* v_c_1110_, lean_object* v_s_1111_){
_start:
{
lean_object* v_res_1112_; 
v_res_1112_ = l_Lean_Parser_notFollowedByFn(v_p_1108_, v_msg_1109_, v_c_1110_, v_s_1111_);
lean_dec_ref(v_msg_1109_);
return v_res_1112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_notFollowedBy(lean_object* v_p_1113_, lean_object* v_msg_1114_){
_start:
{
lean_object* v_fn_1115_; lean_object* v___x_1117_; uint8_t v_isShared_1118_; uint8_t v_isSharedCheck_1124_; 
v_fn_1115_ = lean_ctor_get(v_p_1113_, 1);
v_isSharedCheck_1124_ = !lean_is_exclusive(v_p_1113_);
if (v_isSharedCheck_1124_ == 0)
{
lean_object* v_unused_1125_; 
v_unused_1125_ = lean_ctor_get(v_p_1113_, 0);
lean_dec(v_unused_1125_);
v___x_1117_ = v_p_1113_;
v_isShared_1118_ = v_isSharedCheck_1124_;
goto v_resetjp_1116_;
}
else
{
lean_inc(v_fn_1115_);
lean_dec(v_p_1113_);
v___x_1117_ = lean_box(0);
v_isShared_1118_ = v_isSharedCheck_1124_;
goto v_resetjp_1116_;
}
v_resetjp_1116_:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1122_; 
v___x_1119_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_1120_ = lean_alloc_closure((void*)(l_Lean_Parser_notFollowedByFn___boxed), 4, 2);
lean_closure_set(v___x_1120_, 0, v_fn_1115_);
lean_closure_set(v___x_1120_, 1, v_msg_1114_);
if (v_isShared_1118_ == 0)
{
lean_ctor_set(v___x_1117_, 1, v___x_1120_);
lean_ctor_set(v___x_1117_, 0, v___x_1119_);
v___x_1122_ = v___x_1117_;
goto v_reusejp_1121_;
}
else
{
lean_object* v_reuseFailAlloc_1123_; 
v_reuseFailAlloc_1123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1123_, 0, v___x_1119_);
lean_ctor_set(v_reuseFailAlloc_1123_, 1, v___x_1120_);
v___x_1122_ = v_reuseFailAlloc_1123_;
goto v_reusejp_1121_;
}
v_reusejp_1121_:
{
return v___x_1122_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1(){
_start:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
v___x_1133_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__1));
v___x_1134_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___closed__2));
v___x_1135_ = l_Lean_addBuiltinDocString(v___x_1133_, v___x_1134_);
return v___x_1135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1___boxed(lean_object* v_a_1136_){
_start:
{
lean_object* v_res_1137_; 
v_res_1137_ = l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1();
return v_res_1137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_manyAux(lean_object* v_p_1139_, lean_object* v_c_1140_, lean_object* v_s_1141_){
_start:
{
lean_object* v_pos_1142_; lean_object* v_iniSz_1143_; lean_object* v_s_1144_; lean_object* v_pos_1145_; lean_object* v_errorMsg_1146_; lean_object* v___x_1147_; uint8_t v___x_1148_; 
v_pos_1142_ = lean_ctor_get(v_s_1141_, 2);
lean_inc(v_pos_1142_);
v_iniSz_1143_ = l_Lean_Parser_ParserState_stackSize(v_s_1141_);
lean_inc_ref(v_p_1139_);
lean_inc_ref(v_c_1140_);
v_s_1144_ = lean_apply_2(v_p_1139_, v_c_1140_, v_s_1141_);
v_pos_1145_ = lean_ctor_get(v_s_1144_, 2);
lean_inc(v_pos_1145_);
v_errorMsg_1146_ = lean_ctor_get(v_s_1144_, 4);
lean_inc(v_errorMsg_1146_);
v___x_1147_ = lean_box(0);
v___x_1148_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1146_, v___x_1147_);
lean_dec(v_errorMsg_1146_);
if (v___x_1148_ == 0)
{
uint8_t v_decide_1149_; 
lean_dec_ref(v_c_1140_);
lean_dec_ref(v_p_1139_);
v_decide_1149_ = lean_nat_dec_eq(v_pos_1142_, v_pos_1145_);
lean_dec(v_pos_1145_);
if (v_decide_1149_ == 0)
{
lean_dec(v_iniSz_1143_);
lean_dec(v_pos_1142_);
return v_s_1144_;
}
else
{
lean_object* v___x_1150_; 
v___x_1150_ = l_Lean_Parser_ParserState_restore(v_s_1144_, v_iniSz_1143_, v_pos_1142_);
lean_dec(v_iniSz_1143_);
return v___x_1150_;
}
}
else
{
uint8_t v_decide_1151_; 
v_decide_1151_ = lean_nat_dec_eq(v_pos_1142_, v_pos_1145_);
lean_dec(v_pos_1145_);
lean_dec(v_pos_1142_);
if (v_decide_1151_ == 0)
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; uint8_t v___x_1155_; 
v___x_1152_ = lean_unsigned_to_nat(1u);
v___x_1153_ = lean_nat_add(v_iniSz_1143_, v___x_1152_);
v___x_1154_ = l_Lean_Parser_ParserState_stackSize(v_s_1144_);
v___x_1155_ = lean_nat_dec_lt(v___x_1153_, v___x_1154_);
lean_dec(v___x_1154_);
lean_dec(v___x_1153_);
if (v___x_1155_ == 0)
{
lean_dec(v_iniSz_1143_);
v_s_1141_ = v_s_1144_;
goto _start;
}
else
{
lean_object* v___x_1157_; lean_object* v_s_1158_; 
v___x_1157_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v_s_1158_ = l_Lean_Parser_ParserState_mkNode(v_s_1144_, v___x_1157_, v_iniSz_1143_);
lean_dec(v_iniSz_1143_);
v_s_1141_ = v_s_1158_;
goto _start;
}
}
else
{
lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; 
lean_dec(v_iniSz_1143_);
lean_dec_ref(v_c_1140_);
lean_dec_ref(v_p_1139_);
v___x_1160_ = ((lean_object*)(l_Lean_Parser_manyAux___closed__0));
v___x_1161_ = lean_box(0);
v___x_1162_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1144_, v___x_1160_, v___x_1161_, v___x_1148_);
return v___x_1162_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_manyFn(lean_object* v_p_1163_, lean_object* v_c_1164_, lean_object* v_s_1165_){
_start:
{
lean_object* v_iniSz_1166_; lean_object* v_s_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
v_iniSz_1166_ = l_Lean_Parser_ParserState_stackSize(v_s_1165_);
v_s_1167_ = l_Lean_Parser_manyAux(v_p_1163_, v_c_1164_, v_s_1165_);
v___x_1168_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1169_ = l_Lean_Parser_ParserState_mkNode(v_s_1167_, v___x_1168_, v_iniSz_1166_);
lean_dec(v_iniSz_1166_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_manyNoAntiquot(lean_object* v_p_1170_){
_start:
{
lean_object* v_info_1171_; lean_object* v_fn_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1181_; 
v_info_1171_ = lean_ctor_get(v_p_1170_, 0);
v_fn_1172_ = lean_ctor_get(v_p_1170_, 1);
v_isSharedCheck_1181_ = !lean_is_exclusive(v_p_1170_);
if (v_isSharedCheck_1181_ == 0)
{
v___x_1174_ = v_p_1170_;
v_isShared_1175_ = v_isSharedCheck_1181_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_fn_1172_);
lean_inc(v_info_1171_);
lean_dec(v_p_1170_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1181_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1179_; 
v___x_1176_ = l_Lean_Parser_noFirstTokenInfo(v_info_1171_);
v___x_1177_ = lean_alloc_closure((void*)(l_Lean_Parser_manyFn), 3, 1);
lean_closure_set(v___x_1177_, 0, v_fn_1172_);
if (v_isShared_1175_ == 0)
{
lean_ctor_set(v___x_1174_, 1, v___x_1177_);
lean_ctor_set(v___x_1174_, 0, v___x_1176_);
v___x_1179_ = v___x_1174_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v___x_1176_);
lean_ctor_set(v_reuseFailAlloc_1180_, 1, v___x_1177_);
v___x_1179_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
return v___x_1179_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Fn(lean_object* v_p_1182_, lean_object* v_c_1183_, lean_object* v_s_1184_){
_start:
{
lean_object* v_iniSz_1185_; lean_object* v___x_1186_; lean_object* v_s_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
v_iniSz_1185_ = l_Lean_Parser_ParserState_stackSize(v_s_1184_);
lean_inc_ref(v_p_1182_);
v___x_1186_ = lean_alloc_closure((void*)(l_Lean_Parser_manyAux), 3, 1);
lean_closure_set(v___x_1186_, 0, v_p_1182_);
v_s_1187_ = l_Lean_Parser_andthenFn(v_p_1182_, v___x_1186_, v_c_1183_, v_s_1184_);
v___x_1188_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1189_ = l_Lean_Parser_ParserState_mkNode(v_s_1187_, v___x_1188_, v_iniSz_1185_);
lean_dec(v_iniSz_1185_);
return v___x_1189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1NoAntiquot(lean_object* v_p_1190_){
_start:
{
lean_object* v_info_1191_; lean_object* v_fn_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1200_; 
v_info_1191_ = lean_ctor_get(v_p_1190_, 0);
v_fn_1192_ = lean_ctor_get(v_p_1190_, 1);
v_isSharedCheck_1200_ = !lean_is_exclusive(v_p_1190_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1194_ = v_p_1190_;
v_isShared_1195_ = v_isSharedCheck_1200_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_fn_1192_);
lean_inc(v_info_1191_);
lean_dec(v_p_1190_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1200_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1196_; lean_object* v___x_1198_; 
v___x_1196_ = lean_alloc_closure((void*)(l_Lean_Parser_many1Fn), 3, 1);
lean_closure_set(v___x_1196_, 0, v_fn_1192_);
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 1, v___x_1196_);
v___x_1198_ = v___x_1194_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_info_1191_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v___x_1196_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(lean_object* v_p_1201_, lean_object* v_sep_1202_, uint8_t v_allowTrailingSep_1203_, lean_object* v_iniSz_1204_, uint8_t v_pOpt_1205_, lean_object* v_c_1206_, lean_object* v_s_1207_){
_start:
{
lean_object* v_s_1209_; lean_object* v_pos_1210_; lean_object* v_pos_1227_; lean_object* v_sz_1228_; lean_object* v_s_1229_; lean_object* v_pos_1230_; lean_object* v_errorMsg_1231_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v_pos_1227_ = lean_ctor_get(v_s_1207_, 2);
lean_inc(v_pos_1227_);
v_sz_1228_ = l_Lean_Parser_ParserState_stackSize(v_s_1207_);
lean_inc_ref(v_p_1201_);
lean_inc_ref(v_c_1206_);
v_s_1229_ = lean_apply_2(v_p_1201_, v_c_1206_, v_s_1207_);
v_pos_1230_ = lean_ctor_get(v_s_1229_, 2);
lean_inc(v_pos_1230_);
v_errorMsg_1231_ = lean_ctor_get(v_s_1229_, 4);
lean_inc(v_errorMsg_1231_);
v___x_1232_ = lean_box(0);
v___x_1233_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1231_, v___x_1232_);
lean_dec(v_errorMsg_1231_);
if (v___x_1233_ == 0)
{
lean_object* v___x_1234_; lean_object* v___x_1235_; uint8_t v___x_1236_; 
lean_dec_ref(v_c_1206_);
lean_dec_ref(v_sep_1202_);
lean_dec_ref(v_p_1201_);
v___x_1234_ = lean_unsigned_to_nat(1u);
v___x_1235_ = lean_nat_add(v_pos_1227_, v___x_1234_);
v___x_1236_ = lean_nat_dec_le(v___x_1235_, v_pos_1230_);
lean_dec(v_pos_1230_);
lean_dec(v___x_1235_);
if (v___x_1236_ == 0)
{
if (v_pOpt_1205_ == 0)
{
lean_object* v___x_1237_; lean_object* v_s_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; 
lean_dec(v_sz_1228_);
lean_dec(v_pos_1227_);
v___x_1237_ = lean_box(0);
v_s_1238_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1229_, v___x_1237_);
v___x_1239_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1240_ = l_Lean_Parser_ParserState_mkNode(v_s_1238_, v___x_1239_, v_iniSz_1204_);
return v___x_1240_;
}
else
{
lean_object* v_s_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; 
v_s_1241_ = l_Lean_Parser_ParserState_restore(v_s_1229_, v_sz_1228_, v_pos_1227_);
lean_dec(v_sz_1228_);
v___x_1242_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1243_ = l_Lean_Parser_ParserState_mkNode(v_s_1241_, v___x_1242_, v_iniSz_1204_);
return v___x_1243_;
}
}
else
{
lean_object* v___x_1244_; lean_object* v___x_1245_; 
lean_dec(v_sz_1228_);
lean_dec(v_pos_1227_);
v___x_1244_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1245_ = l_Lean_Parser_ParserState_mkNode(v_s_1229_, v___x_1244_, v_iniSz_1204_);
return v___x_1245_;
}
}
else
{
lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; uint8_t v___x_1249_; 
lean_dec(v_pos_1227_);
v___x_1246_ = lean_unsigned_to_nat(1u);
v___x_1247_ = lean_nat_add(v_sz_1228_, v___x_1246_);
v___x_1248_ = l_Lean_Parser_ParserState_stackSize(v_s_1229_);
v___x_1249_ = lean_nat_dec_lt(v___x_1247_, v___x_1248_);
lean_dec(v___x_1248_);
lean_dec(v___x_1247_);
if (v___x_1249_ == 0)
{
lean_dec(v_sz_1228_);
v_s_1209_ = v_s_1229_;
v_pos_1210_ = v_pos_1230_;
goto v___jp_1208_;
}
else
{
lean_object* v___x_1250_; lean_object* v_s_1251_; lean_object* v_pos_1252_; 
lean_dec(v_pos_1230_);
v___x_1250_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v_s_1251_ = l_Lean_Parser_ParserState_mkNode(v_s_1229_, v___x_1250_, v_sz_1228_);
lean_dec(v_sz_1228_);
v_pos_1252_ = lean_ctor_get(v_s_1251_, 2);
lean_inc(v_pos_1252_);
v_s_1209_ = v_s_1251_;
v_pos_1210_ = v_pos_1252_;
goto v___jp_1208_;
}
}
v___jp_1208_:
{
lean_object* v_sz_1211_; lean_object* v_s_1212_; lean_object* v_errorMsg_1213_; lean_object* v___x_1214_; uint8_t v___x_1215_; 
v_sz_1211_ = l_Lean_Parser_ParserState_stackSize(v_s_1209_);
lean_inc_ref(v_sep_1202_);
lean_inc_ref(v_c_1206_);
v_s_1212_ = lean_apply_2(v_sep_1202_, v_c_1206_, v_s_1209_);
v_errorMsg_1213_ = lean_ctor_get(v_s_1212_, 4);
lean_inc(v_errorMsg_1213_);
v___x_1214_ = lean_box(0);
v___x_1215_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1213_, v___x_1214_);
lean_dec(v_errorMsg_1213_);
if (v___x_1215_ == 0)
{
lean_object* v_s_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
lean_dec_ref(v_c_1206_);
lean_dec_ref(v_sep_1202_);
lean_dec_ref(v_p_1201_);
v_s_1216_ = l_Lean_Parser_ParserState_restore(v_s_1212_, v_sz_1211_, v_pos_1210_);
lean_dec(v_sz_1211_);
v___x_1217_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_1218_ = l_Lean_Parser_ParserState_mkNode(v_s_1216_, v___x_1217_, v_iniSz_1204_);
return v___x_1218_;
}
else
{
lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
lean_dec(v_pos_1210_);
v___x_1219_ = lean_unsigned_to_nat(1u);
v___x_1220_ = lean_nat_add(v_sz_1211_, v___x_1219_);
v___x_1221_ = l_Lean_Parser_ParserState_stackSize(v_s_1212_);
v___x_1222_ = lean_nat_dec_lt(v___x_1220_, v___x_1221_);
lean_dec(v___x_1221_);
lean_dec(v___x_1220_);
if (v___x_1222_ == 0)
{
lean_dec(v_sz_1211_);
{
uint8_t _tmp_4 = v_allowTrailingSep_1203_;
lean_object* _tmp_6 = v_s_1212_;
v_pOpt_1205_ = _tmp_4;
v_s_1207_ = _tmp_6;
}
goto _start;
}
else
{
lean_object* v___x_1224_; lean_object* v_s_1225_; 
v___x_1224_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v_s_1225_ = l_Lean_Parser_ParserState_mkNode(v_s_1212_, v___x_1224_, v_sz_1211_);
lean_dec(v_sz_1211_);
{
uint8_t _tmp_4 = v_allowTrailingSep_1203_;
lean_object* _tmp_6 = v_s_1225_;
v_pOpt_1205_ = _tmp_4;
v_s_1207_ = _tmp_6;
}
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse___boxed(lean_object* v_p_1253_, lean_object* v_sep_1254_, lean_object* v_allowTrailingSep_1255_, lean_object* v_iniSz_1256_, lean_object* v_pOpt_1257_, lean_object* v_c_1258_, lean_object* v_s_1259_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1260_; uint8_t v_pOpt_boxed_1261_; lean_object* v_res_1262_; 
v_allowTrailingSep_boxed_1260_ = lean_unbox(v_allowTrailingSep_1255_);
v_pOpt_boxed_1261_ = lean_unbox(v_pOpt_1257_);
v_res_1262_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1253_, v_sep_1254_, v_allowTrailingSep_boxed_1260_, v_iniSz_1256_, v_pOpt_boxed_1261_, v_c_1258_, v_s_1259_);
lean_dec(v_iniSz_1256_);
return v_res_1262_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux(lean_object* v_p_1263_, lean_object* v_sep_1264_, uint8_t v_allowTrailingSep_1265_, lean_object* v_iniSz_1266_, uint8_t v_pOpt_1267_, lean_object* v_c_1268_, lean_object* v_s_1269_){
_start:
{
lean_object* v___x_1270_; 
v___x_1270_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1263_, v_sep_1264_, v_allowTrailingSep_1265_, v_iniSz_1266_, v_pOpt_1267_, v_c_1268_, v_s_1269_);
return v___x_1270_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux___boxed(lean_object* v_p_1271_, lean_object* v_sep_1272_, lean_object* v_allowTrailingSep_1273_, lean_object* v_iniSz_1274_, lean_object* v_pOpt_1275_, lean_object* v_c_1276_, lean_object* v_s_1277_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1278_; uint8_t v_pOpt_boxed_1279_; lean_object* v_res_1280_; 
v_allowTrailingSep_boxed_1278_ = lean_unbox(v_allowTrailingSep_1273_);
v_pOpt_boxed_1279_ = lean_unbox(v_pOpt_1275_);
v_res_1280_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux(v_p_1271_, v_sep_1272_, v_allowTrailingSep_boxed_1278_, v_iniSz_1274_, v_pOpt_boxed_1279_, v_c_1276_, v_s_1277_);
lean_dec(v_iniSz_1274_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByFn(uint8_t v_allowTrailingSep_1281_, lean_object* v_p_1282_, lean_object* v_sep_1283_, lean_object* v_c_1284_, lean_object* v_s_1285_){
_start:
{
lean_object* v_iniSz_1286_; uint8_t v___x_1287_; lean_object* v___x_1288_; 
v_iniSz_1286_ = l_Lean_Parser_ParserState_stackSize(v_s_1285_);
v___x_1287_ = 1;
v___x_1288_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1282_, v_sep_1283_, v_allowTrailingSep_1281_, v_iniSz_1286_, v___x_1287_, v_c_1284_, v_s_1285_);
lean_dec(v_iniSz_1286_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByFn___boxed(lean_object* v_allowTrailingSep_1289_, lean_object* v_p_1290_, lean_object* v_sep_1291_, lean_object* v_c_1292_, lean_object* v_s_1293_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1294_; lean_object* v_res_1295_; 
v_allowTrailingSep_boxed_1294_ = lean_unbox(v_allowTrailingSep_1289_);
v_res_1295_ = l_Lean_Parser_sepByFn(v_allowTrailingSep_boxed_1294_, v_p_1290_, v_sep_1291_, v_c_1292_, v_s_1293_);
return v_res_1295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Fn(uint8_t v_allowTrailingSep_1296_, lean_object* v_p_1297_, lean_object* v_sep_1298_, lean_object* v_c_1299_, lean_object* v_s_1300_){
_start:
{
lean_object* v_iniSz_1301_; uint8_t v___x_1302_; lean_object* v___x_1303_; 
v_iniSz_1301_ = l_Lean_Parser_ParserState_stackSize(v_s_1300_);
v___x_1302_ = 0;
v___x_1303_ = l___private_Lean_Parser_Basic_0__Lean_Parser_sepByFnAux_parse(v_p_1297_, v_sep_1298_, v_allowTrailingSep_1296_, v_iniSz_1301_, v___x_1302_, v_c_1299_, v_s_1300_);
lean_dec(v_iniSz_1301_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Fn___boxed(lean_object* v_allowTrailingSep_1304_, lean_object* v_p_1305_, lean_object* v_sep_1306_, lean_object* v_c_1307_, lean_object* v_s_1308_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1309_; lean_object* v_res_1310_; 
v_allowTrailingSep_boxed_1309_ = lean_unbox(v_allowTrailingSep_1304_);
v_res_1310_ = l_Lean_Parser_sepBy1Fn(v_allowTrailingSep_boxed_1309_, v_p_1305_, v_sep_1306_, v_c_1307_, v_s_1308_);
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByInfo(lean_object* v_p_1311_, lean_object* v_sep_1312_){
_start:
{
lean_object* v_collectTokens_1313_; lean_object* v_collectKinds_1314_; lean_object* v_collectTokens_1315_; lean_object* v_collectKinds_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1326_; 
v_collectTokens_1313_ = lean_ctor_get(v_p_1311_, 0);
lean_inc_ref(v_collectTokens_1313_);
v_collectKinds_1314_ = lean_ctor_get(v_p_1311_, 1);
lean_inc_ref(v_collectKinds_1314_);
lean_dec_ref(v_p_1311_);
v_collectTokens_1315_ = lean_ctor_get(v_sep_1312_, 0);
v_collectKinds_1316_ = lean_ctor_get(v_sep_1312_, 1);
v_isSharedCheck_1326_ = !lean_is_exclusive(v_sep_1312_);
if (v_isSharedCheck_1326_ == 0)
{
lean_object* v_unused_1327_; 
v_unused_1327_ = lean_ctor_get(v_sep_1312_, 2);
lean_dec(v_unused_1327_);
v___x_1318_ = v_sep_1312_;
v_isShared_1319_ = v_isSharedCheck_1326_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_collectKinds_1316_);
lean_inc(v_collectTokens_1315_);
lean_dec(v_sep_1312_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1326_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
lean_object* v___f_1320_; lean_object* v___f_1321_; lean_object* v___x_1322_; lean_object* v___x_1324_; 
v___f_1320_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__0), 3, 2);
lean_closure_set(v___f_1320_, 0, v_collectKinds_1316_);
lean_closure_set(v___f_1320_, 1, v_collectKinds_1314_);
v___f_1321_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__1), 3, 2);
lean_closure_set(v___f_1321_, 0, v_collectTokens_1315_);
lean_closure_set(v___f_1321_, 1, v_collectTokens_1313_);
v___x_1322_ = lean_box(1);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 2, v___x_1322_);
lean_ctor_set(v___x_1318_, 1, v___f_1320_);
lean_ctor_set(v___x_1318_, 0, v___f_1321_);
v___x_1324_ = v___x_1318_;
goto v_reusejp_1323_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v___f_1321_);
lean_ctor_set(v_reuseFailAlloc_1325_, 1, v___f_1320_);
lean_ctor_set(v_reuseFailAlloc_1325_, 2, v___x_1322_);
v___x_1324_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1323_;
}
v_reusejp_1323_:
{
return v___x_1324_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1Info(lean_object* v_p_1328_, lean_object* v_sep_1329_){
_start:
{
lean_object* v_collectTokens_1330_; lean_object* v_collectKinds_1331_; lean_object* v_firstTokens_1332_; lean_object* v_collectTokens_1333_; lean_object* v_collectKinds_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1343_; 
v_collectTokens_1330_ = lean_ctor_get(v_p_1328_, 0);
lean_inc_ref(v_collectTokens_1330_);
v_collectKinds_1331_ = lean_ctor_get(v_p_1328_, 1);
lean_inc_ref(v_collectKinds_1331_);
v_firstTokens_1332_ = lean_ctor_get(v_p_1328_, 2);
lean_inc(v_firstTokens_1332_);
lean_dec_ref(v_p_1328_);
v_collectTokens_1333_ = lean_ctor_get(v_sep_1329_, 0);
v_collectKinds_1334_ = lean_ctor_get(v_sep_1329_, 1);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_sep_1329_);
if (v_isSharedCheck_1343_ == 0)
{
lean_object* v_unused_1344_; 
v_unused_1344_ = lean_ctor_get(v_sep_1329_, 2);
lean_dec(v_unused_1344_);
v___x_1336_ = v_sep_1329_;
v_isShared_1337_ = v_isSharedCheck_1343_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_collectKinds_1334_);
lean_inc(v_collectTokens_1333_);
lean_dec(v_sep_1329_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1343_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v___f_1338_; lean_object* v___f_1339_; lean_object* v___x_1341_; 
v___f_1338_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__0), 3, 2);
lean_closure_set(v___f_1338_, 0, v_collectKinds_1334_);
lean_closure_set(v___f_1338_, 1, v_collectKinds_1331_);
v___f_1339_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenInfo___lam__1), 3, 2);
lean_closure_set(v___f_1339_, 0, v_collectTokens_1333_);
lean_closure_set(v___f_1339_, 1, v_collectTokens_1330_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 2, v_firstTokens_1332_);
lean_ctor_set(v___x_1336_, 1, v___f_1338_);
lean_ctor_set(v___x_1336_, 0, v___f_1339_);
v___x_1341_ = v___x_1336_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___f_1339_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v___f_1338_);
lean_ctor_set(v_reuseFailAlloc_1342_, 2, v_firstTokens_1332_);
v___x_1341_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
return v___x_1341_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByNoAntiquot(lean_object* v_p_1345_, lean_object* v_sep_1346_, uint8_t v_allowTrailingSep_1347_){
_start:
{
lean_object* v_info_1348_; lean_object* v_fn_1349_; lean_object* v_info_1350_; lean_object* v_fn_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1361_; 
v_info_1348_ = lean_ctor_get(v_p_1345_, 0);
lean_inc_ref(v_info_1348_);
v_fn_1349_ = lean_ctor_get(v_p_1345_, 1);
lean_inc_ref(v_fn_1349_);
lean_dec_ref(v_p_1345_);
v_info_1350_ = lean_ctor_get(v_sep_1346_, 0);
v_fn_1351_ = lean_ctor_get(v_sep_1346_, 1);
v_isSharedCheck_1361_ = !lean_is_exclusive(v_sep_1346_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1353_ = v_sep_1346_;
v_isShared_1354_ = v_isSharedCheck_1361_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_fn_1351_);
lean_inc(v_info_1350_);
lean_dec(v_sep_1346_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1361_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1359_; 
v___x_1355_ = l_Lean_Parser_sepByInfo(v_info_1348_, v_info_1350_);
v___x_1356_ = lean_box(v_allowTrailingSep_1347_);
v___x_1357_ = lean_alloc_closure((void*)(l_Lean_Parser_sepByFn___boxed), 5, 3);
lean_closure_set(v___x_1357_, 0, v___x_1356_);
lean_closure_set(v___x_1357_, 1, v_fn_1349_);
lean_closure_set(v___x_1357_, 2, v_fn_1351_);
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 1, v___x_1357_);
lean_ctor_set(v___x_1353_, 0, v___x_1355_);
v___x_1359_ = v___x_1353_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v___x_1355_);
lean_ctor_set(v_reuseFailAlloc_1360_, 1, v___x_1357_);
v___x_1359_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
return v___x_1359_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByNoAntiquot___boxed(lean_object* v_p_1362_, lean_object* v_sep_1363_, lean_object* v_allowTrailingSep_1364_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1365_; lean_object* v_res_1366_; 
v_allowTrailingSep_boxed_1365_ = lean_unbox(v_allowTrailingSep_1364_);
v_res_1366_ = l_Lean_Parser_sepByNoAntiquot(v_p_1362_, v_sep_1363_, v_allowTrailingSep_boxed_1365_);
return v_res_1366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1NoAntiquot(lean_object* v_p_1367_, lean_object* v_sep_1368_, uint8_t v_allowTrailingSep_1369_){
_start:
{
lean_object* v_info_1370_; lean_object* v_fn_1371_; lean_object* v_info_1372_; lean_object* v_fn_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1383_; 
v_info_1370_ = lean_ctor_get(v_p_1367_, 0);
lean_inc_ref(v_info_1370_);
v_fn_1371_ = lean_ctor_get(v_p_1367_, 1);
lean_inc_ref(v_fn_1371_);
lean_dec_ref(v_p_1367_);
v_info_1372_ = lean_ctor_get(v_sep_1368_, 0);
v_fn_1373_ = lean_ctor_get(v_sep_1368_, 1);
v_isSharedCheck_1383_ = !lean_is_exclusive(v_sep_1368_);
if (v_isSharedCheck_1383_ == 0)
{
v___x_1375_ = v_sep_1368_;
v_isShared_1376_ = v_isSharedCheck_1383_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_fn_1373_);
lean_inc(v_info_1372_);
lean_dec(v_sep_1368_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1383_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1381_; 
v___x_1377_ = l_Lean_Parser_sepBy1Info(v_info_1370_, v_info_1372_);
v___x_1378_ = lean_box(v_allowTrailingSep_1369_);
v___x_1379_ = lean_alloc_closure((void*)(l_Lean_Parser_sepBy1Fn___boxed), 5, 3);
lean_closure_set(v___x_1379_, 0, v___x_1378_);
lean_closure_set(v___x_1379_, 1, v_fn_1371_);
lean_closure_set(v___x_1379_, 2, v_fn_1373_);
if (v_isShared_1376_ == 0)
{
lean_ctor_set(v___x_1375_, 1, v___x_1379_);
lean_ctor_set(v___x_1375_, 0, v___x_1377_);
v___x_1381_ = v___x_1375_;
goto v_reusejp_1380_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v___x_1377_);
lean_ctor_set(v_reuseFailAlloc_1382_, 1, v___x_1379_);
v___x_1381_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1380_;
}
v_reusejp_1380_:
{
return v___x_1381_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1NoAntiquot___boxed(lean_object* v_p_1384_, lean_object* v_sep_1385_, lean_object* v_allowTrailingSep_1386_){
_start:
{
uint8_t v_allowTrailingSep_boxed_1387_; lean_object* v_res_1388_; 
v_allowTrailingSep_boxed_1387_ = lean_unbox(v_allowTrailingSep_1386_);
v_res_1388_ = l_Lean_Parser_sepBy1NoAntiquot(v_p_1384_, v_sep_1385_, v_allowTrailingSep_boxed_1387_);
return v_res_1388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOfFn(lean_object* v_p_1389_, lean_object* v_f_1390_, lean_object* v_c_1391_, lean_object* v_s_1392_){
_start:
{
lean_object* v_s_1393_; lean_object* v_stxStack_1394_; lean_object* v_errorMsg_1395_; lean_object* v___x_1396_; uint8_t v___x_1397_; 
v_s_1393_ = lean_apply_2(v_p_1389_, v_c_1391_, v_s_1392_);
v_stxStack_1394_ = lean_ctor_get(v_s_1393_, 0);
lean_inc_ref(v_stxStack_1394_);
v_errorMsg_1395_ = lean_ctor_get(v_s_1393_, 4);
lean_inc(v_errorMsg_1395_);
v___x_1396_ = lean_box(0);
v___x_1397_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1395_, v___x_1396_);
lean_dec(v_errorMsg_1395_);
if (v___x_1397_ == 0)
{
lean_dec_ref(v_stxStack_1394_);
lean_dec_ref(v_f_1390_);
return v_s_1393_;
}
else
{
lean_object* v_stx_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; 
v_stx_1398_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_1394_);
lean_dec_ref(v_stxStack_1394_);
v___x_1399_ = l_Lean_Parser_ParserState_popSyntax(v_s_1393_);
v___x_1400_ = lean_apply_1(v_f_1390_, v_stx_1398_);
v___x_1401_ = l_Lean_Parser_ParserState_pushSyntax(v___x_1399_, v___x_1400_);
return v___x_1401_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOfInfo(lean_object* v_p_1402_){
_start:
{
lean_object* v_collectTokens_1403_; lean_object* v_collectKinds_1404_; lean_object* v___x_1406_; uint8_t v_isShared_1407_; uint8_t v_isSharedCheck_1412_; 
v_collectTokens_1403_ = lean_ctor_get(v_p_1402_, 0);
v_collectKinds_1404_ = lean_ctor_get(v_p_1402_, 1);
v_isSharedCheck_1412_ = !lean_is_exclusive(v_p_1402_);
if (v_isSharedCheck_1412_ == 0)
{
lean_object* v_unused_1413_; 
v_unused_1413_ = lean_ctor_get(v_p_1402_, 2);
lean_dec(v_unused_1413_);
v___x_1406_ = v_p_1402_;
v_isShared_1407_ = v_isSharedCheck_1412_;
goto v_resetjp_1405_;
}
else
{
lean_inc(v_collectKinds_1404_);
lean_inc(v_collectTokens_1403_);
lean_dec(v_p_1402_);
v___x_1406_ = lean_box(0);
v_isShared_1407_ = v_isSharedCheck_1412_;
goto v_resetjp_1405_;
}
v_resetjp_1405_:
{
lean_object* v___x_1408_; lean_object* v___x_1410_; 
v___x_1408_ = lean_box(1);
if (v_isShared_1407_ == 0)
{
lean_ctor_set(v___x_1406_, 2, v___x_1408_);
v___x_1410_ = v___x_1406_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v_collectTokens_1403_);
lean_ctor_set(v_reuseFailAlloc_1411_, 1, v_collectKinds_1404_);
lean_ctor_set(v_reuseFailAlloc_1411_, 2, v___x_1408_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
return v___x_1410_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withResultOf(lean_object* v_p_1414_, lean_object* v_f_1415_){
_start:
{
lean_object* v_info_1416_; lean_object* v_fn_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1426_; 
v_info_1416_ = lean_ctor_get(v_p_1414_, 0);
v_fn_1417_ = lean_ctor_get(v_p_1414_, 1);
v_isSharedCheck_1426_ = !lean_is_exclusive(v_p_1414_);
if (v_isSharedCheck_1426_ == 0)
{
v___x_1419_ = v_p_1414_;
v_isShared_1420_ = v_isSharedCheck_1426_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_fn_1417_);
lean_inc(v_info_1416_);
lean_dec(v_p_1414_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1426_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1424_; 
v___x_1421_ = l_Lean_Parser_withResultOfInfo(v_info_1416_);
v___x_1422_ = lean_alloc_closure((void*)(l_Lean_Parser_withResultOfFn), 4, 2);
lean_closure_set(v___x_1422_, 0, v_fn_1417_);
lean_closure_set(v___x_1422_, 1, v_f_1415_);
if (v_isShared_1420_ == 0)
{
lean_ctor_set(v___x_1419_, 1, v___x_1422_);
lean_ctor_set(v___x_1419_, 0, v___x_1421_);
v___x_1424_ = v___x_1419_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v___x_1421_);
lean_ctor_set(v_reuseFailAlloc_1425_, 1, v___x_1422_);
v___x_1424_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
return v___x_1424_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox___lam__0(lean_object* v_stx_1427_){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; uint8_t v___x_1430_; 
v___x_1428_ = l_Lean_Syntax_getNumArgs(v_stx_1427_);
v___x_1429_ = lean_unsigned_to_nat(1u);
v___x_1430_ = lean_nat_dec_eq(v___x_1428_, v___x_1429_);
lean_dec(v___x_1428_);
if (v___x_1430_ == 0)
{
lean_inc(v_stx_1427_);
return v_stx_1427_;
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___x_1431_ = lean_unsigned_to_nat(0u);
v___x_1432_ = l_Lean_Syntax_getArg(v_stx_1427_, v___x_1431_);
return v___x_1432_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox___lam__0___boxed(lean_object* v_stx_1433_){
_start:
{
lean_object* v_res_1434_; 
v_res_1434_ = l_Lean_Parser_many1Unbox___lam__0(v_stx_1433_);
lean_dec(v_stx_1433_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_many1Unbox(lean_object* v_p_1436_){
_start:
{
lean_object* v___f_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; 
v___f_1437_ = ((lean_object*)(l_Lean_Parser_many1Unbox___closed__0));
v___x_1438_ = l_Lean_Parser_many1NoAntiquot(v_p_1436_);
v___x_1439_ = l_Lean_Parser_withResultOf(v___x_1438_, v___f_1437_);
return v___x_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_satisfyFn(lean_object* v_p_1440_, lean_object* v_errorMsg_1441_, lean_object* v_c_1442_, lean_object* v_s_1443_){
_start:
{
lean_object* v_pos_1444_; lean_object* v_toInputContext_1445_; uint8_t v___x_1446_; 
v_pos_1444_ = lean_ctor_get(v_s_1443_, 2);
v_toInputContext_1445_ = lean_ctor_get(v_c_1442_, 0);
v___x_1446_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1445_, v_pos_1444_);
if (v___x_1446_ == 0)
{
lean_object* v_inputString_1447_; uint32_t v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; uint8_t v___x_1451_; 
v_inputString_1447_ = lean_ctor_get(v_toInputContext_1445_, 0);
v___x_1448_ = lean_string_utf8_get_fast(v_inputString_1447_, v_pos_1444_);
v___x_1449_ = lean_box_uint32(v___x_1448_);
v___x_1450_ = lean_apply_1(v_p_1440_, v___x_1449_);
v___x_1451_ = lean_unbox(v___x_1450_);
if (v___x_1451_ == 0)
{
uint8_t v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; 
v___x_1452_ = 1;
v___x_1453_ = lean_box(0);
v___x_1454_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1443_, v_errorMsg_1441_, v___x_1453_, v___x_1452_);
return v___x_1454_;
}
else
{
lean_object* v___x_1455_; 
lean_inc(v_pos_1444_);
lean_dec_ref(v_errorMsg_1441_);
v___x_1455_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1443_, v_c_1442_, v_pos_1444_);
lean_dec(v_pos_1444_);
return v___x_1455_;
}
}
else
{
lean_object* v___x_1456_; lean_object* v___x_1457_; 
lean_dec_ref(v_errorMsg_1441_);
lean_dec_ref(v_p_1440_);
v___x_1456_ = lean_box(0);
v___x_1457_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1443_, v___x_1456_);
return v___x_1457_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_satisfyFn___boxed(lean_object* v_p_1458_, lean_object* v_errorMsg_1459_, lean_object* v_c_1460_, lean_object* v_s_1461_){
_start:
{
lean_object* v_res_1462_; 
v_res_1462_ = l_Lean_Parser_satisfyFn(v_p_1458_, v_errorMsg_1459_, v_c_1460_, v_s_1461_);
lean_dec_ref(v_c_1460_);
return v_res_1462_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeUntilFn(lean_object* v_p_1463_, lean_object* v_c_1464_, lean_object* v_s_1465_){
_start:
{
lean_object* v_pos_1466_; lean_object* v_toInputContext_1467_; uint8_t v___x_1468_; 
v_pos_1466_ = lean_ctor_get(v_s_1465_, 2);
v_toInputContext_1467_ = lean_ctor_get(v_c_1464_, 0);
v___x_1468_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1467_, v_pos_1466_);
if (v___x_1468_ == 0)
{
lean_object* v_inputString_1469_; uint32_t v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; 
v_inputString_1469_ = lean_ctor_get(v_toInputContext_1467_, 0);
v___x_1470_ = lean_string_utf8_get_fast(v_inputString_1469_, v_pos_1466_);
v___x_1471_ = lean_box_uint32(v___x_1470_);
lean_inc_ref(v_p_1463_);
v___x_1472_ = lean_apply_1(v_p_1463_, v___x_1471_);
v___x_1473_ = lean_unbox(v___x_1472_);
if (v___x_1473_ == 0)
{
lean_object* v___x_1474_; 
lean_inc(v_pos_1466_);
v___x_1474_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1465_, v_c_1464_, v_pos_1466_);
lean_dec(v_pos_1466_);
v_s_1465_ = v___x_1474_;
goto _start;
}
else
{
lean_dec_ref(v_p_1463_);
return v_s_1465_;
}
}
else
{
lean_dec_ref(v_p_1463_);
return v_s_1465_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeUntilFn___boxed(lean_object* v_p_1476_, lean_object* v_c_1477_, lean_object* v_s_1478_){
_start:
{
lean_object* v_res_1479_; 
v_res_1479_ = l_Lean_Parser_takeUntilFn(v_p_1476_, v_c_1477_, v_s_1478_);
lean_dec_ref(v_c_1477_);
return v_res_1479_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_takeWhileFn___lam__0(lean_object* v_p_1480_, uint32_t v_c_1481_){
_start:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; uint8_t v___x_1484_; 
v___x_1482_ = lean_box_uint32(v_c_1481_);
v___x_1483_ = lean_apply_1(v_p_1480_, v___x_1482_);
v___x_1484_ = lean_unbox(v___x_1483_);
if (v___x_1484_ == 0)
{
uint8_t v___x_1485_; 
v___x_1485_ = 1;
return v___x_1485_;
}
else
{
uint8_t v___x_1486_; 
v___x_1486_ = 0;
return v___x_1486_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn___lam__0___boxed(lean_object* v_p_1487_, lean_object* v_c_1488_){
_start:
{
uint32_t v_c_boxed_1489_; uint8_t v_res_1490_; lean_object* v_r_1491_; 
v_c_boxed_1489_ = lean_unbox_uint32(v_c_1488_);
lean_dec(v_c_1488_);
v_res_1490_ = l_Lean_Parser_takeWhileFn___lam__0(v_p_1487_, v_c_boxed_1489_);
v_r_1491_ = lean_box(v_res_1490_);
return v_r_1491_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn(lean_object* v_p_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_){
_start:
{
lean_object* v___f_1495_; lean_object* v___x_1496_; 
v___f_1495_ = lean_alloc_closure((void*)(l_Lean_Parser_takeWhileFn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1495_, 0, v_p_1492_);
v___x_1496_ = l_Lean_Parser_takeUntilFn(v___f_1495_, v_a_1493_, v_a_1494_);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhileFn___boxed(lean_object* v_p_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_){
_start:
{
lean_object* v_res_1500_; 
v_res_1500_ = l_Lean_Parser_takeWhileFn(v_p_1497_, v_a_1498_, v_a_1499_);
lean_dec_ref(v_a_1498_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeWhile1Fn(lean_object* v_p_1501_, lean_object* v_errorMsg_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
lean_inc_ref(v_p_1501_);
v___x_1505_ = lean_alloc_closure((void*)(l_Lean_Parser_satisfyFn___boxed), 4, 2);
lean_closure_set(v___x_1505_, 0, v_p_1501_);
lean_closure_set(v___x_1505_, 1, v_errorMsg_1502_);
v___x_1506_ = lean_alloc_closure((void*)(l_Lean_Parser_takeWhileFn___boxed), 3, 1);
lean_closure_set(v___x_1506_, 0, v_p_1501_);
v___x_1507_ = l_Lean_Parser_andthenFn(v___x_1505_, v___x_1506_, v_a_1503_, v_a_1504_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(uint8_t v_pushMissingOnError_1509_, lean_object* v_s_1510_){
_start:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1511_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi___closed__0));
v___x_1512_ = lean_box(0);
v___x_1513_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1510_, v___x_1511_, v___x_1512_, v_pushMissingOnError_1509_);
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi___boxed(lean_object* v_pushMissingOnError_1514_, lean_object* v_s_1515_){
_start:
{
uint8_t v_pushMissingOnError_boxed_1516_; lean_object* v_res_1517_; 
v_pushMissingOnError_boxed_1516_ = lean_unbox(v_pushMissingOnError_1514_);
v_res_1517_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_boxed_1516_, v_s_1515_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_finishCommentBlock(uint8_t v_pushMissingOnError_1518_, lean_object* v_nesting_1519_, lean_object* v_c_1520_, lean_object* v_s_1521_){
_start:
{
lean_object* v_pos_1522_; lean_object* v_toInputContext_1523_; uint8_t v___x_1524_; 
v_pos_1522_ = lean_ctor_get(v_s_1521_, 2);
v_toInputContext_1523_ = lean_ctor_get(v_c_1520_, 0);
v___x_1524_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1523_, v_pos_1522_);
if (v___x_1524_ == 0)
{
lean_object* v_inputString_1525_; uint32_t v_curr_1526_; lean_object* v_i_1527_; uint32_t v___x_1528_; uint8_t v___x_1529_; 
v_inputString_1525_ = lean_ctor_get(v_toInputContext_1523_, 0);
v_curr_1526_ = lean_string_utf8_get_fast(v_inputString_1525_, v_pos_1522_);
v_i_1527_ = lean_string_utf8_next_fast(v_inputString_1525_, v_pos_1522_);
v___x_1528_ = 45;
v___x_1529_ = lean_uint32_dec_eq(v_curr_1526_, v___x_1528_);
if (v___x_1529_ == 0)
{
uint32_t v___x_1530_; uint8_t v___x_1531_; 
v___x_1530_ = 47;
v___x_1531_ = lean_uint32_dec_eq(v_curr_1526_, v___x_1530_);
if (v___x_1531_ == 0)
{
lean_object* v___x_1532_; 
v___x_1532_ = l_Lean_Parser_ParserState_setPos(v_s_1521_, v_i_1527_);
v_s_1521_ = v___x_1532_;
goto _start;
}
else
{
uint8_t v___x_1534_; 
v___x_1534_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1523_, v_i_1527_);
if (v___x_1534_ == 0)
{
uint32_t v_curr_1535_; uint8_t v___x_1536_; 
v_curr_1535_ = lean_string_utf8_get_fast(v_inputString_1525_, v_i_1527_);
v___x_1536_ = lean_uint32_dec_eq(v_curr_1535_, v___x_1528_);
if (v___x_1536_ == 0)
{
lean_object* v___x_1537_; 
v___x_1537_ = l_Lean_Parser_ParserState_setPos(v_s_1521_, v_i_1527_);
v_s_1521_ = v___x_1537_;
goto _start;
}
else
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; 
v___x_1539_ = lean_unsigned_to_nat(1u);
v___x_1540_ = lean_nat_add(v_nesting_1519_, v___x_1539_);
lean_dec(v_nesting_1519_);
v___x_1541_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1521_, v_c_1520_, v_i_1527_);
v_nesting_1519_ = v___x_1540_;
v_s_1521_ = v___x_1541_;
goto _start;
}
}
else
{
lean_object* v___x_1543_; 
lean_dec(v_nesting_1519_);
v___x_1543_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_1518_, v_s_1521_);
return v___x_1543_;
}
}
}
else
{
uint8_t v___x_1544_; 
v___x_1544_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1523_, v_i_1527_);
if (v___x_1544_ == 0)
{
uint32_t v_curr_1545_; uint32_t v___x_1546_; uint8_t v___x_1547_; 
v_curr_1545_ = lean_string_utf8_get_fast(v_inputString_1525_, v_i_1527_);
v___x_1546_ = 47;
v___x_1547_ = lean_uint32_dec_eq(v_curr_1545_, v___x_1546_);
if (v___x_1547_ == 0)
{
lean_object* v___x_1548_; 
v___x_1548_ = l_Lean_Parser_ParserState_setPos(v_s_1521_, v_i_1527_);
v_s_1521_ = v___x_1548_;
goto _start;
}
else
{
lean_object* v___x_1550_; uint8_t v___x_1551_; 
v___x_1550_ = lean_unsigned_to_nat(1u);
v___x_1551_ = lean_nat_dec_eq(v_nesting_1519_, v___x_1550_);
if (v___x_1551_ == 0)
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = lean_nat_sub(v_nesting_1519_, v___x_1550_);
lean_dec(v_nesting_1519_);
v___x_1553_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1521_, v_c_1520_, v_i_1527_);
v_nesting_1519_ = v___x_1552_;
v_s_1521_ = v___x_1553_;
goto _start;
}
else
{
lean_object* v___x_1555_; 
lean_dec(v_nesting_1519_);
v___x_1555_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1521_, v_c_1520_, v_i_1527_);
return v___x_1555_;
}
}
}
else
{
lean_object* v___x_1556_; 
lean_dec(v_nesting_1519_);
v___x_1556_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_1518_, v_s_1521_);
return v___x_1556_;
}
}
}
else
{
lean_object* v___x_1557_; 
lean_dec(v_nesting_1519_);
v___x_1557_ = l___private_Lean_Parser_Basic_0__Lean_Parser_finishCommentBlock_eoi(v_pushMissingOnError_1518_, v_s_1521_);
return v___x_1557_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_finishCommentBlock___boxed(lean_object* v_pushMissingOnError_1558_, lean_object* v_nesting_1559_, lean_object* v_c_1560_, lean_object* v_s_1561_){
_start:
{
uint8_t v_pushMissingOnError_boxed_1562_; lean_object* v_res_1563_; 
v_pushMissingOnError_boxed_1562_ = lean_unbox(v_pushMissingOnError_1558_);
v_res_1563_ = l_Lean_Parser_finishCommentBlock(v_pushMissingOnError_boxed_1562_, v_nesting_1559_, v_c_1560_, v_s_1561_);
lean_dec_ref(v_c_1560_);
return v_res_1563_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_whitespace___lam__0(uint32_t v_c_1564_){
_start:
{
uint32_t v___x_1565_; uint8_t v___x_1566_; 
v___x_1565_ = 10;
v___x_1566_ = lean_uint32_dec_eq(v_c_1564_, v___x_1565_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_whitespace___lam__0___boxed(lean_object* v_c_1567_){
_start:
{
uint32_t v_c_boxed_1568_; uint8_t v_res_1569_; lean_object* v_r_1570_; 
v_c_boxed_1568_ = lean_unbox_uint32(v_c_1567_);
lean_dec(v_c_1567_);
v_res_1569_ = l_Lean_Parser_whitespace___lam__0(v_c_boxed_1568_);
v_r_1570_ = lean_box(v_res_1569_);
return v_r_1570_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_whitespace(lean_object* v_c_1576_, lean_object* v_s_1577_){
_start:
{
lean_object* v_pos_1578_; lean_object* v_toInputContext_1582_; uint8_t v___x_1583_; 
v_pos_1578_ = lean_ctor_get(v_s_1577_, 2);
v_toInputContext_1582_ = lean_ctor_get(v_c_1576_, 0);
v___x_1583_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1582_, v_pos_1578_);
if (v___x_1583_ == 0)
{
lean_object* v_inputString_1584_; uint32_t v_curr_1585_; uint32_t v___x_1586_; uint8_t v___x_1587_; 
v_inputString_1584_ = lean_ctor_get(v_toInputContext_1582_, 0);
v_curr_1585_ = lean_string_utf8_get_fast(v_inputString_1584_, v_pos_1578_);
v___x_1586_ = 9;
v___x_1587_ = lean_uint32_dec_eq(v_curr_1585_, v___x_1586_);
if (v___x_1587_ == 0)
{
uint32_t v___x_1588_; uint8_t v___x_1589_; 
v___x_1588_ = 13;
v___x_1589_ = lean_uint32_dec_eq(v_curr_1585_, v___x_1588_);
if (v___x_1589_ == 0)
{
uint32_t v___x_1590_; uint8_t v___x_1591_; 
v___x_1590_ = 32;
v___x_1591_ = lean_uint32_dec_eq(v_curr_1585_, v___x_1590_);
if (v___x_1591_ == 0)
{
uint32_t v___x_1592_; uint8_t v___x_1593_; 
v___x_1592_ = 10;
v___x_1593_ = lean_uint32_dec_eq(v_curr_1585_, v___x_1592_);
if (v___x_1593_ == 0)
{
uint32_t v___x_1594_; uint8_t v___x_1595_; 
v___x_1594_ = 45;
v___x_1595_ = lean_uint32_dec_eq(v_curr_1585_, v___x_1594_);
if (v___x_1595_ == 0)
{
uint32_t v___x_1596_; uint8_t v___x_1597_; 
v___x_1596_ = 47;
v___x_1597_ = lean_uint32_dec_eq(v_curr_1585_, v___x_1596_);
if (v___x_1597_ == 0)
{
lean_dec_ref(v_c_1576_);
return v_s_1577_;
}
else
{
lean_object* v_i_1598_; uint32_t v_curr_1599_; uint8_t v___x_1600_; 
v_i_1598_ = lean_string_utf8_next_fast(v_inputString_1584_, v_pos_1578_);
v_curr_1599_ = lean_string_utf8_get(v_inputString_1584_, v_i_1598_);
v___x_1600_ = lean_uint32_dec_eq(v_curr_1599_, v___x_1594_);
if (v___x_1600_ == 0)
{
lean_dec_ref(v_c_1576_);
return v_s_1577_;
}
else
{
lean_object* v_i_1601_; uint32_t v_curr_1602_; uint8_t v___x_1603_; 
v_i_1601_ = lean_string_utf8_next(v_inputString_1584_, v_i_1598_);
v_curr_1602_ = lean_string_utf8_get(v_inputString_1584_, v_i_1601_);
v___x_1603_ = lean_uint32_dec_eq(v_curr_1602_, v___x_1594_);
if (v___x_1603_ == 0)
{
uint32_t v___x_1604_; uint8_t v___x_1605_; 
v___x_1604_ = 33;
v___x_1605_ = lean_uint32_dec_eq(v_curr_1602_, v___x_1604_);
if (v___x_1605_ == 0)
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1606_ = lean_unsigned_to_nat(1u);
v___x_1607_ = lean_box(v___x_1605_);
v___x_1608_ = lean_alloc_closure((void*)(l_Lean_Parser_finishCommentBlock___boxed), 4, 2);
lean_closure_set(v___x_1608_, 0, v___x_1607_);
lean_closure_set(v___x_1608_, 1, v___x_1606_);
v___x_1609_ = lean_alloc_closure((void*)(l_Lean_Parser_whitespace), 2, 0);
v___x_1610_ = l_Lean_Parser_ParserState_next(v_s_1577_, v_c_1576_, v_i_1601_);
lean_dec(v_i_1601_);
v___x_1611_ = l_Lean_Parser_andthenFn(v___x_1608_, v___x_1609_, v_c_1576_, v___x_1610_);
return v___x_1611_;
}
else
{
lean_dec(v_i_1601_);
lean_dec_ref(v_c_1576_);
return v_s_1577_;
}
}
else
{
lean_dec(v_i_1601_);
lean_dec_ref(v_c_1576_);
return v_s_1577_;
}
}
}
}
else
{
lean_object* v_i_1612_; uint32_t v_curr_1613_; uint8_t v___x_1614_; 
v_i_1612_ = lean_string_utf8_next_fast(v_inputString_1584_, v_pos_1578_);
v_curr_1613_ = lean_string_utf8_get(v_inputString_1584_, v_i_1612_);
v___x_1614_ = lean_uint32_dec_eq(v_curr_1613_, v___x_1594_);
if (v___x_1614_ == 0)
{
lean_dec_ref(v_c_1576_);
return v_s_1577_;
}
else
{
lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; 
v___x_1615_ = ((lean_object*)(l_Lean_Parser_whitespace___closed__1));
v___x_1616_ = lean_alloc_closure((void*)(l_Lean_Parser_whitespace), 2, 0);
v___x_1617_ = l_Lean_Parser_ParserState_next(v_s_1577_, v_c_1576_, v_i_1612_);
v___x_1618_ = l_Lean_Parser_andthenFn(v___x_1615_, v___x_1616_, v_c_1576_, v___x_1617_);
return v___x_1618_;
}
}
}
else
{
lean_inc(v_pos_1578_);
goto v___jp_1579_;
}
}
else
{
lean_inc(v_pos_1578_);
goto v___jp_1579_;
}
}
else
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; 
lean_dec_ref(v_c_1576_);
v___x_1619_ = ((lean_object*)(l_Lean_Parser_whitespace___closed__2));
v___x_1620_ = lean_box(0);
v___x_1621_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1577_, v___x_1619_, v___x_1620_, v___x_1587_);
return v___x_1621_;
}
}
else
{
lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; 
lean_dec_ref(v_c_1576_);
v___x_1622_ = ((lean_object*)(l_Lean_Parser_whitespace___closed__3));
v___x_1623_ = lean_box(0);
v___x_1624_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1577_, v___x_1622_, v___x_1623_, v___x_1583_);
return v___x_1624_;
}
}
else
{
lean_dec_ref(v_c_1576_);
return v_s_1577_;
}
v___jp_1579_:
{
lean_object* v___x_1580_; 
v___x_1580_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1577_, v_c_1576_, v_pos_1578_);
lean_dec(v_pos_1578_);
v_s_1577_ = v___x_1580_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_mkEmptySubstringAt(lean_object* v_c_1625_, lean_object* v_p_1626_){
_start:
{
lean_object* v_toInputContext_1627_; lean_object* v_inputString_1628_; lean_object* v_endPos_1629_; uint8_t v___x_1630_; 
v_toInputContext_1627_ = lean_ctor_get(v_c_1625_, 0);
v_inputString_1628_ = lean_ctor_get(v_toInputContext_1627_, 0);
v_endPos_1629_ = lean_ctor_get(v_toInputContext_1627_, 3);
v___x_1630_ = lean_nat_dec_le(v_p_1626_, v_endPos_1629_);
if (v___x_1630_ == 0)
{
lean_object* v___x_1631_; 
lean_inc(v_endPos_1629_);
lean_inc_ref(v_inputString_1628_);
v___x_1631_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1631_, 0, v_inputString_1628_);
lean_ctor_set(v___x_1631_, 1, v_p_1626_);
lean_ctor_set(v___x_1631_, 2, v_endPos_1629_);
return v___x_1631_;
}
else
{
lean_object* v___x_1632_; 
lean_inc(v_p_1626_);
lean_inc_ref(v_inputString_1628_);
v___x_1632_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1632_, 0, v_inputString_1628_);
lean_ctor_set(v___x_1632_, 1, v_p_1626_);
lean_ctor_set(v___x_1632_, 2, v_p_1626_);
return v___x_1632_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserContext_mkEmptySubstringAt___boxed(lean_object* v_c_1633_, lean_object* v_p_1634_){
_start:
{
lean_object* v_res_1635_; 
v_res_1635_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1633_, v_p_1634_);
lean_dec_ref(v_c_1633_);
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux(lean_object* v_startPos_1636_, uint8_t v_trailingWs_1637_, lean_object* v_c_1638_, lean_object* v_s_1639_){
_start:
{
lean_object* v_toInputContext_1640_; lean_object* v_pos_1641_; lean_object* v_inputString_1642_; lean_object* v_endPos_1643_; lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1671_; 
v_toInputContext_1640_ = lean_ctor_get(v_c_1638_, 0);
lean_inc_ref(v_toInputContext_1640_);
v_pos_1641_ = lean_ctor_get(v_s_1639_, 2);
v_inputString_1642_ = lean_ctor_get(v_toInputContext_1640_, 0);
v_endPos_1643_ = lean_ctor_get(v_toInputContext_1640_, 3);
v_isSharedCheck_1671_ = !lean_is_exclusive(v_toInputContext_1640_);
if (v_isSharedCheck_1671_ == 0)
{
lean_object* v_unused_1672_; lean_object* v_unused_1673_; 
v_unused_1672_ = lean_ctor_get(v_toInputContext_1640_, 2);
lean_dec(v_unused_1672_);
v_unused_1673_ = lean_ctor_get(v_toInputContext_1640_, 1);
lean_dec(v_unused_1673_);
v___x_1645_ = v_toInputContext_1640_;
v_isShared_1646_ = v_isSharedCheck_1671_;
goto v_resetjp_1644_;
}
else
{
lean_inc(v_endPos_1643_);
lean_inc(v_inputString_1642_);
lean_dec(v_toInputContext_1640_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1671_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
lean_object* v_leading_1647_; lean_object* v_val_1648_; 
lean_inc(v_startPos_1636_);
v_leading_1647_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1638_, v_startPos_1636_);
v_val_1648_ = lean_string_utf8_extract(v_inputString_1642_, v_startPos_1636_, v_pos_1641_);
if (v_trailingWs_1637_ == 0)
{
lean_object* v_trailing_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1653_; 
lean_dec(v_endPos_1643_);
lean_dec_ref(v_inputString_1642_);
lean_inc(v_pos_1641_);
v_trailing_1649_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1638_, v_pos_1641_);
lean_dec_ref(v_c_1638_);
v___x_1650_ = lean_string_utf8_byte_size(v_val_1648_);
v___x_1651_ = lean_nat_add(v_startPos_1636_, v___x_1650_);
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 3, v___x_1651_);
lean_ctor_set(v___x_1645_, 2, v_trailing_1649_);
lean_ctor_set(v___x_1645_, 1, v_startPos_1636_);
lean_ctor_set(v___x_1645_, 0, v_leading_1647_);
v___x_1653_ = v___x_1645_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v_leading_1647_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v_startPos_1636_);
lean_ctor_set(v_reuseFailAlloc_1656_, 2, v_trailing_1649_);
lean_ctor_set(v_reuseFailAlloc_1656_, 3, v___x_1651_);
v___x_1653_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
lean_object* v_atom_1654_; lean_object* v___x_1655_; 
v_atom_1654_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_1654_, 0, v___x_1653_);
lean_ctor_set(v_atom_1654_, 1, v_val_1648_);
v___x_1655_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1639_, v_atom_1654_);
return v___x_1655_;
}
}
else
{
lean_object* v_s_1657_; lean_object* v___y_1659_; lean_object* v_pos_1667_; uint8_t v___x_1668_; 
lean_inc(v_pos_1641_);
v_s_1657_ = l_Lean_Parser_whitespace(v_c_1638_, v_s_1639_);
v_pos_1667_ = lean_ctor_get(v_s_1657_, 2);
v___x_1668_ = lean_nat_dec_le(v_pos_1667_, v_endPos_1643_);
if (v___x_1668_ == 0)
{
lean_object* v___x_1669_; 
v___x_1669_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1669_, 0, v_inputString_1642_);
lean_ctor_set(v___x_1669_, 1, v_pos_1641_);
lean_ctor_set(v___x_1669_, 2, v_endPos_1643_);
v___y_1659_ = v___x_1669_;
goto v___jp_1658_;
}
else
{
lean_object* v___x_1670_; 
lean_dec(v_endPos_1643_);
lean_inc(v_pos_1667_);
v___x_1670_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1670_, 0, v_inputString_1642_);
lean_ctor_set(v___x_1670_, 1, v_pos_1641_);
lean_ctor_set(v___x_1670_, 2, v_pos_1667_);
v___y_1659_ = v___x_1670_;
goto v___jp_1658_;
}
v___jp_1658_:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1663_; 
v___x_1660_ = lean_string_utf8_byte_size(v_val_1648_);
v___x_1661_ = lean_nat_add(v_startPos_1636_, v___x_1660_);
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 3, v___x_1661_);
lean_ctor_set(v___x_1645_, 2, v___y_1659_);
lean_ctor_set(v___x_1645_, 1, v_startPos_1636_);
lean_ctor_set(v___x_1645_, 0, v_leading_1647_);
v___x_1663_ = v___x_1645_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_leading_1647_);
lean_ctor_set(v_reuseFailAlloc_1666_, 1, v_startPos_1636_);
lean_ctor_set(v_reuseFailAlloc_1666_, 2, v___y_1659_);
lean_ctor_set(v_reuseFailAlloc_1666_, 3, v___x_1661_);
v___x_1663_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
lean_object* v_atom_1664_; lean_object* v___x_1665_; 
v_atom_1664_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_1664_, 0, v___x_1663_);
lean_ctor_set(v_atom_1664_, 1, v_val_1648_);
v___x_1665_ = l_Lean_Parser_ParserState_pushSyntax(v_s_1657_, v_atom_1664_);
return v___x_1665_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux___boxed(lean_object* v_startPos_1674_, lean_object* v_trailingWs_1675_, lean_object* v_c_1676_, lean_object* v_s_1677_){
_start:
{
uint8_t v_trailingWs_boxed_1678_; lean_object* v_res_1679_; 
v_trailingWs_boxed_1678_ = lean_unbox(v_trailingWs_1675_);
v_res_1679_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux(v_startPos_1674_, v_trailingWs_boxed_1678_, v_c_1676_, v_s_1677_);
return v_res_1679_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawFn(lean_object* v_p_1680_, uint8_t v_trailingWs_1681_, lean_object* v_c_1682_, lean_object* v_s_1683_){
_start:
{
lean_object* v_pos_1684_; lean_object* v_s_1685_; lean_object* v_errorMsg_1686_; lean_object* v___x_1687_; uint8_t v___x_1688_; 
v_pos_1684_ = lean_ctor_get(v_s_1683_, 2);
lean_inc(v_pos_1684_);
lean_inc_ref(v_c_1682_);
v_s_1685_ = lean_apply_2(v_p_1680_, v_c_1682_, v_s_1683_);
v_errorMsg_1686_ = lean_ctor_get(v_s_1685_, 4);
lean_inc(v_errorMsg_1686_);
v___x_1687_ = lean_box(0);
v___x_1688_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1686_, v___x_1687_);
lean_dec(v_errorMsg_1686_);
if (v___x_1688_ == 0)
{
lean_dec(v_pos_1684_);
lean_dec_ref(v_c_1682_);
return v_s_1685_;
}
else
{
lean_object* v___x_1689_; 
v___x_1689_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawAux(v_pos_1684_, v_trailingWs_1681_, v_c_1682_, v_s_1685_);
return v___x_1689_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawFn___boxed(lean_object* v_p_1690_, lean_object* v_trailingWs_1691_, lean_object* v_c_1692_, lean_object* v_s_1693_){
_start:
{
uint8_t v_trailingWs_boxed_1694_; lean_object* v_res_1695_; 
v_trailingWs_boxed_1694_ = lean_unbox(v_trailingWs_1691_);
v_res_1695_ = l_Lean_Parser_rawFn(v_p_1690_, v_trailingWs_boxed_1694_, v_c_1692_, v_s_1693_);
return v_res_1695_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_chFn___lam__0(uint32_t v_c_1696_, uint32_t v_d_1697_){
_start:
{
uint8_t v___x_1698_; 
v___x_1698_ = lean_uint32_dec_eq(v_c_1696_, v_d_1697_);
return v___x_1698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_chFn___lam__0___boxed(lean_object* v_c_1699_, lean_object* v_d_1700_){
_start:
{
uint32_t v_c_boxed_1701_; uint32_t v_d_boxed_1702_; uint8_t v_res_1703_; lean_object* v_r_1704_; 
v_c_boxed_1701_ = lean_unbox_uint32(v_c_1699_);
lean_dec(v_c_1699_);
v_d_boxed_1702_ = lean_unbox_uint32(v_d_1700_);
lean_dec(v_d_1700_);
v_res_1703_ = l_Lean_Parser_chFn___lam__0(v_c_boxed_1701_, v_d_boxed_1702_);
v_r_1704_ = lean_box(v_res_1703_);
return v_r_1704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_chFn(uint32_t v_c_1707_, uint8_t v_trailingWs_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_){
_start:
{
lean_object* v___x_1711_; lean_object* v___f_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; 
v___x_1711_ = lean_box_uint32(v_c_1707_);
v___f_1712_ = lean_alloc_closure((void*)(l_Lean_Parser_chFn___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1712_, 0, v___x_1711_);
v___x_1713_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_1714_ = ((lean_object*)(l_Lean_Parser_chFn___closed__1));
v___x_1715_ = lean_string_push(v___x_1714_, v_c_1707_);
v___x_1716_ = lean_string_append(v___x_1713_, v___x_1715_);
lean_dec_ref(v___x_1715_);
v___x_1717_ = lean_string_append(v___x_1716_, v___x_1713_);
v___x_1718_ = lean_alloc_closure((void*)(l_Lean_Parser_satisfyFn___boxed), 4, 2);
lean_closure_set(v___x_1718_, 0, v___f_1712_);
lean_closure_set(v___x_1718_, 1, v___x_1717_);
v___x_1719_ = l_Lean_Parser_rawFn(v___x_1718_, v_trailingWs_1708_, v_a_1709_, v_a_1710_);
return v___x_1719_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_chFn___boxed(lean_object* v_c_1720_, lean_object* v_trailingWs_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_){
_start:
{
uint32_t v_c_boxed_1724_; uint8_t v_trailingWs_boxed_1725_; lean_object* v_res_1726_; 
v_c_boxed_1724_ = lean_unbox_uint32(v_c_1720_);
lean_dec(v_c_1720_);
v_trailingWs_boxed_1725_ = lean_unbox(v_trailingWs_1721_);
v_res_1726_ = l_Lean_Parser_chFn(v_c_boxed_1724_, v_trailingWs_boxed_1725_, v_a_1722_, v_a_1723_);
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawCh(uint32_t v_c_1727_, uint8_t v_trailingWs_1728_){
_start:
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; 
v___x_1729_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_1730_ = lean_box_uint32(v_c_1727_);
v___x_1731_ = lean_box(v_trailingWs_1728_);
v___x_1732_ = lean_alloc_closure((void*)(l_Lean_Parser_chFn___boxed), 4, 2);
lean_closure_set(v___x_1732_, 0, v___x_1730_);
lean_closure_set(v___x_1732_, 1, v___x_1731_);
v___x_1733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1729_);
lean_ctor_set(v___x_1733_, 1, v___x_1732_);
return v___x_1733_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawCh___boxed(lean_object* v_c_1734_, lean_object* v_trailingWs_1735_){
_start:
{
uint32_t v_c_boxed_1736_; uint8_t v_trailingWs_boxed_1737_; lean_object* v_res_1738_; 
v_c_boxed_1736_ = lean_unbox_uint32(v_c_1734_);
lean_dec(v_c_1734_);
v_trailingWs_boxed_1737_ = lean_unbox(v_trailingWs_1735_);
v_res_1738_ = l_Lean_Parser_rawCh(v_c_boxed_1736_, v_trailingWs_boxed_1737_);
return v_res_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexDigitFn(lean_object* v_c_1740_, lean_object* v_s_1741_){
_start:
{
lean_object* v_pos_1742_; lean_object* v_toInputContext_1743_; uint8_t v___x_1744_; 
v_pos_1742_ = lean_ctor_get(v_s_1741_, 2);
v_toInputContext_1743_ = lean_ctor_get(v_c_1740_, 0);
v___x_1744_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1743_, v_pos_1742_);
if (v___x_1744_ == 0)
{
lean_object* v_inputString_1745_; uint8_t v___x_1746_; uint32_t v_curr_1751_; lean_object* v_i_1752_; uint32_t v___x_1765_; uint8_t v___x_1766_; 
v_inputString_1745_ = lean_ctor_get(v_toInputContext_1743_, 0);
v___x_1746_ = 1;
v_curr_1751_ = lean_string_utf8_get_fast(v_inputString_1745_, v_pos_1742_);
v_i_1752_ = lean_string_utf8_next_fast(v_inputString_1745_, v_pos_1742_);
v___x_1765_ = 48;
v___x_1766_ = lean_uint32_dec_le(v___x_1765_, v_curr_1751_);
if (v___x_1766_ == 0)
{
goto v___jp_1759_;
}
else
{
uint32_t v___x_1767_; uint8_t v___x_1768_; 
v___x_1767_ = 57;
v___x_1768_ = lean_uint32_dec_le(v_curr_1751_, v___x_1767_);
if (v___x_1768_ == 0)
{
goto v___jp_1759_;
}
else
{
lean_object* v___x_1769_; 
v___x_1769_ = l_Lean_Parser_ParserState_setPos(v_s_1741_, v_i_1752_);
return v___x_1769_;
}
}
v___jp_1747_:
{
lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; 
v___x_1748_ = ((lean_object*)(l_Lean_Parser_hexDigitFn___closed__0));
v___x_1749_ = lean_box(0);
v___x_1750_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1741_, v___x_1748_, v___x_1749_, v___x_1746_);
return v___x_1750_;
}
v___jp_1753_:
{
uint32_t v___x_1754_; uint8_t v___x_1755_; 
v___x_1754_ = 65;
v___x_1755_ = lean_uint32_dec_le(v___x_1754_, v_curr_1751_);
if (v___x_1755_ == 0)
{
goto v___jp_1747_;
}
else
{
uint32_t v___x_1756_; uint8_t v___x_1757_; 
v___x_1756_ = 70;
v___x_1757_ = lean_uint32_dec_le(v_curr_1751_, v___x_1756_);
if (v___x_1757_ == 0)
{
goto v___jp_1747_;
}
else
{
lean_object* v___x_1758_; 
v___x_1758_ = l_Lean_Parser_ParserState_setPos(v_s_1741_, v_i_1752_);
return v___x_1758_;
}
}
}
v___jp_1759_:
{
uint32_t v___x_1760_; uint8_t v___x_1761_; 
v___x_1760_ = 97;
v___x_1761_ = lean_uint32_dec_le(v___x_1760_, v_curr_1751_);
if (v___x_1761_ == 0)
{
goto v___jp_1753_;
}
else
{
uint32_t v___x_1762_; uint8_t v___x_1763_; 
v___x_1762_ = 102;
v___x_1763_ = lean_uint32_dec_le(v_curr_1751_, v___x_1762_);
if (v___x_1763_ == 0)
{
goto v___jp_1753_;
}
else
{
lean_object* v___x_1764_; 
v___x_1764_ = l_Lean_Parser_ParserState_setPos(v_s_1741_, v_i_1752_);
return v___x_1764_;
}
}
}
}
else
{
lean_object* v___x_1770_; lean_object* v___x_1771_; 
v___x_1770_ = lean_box(0);
v___x_1771_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1741_, v___x_1770_);
return v___x_1771_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexDigitFn___boxed(lean_object* v_c_1772_, lean_object* v_s_1773_){
_start:
{
lean_object* v_res_1774_; 
v_res_1774_ = l_Lean_Parser_hexDigitFn(v_c_1772_, v_s_1773_);
lean_dec_ref(v_c_1772_);
return v_res_1774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_stringGapFn(uint8_t v_seenNewline_1777_, lean_object* v_c_1778_, lean_object* v_s_1779_){
_start:
{
lean_object* v_pos_1780_; lean_object* v_toInputContext_1784_; uint8_t v___x_1785_; 
v_pos_1780_ = lean_ctor_get(v_s_1779_, 2);
v_toInputContext_1784_ = lean_ctor_get(v_c_1778_, 0);
v___x_1785_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1784_, v_pos_1780_);
if (v___x_1785_ == 0)
{
lean_object* v_inputString_1786_; uint8_t v___x_1787_; uint32_t v_curr_1788_; uint32_t v___x_1789_; uint8_t v___x_1790_; 
v_inputString_1786_ = lean_ctor_get(v_toInputContext_1784_, 0);
v___x_1787_ = 1;
v_curr_1788_ = lean_string_utf8_get_fast(v_inputString_1786_, v_pos_1780_);
v___x_1789_ = 10;
v___x_1790_ = lean_uint32_dec_eq(v_curr_1788_, v___x_1789_);
if (v___x_1790_ == 0)
{
uint32_t v___x_1791_; uint8_t v___x_1792_; 
v___x_1791_ = 32;
v___x_1792_ = lean_uint32_dec_eq(v_curr_1788_, v___x_1791_);
if (v___x_1792_ == 0)
{
uint32_t v___x_1793_; uint8_t v___x_1794_; 
v___x_1793_ = 9;
v___x_1794_ = lean_uint32_dec_eq(v_curr_1788_, v___x_1793_);
if (v___x_1794_ == 0)
{
uint32_t v___x_1795_; uint8_t v___x_1796_; 
v___x_1795_ = 13;
v___x_1796_ = lean_uint32_dec_eq(v_curr_1788_, v___x_1795_);
if (v___x_1796_ == 0)
{
if (v_seenNewline_1777_ == 0)
{
lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
v___x_1797_ = ((lean_object*)(l_Lean_Parser_stringGapFn___closed__0));
v___x_1798_ = lean_box(0);
v___x_1799_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1779_, v___x_1797_, v___x_1798_, v___x_1787_);
return v___x_1799_;
}
else
{
return v_s_1779_;
}
}
else
{
lean_inc(v_pos_1780_);
goto v___jp_1781_;
}
}
else
{
lean_inc(v_pos_1780_);
goto v___jp_1781_;
}
}
else
{
lean_inc(v_pos_1780_);
goto v___jp_1781_;
}
}
else
{
if (v_seenNewline_1777_ == 0)
{
lean_object* v___x_1800_; 
lean_inc(v_pos_1780_);
v___x_1800_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1779_, v_c_1778_, v_pos_1780_);
lean_dec(v_pos_1780_);
v_seenNewline_1777_ = v___x_1787_;
v_s_1779_ = v___x_1800_;
goto _start;
}
else
{
lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1802_ = ((lean_object*)(l_Lean_Parser_stringGapFn___closed__1));
v___x_1803_ = lean_box(0);
v___x_1804_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1779_, v___x_1802_, v___x_1803_, v___x_1787_);
return v___x_1804_;
}
}
}
else
{
return v_s_1779_;
}
v___jp_1781_:
{
lean_object* v___x_1782_; 
v___x_1782_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1779_, v_c_1778_, v_pos_1780_);
lean_dec(v_pos_1780_);
v_s_1779_ = v___x_1782_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_stringGapFn___boxed(lean_object* v_seenNewline_1805_, lean_object* v_c_1806_, lean_object* v_s_1807_){
_start:
{
uint8_t v_seenNewline_boxed_1808_; lean_object* v_res_1809_; 
v_seenNewline_boxed_1808_ = lean_unbox(v_seenNewline_1805_);
v_res_1809_ = l_Lean_Parser_stringGapFn(v_seenNewline_boxed_1808_, v_c_1806_, v_s_1807_);
lean_dec_ref(v_c_1806_);
return v_res_1809_;
}
}
static lean_object* _init_l_Lean_Parser_quotedCharCoreFn___closed__1(void){
_start:
{
lean_object* v___x_1811_; lean_object* v___x_1812_; 
v___x_1811_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
lean_inc_ref(v___x_1811_);
v___x_1812_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_1812_, 0, v___x_1811_);
lean_closure_set(v___x_1812_, 1, v___x_1811_);
return v___x_1812_;
}
}
static lean_object* _init_l_Lean_Parser_quotedCharCoreFn___closed__2(void){
_start:
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; 
v___x_1813_ = lean_obj_once(&l_Lean_Parser_quotedCharCoreFn___closed__1, &l_Lean_Parser_quotedCharCoreFn___closed__1_once, _init_l_Lean_Parser_quotedCharCoreFn___closed__1);
v___x_1814_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
v___x_1815_ = lean_alloc_closure((void*)(l_Lean_Parser_andthenFn), 4, 2);
lean_closure_set(v___x_1815_, 0, v___x_1814_);
lean_closure_set(v___x_1815_, 1, v___x_1813_);
return v___x_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharCoreFn(lean_object* v_isQuotable_1816_, uint8_t v_inString_1817_, lean_object* v_c_1818_, lean_object* v_s_1819_){
_start:
{
lean_object* v_pos_1820_; lean_object* v_toInputContext_1821_; uint8_t v___x_1822_; 
v_pos_1820_ = lean_ctor_get(v_s_1819_, 2);
v_toInputContext_1821_ = lean_ctor_get(v_c_1818_, 0);
v___x_1822_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1821_, v_pos_1820_);
if (v___x_1822_ == 0)
{
lean_object* v_inputString_1823_; uint32_t v_curr_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; uint8_t v___x_1827_; 
v_inputString_1823_ = lean_ctor_get(v_toInputContext_1821_, 0);
v_curr_1824_ = lean_string_utf8_get_fast(v_inputString_1823_, v_pos_1820_);
v___x_1825_ = lean_box_uint32(v_curr_1824_);
v___x_1826_ = lean_apply_1(v_isQuotable_1816_, v___x_1825_);
v___x_1827_ = lean_unbox(v___x_1826_);
if (v___x_1827_ == 0)
{
uint32_t v___x_1828_; uint8_t v___x_1829_; 
v___x_1828_ = 120;
v___x_1829_ = lean_uint32_dec_eq(v_curr_1824_, v___x_1828_);
if (v___x_1829_ == 0)
{
uint32_t v___x_1830_; uint8_t v___x_1831_; 
v___x_1830_ = 117;
v___x_1831_ = lean_uint32_dec_eq(v_curr_1824_, v___x_1830_);
if (v___x_1831_ == 0)
{
uint8_t v___x_1832_; 
v___x_1832_ = 1;
if (v_inString_1817_ == 0)
{
lean_dec_ref(v_c_1818_);
goto v___jp_1833_;
}
else
{
uint32_t v___x_1837_; uint8_t v___x_1838_; 
v___x_1837_ = 10;
v___x_1838_ = lean_uint32_dec_eq(v_curr_1824_, v___x_1837_);
if (v___x_1838_ == 0)
{
lean_dec_ref(v_c_1818_);
goto v___jp_1833_;
}
else
{
lean_object* v___x_1839_; 
v___x_1839_ = l_Lean_Parser_stringGapFn(v___x_1831_, v_c_1818_, v_s_1819_);
lean_dec_ref(v_c_1818_);
return v___x_1839_;
}
}
v___jp_1833_:
{
lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; 
v___x_1834_ = ((lean_object*)(l_Lean_Parser_quotedCharCoreFn___closed__0));
v___x_1835_ = lean_box(0);
v___x_1836_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1819_, v___x_1834_, v___x_1835_, v___x_1832_);
return v___x_1836_;
}
}
else
{
lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; 
lean_inc(v_pos_1820_);
v___x_1840_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
v___x_1841_ = lean_obj_once(&l_Lean_Parser_quotedCharCoreFn___closed__2, &l_Lean_Parser_quotedCharCoreFn___closed__2_once, _init_l_Lean_Parser_quotedCharCoreFn___closed__2);
v___x_1842_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1819_, v_c_1818_, v_pos_1820_);
lean_dec(v_pos_1820_);
v___x_1843_ = l_Lean_Parser_andthenFn(v___x_1840_, v___x_1841_, v_c_1818_, v___x_1842_);
return v___x_1843_;
}
}
else
{
lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; 
lean_inc(v_pos_1820_);
v___x_1844_ = lean_alloc_closure((void*)(l_Lean_Parser_hexDigitFn___boxed), 2, 0);
v___x_1845_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1819_, v_c_1818_, v_pos_1820_);
lean_dec(v_pos_1820_);
lean_inc_ref(v___x_1844_);
v___x_1846_ = l_Lean_Parser_andthenFn(v___x_1844_, v___x_1844_, v_c_1818_, v___x_1845_);
return v___x_1846_;
}
}
else
{
lean_object* v___x_1847_; 
lean_inc(v_pos_1820_);
v___x_1847_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_1819_, v_c_1818_, v_pos_1820_);
lean_dec(v_pos_1820_);
lean_dec_ref(v_c_1818_);
return v___x_1847_;
}
}
else
{
lean_object* v___x_1848_; lean_object* v___x_1849_; 
lean_dec_ref(v_c_1818_);
lean_dec_ref(v_isQuotable_1816_);
v___x_1848_ = lean_box(0);
v___x_1849_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1819_, v___x_1848_);
return v___x_1849_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharCoreFn___boxed(lean_object* v_isQuotable_1850_, lean_object* v_inString_1851_, lean_object* v_c_1852_, lean_object* v_s_1853_){
_start:
{
uint8_t v_inString_boxed_1854_; lean_object* v_res_1855_; 
v_inString_boxed_1854_ = lean_unbox(v_inString_1851_);
v_res_1855_ = l_Lean_Parser_quotedCharCoreFn(v_isQuotable_1850_, v_inString_boxed_1854_, v_c_1852_, v_s_1853_);
return v_res_1855_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isQuotableCharDefault(uint32_t v_c_1856_){
_start:
{
uint32_t v___x_1857_; uint8_t v___x_1858_; 
v___x_1857_ = 92;
v___x_1858_ = lean_uint32_dec_eq(v_c_1856_, v___x_1857_);
if (v___x_1858_ == 0)
{
uint32_t v___x_1859_; uint8_t v___x_1860_; 
v___x_1859_ = 34;
v___x_1860_ = lean_uint32_dec_eq(v_c_1856_, v___x_1859_);
if (v___x_1860_ == 0)
{
uint32_t v___x_1861_; uint8_t v___x_1862_; 
v___x_1861_ = 39;
v___x_1862_ = lean_uint32_dec_eq(v_c_1856_, v___x_1861_);
if (v___x_1862_ == 0)
{
uint32_t v___x_1863_; uint8_t v___x_1864_; 
v___x_1863_ = 114;
v___x_1864_ = lean_uint32_dec_eq(v_c_1856_, v___x_1863_);
if (v___x_1864_ == 0)
{
uint32_t v___x_1865_; uint8_t v___x_1866_; 
v___x_1865_ = 110;
v___x_1866_ = lean_uint32_dec_eq(v_c_1856_, v___x_1865_);
if (v___x_1866_ == 0)
{
uint32_t v___x_1867_; uint8_t v___x_1868_; 
v___x_1867_ = 116;
v___x_1868_ = lean_uint32_dec_eq(v_c_1856_, v___x_1867_);
return v___x_1868_;
}
else
{
return v___x_1866_;
}
}
else
{
return v___x_1864_;
}
}
else
{
return v___x_1862_;
}
}
else
{
return v___x_1860_;
}
}
else
{
return v___x_1858_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isQuotableCharDefault___boxed(lean_object* v_c_1869_){
_start:
{
uint32_t v_c_boxed_1870_; uint8_t v_res_1871_; lean_object* v_r_1872_; 
v_c_boxed_1870_ = lean_unbox_uint32(v_c_1869_);
lean_dec(v_c_1869_);
v_res_1871_ = l_Lean_Parser_isQuotableCharDefault(v_c_boxed_1870_);
v_r_1872_ = lean_box(v_res_1871_);
return v_r_1872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedCharFn(lean_object* v_a_1874_, lean_object* v_a_1875_){
_start:
{
lean_object* v___x_1876_; uint8_t v___x_1877_; lean_object* v___x_1878_; 
v___x_1876_ = ((lean_object*)(l_Lean_Parser_quotedCharFn___closed__0));
v___x_1877_ = 0;
v___x_1878_ = l_Lean_Parser_quotedCharCoreFn(v___x_1876_, v___x_1877_, v_a_1874_, v_a_1875_);
return v___x_1878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_quotedStringFn(lean_object* v_a_1879_, lean_object* v_a_1880_){
_start:
{
lean_object* v___x_1881_; uint8_t v___x_1882_; lean_object* v___x_1883_; 
v___x_1881_ = ((lean_object*)(l_Lean_Parser_quotedCharFn___closed__0));
v___x_1882_ = 1;
v___x_1883_ = l_Lean_Parser_quotedCharCoreFn(v___x_1881_, v___x_1882_, v_a_1879_, v_a_1880_);
return v___x_1883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkNodeToken(lean_object* v_n_1884_, lean_object* v_startPos_1885_, uint8_t v_includeWhitespace_1886_, lean_object* v_c_1887_, lean_object* v_s_1888_){
_start:
{
lean_object* v_pos_1889_; lean_object* v_errorMsg_1890_; lean_object* v___x_1891_; uint8_t v___x_1892_; 
v_pos_1889_ = lean_ctor_get(v_s_1888_, 2);
v_errorMsg_1890_ = lean_ctor_get(v_s_1888_, 4);
v___x_1891_ = lean_box(0);
v___x_1892_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1890_, v___x_1891_);
if (v___x_1892_ == 0)
{
lean_dec_ref(v_c_1887_);
lean_dec(v_startPos_1885_);
lean_dec(v_n_1884_);
return v_s_1888_;
}
else
{
lean_object* v_toInputContext_1893_; lean_object* v_inputString_1894_; lean_object* v_endPos_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1917_; 
lean_inc(v_pos_1889_);
v_toInputContext_1893_ = lean_ctor_get(v_c_1887_, 0);
lean_inc_ref(v_toInputContext_1893_);
v_inputString_1894_ = lean_ctor_get(v_toInputContext_1893_, 0);
v_endPos_1895_ = lean_ctor_get(v_toInputContext_1893_, 3);
v_isSharedCheck_1917_ = !lean_is_exclusive(v_toInputContext_1893_);
if (v_isSharedCheck_1917_ == 0)
{
lean_object* v_unused_1918_; lean_object* v_unused_1919_; 
v_unused_1918_ = lean_ctor_get(v_toInputContext_1893_, 2);
lean_dec(v_unused_1918_);
v_unused_1919_ = lean_ctor_get(v_toInputContext_1893_, 1);
lean_dec(v_unused_1919_);
v___x_1897_ = v_toInputContext_1893_;
v_isShared_1898_ = v_isSharedCheck_1917_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_endPos_1895_);
lean_inc(v_inputString_1894_);
lean_dec(v_toInputContext_1893_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1917_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v_leading_1899_; lean_object* v_val_1900_; lean_object* v___y_1902_; lean_object* v___y_1903_; lean_object* v___y_1910_; lean_object* v_pos_1911_; 
lean_inc(v_startPos_1885_);
v_leading_1899_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_1887_, v_startPos_1885_);
v_val_1900_ = lean_string_utf8_extract(v_inputString_1894_, v_startPos_1885_, v_pos_1889_);
if (v_includeWhitespace_1886_ == 0)
{
lean_dec_ref(v_c_1887_);
lean_inc(v_pos_1889_);
v___y_1910_ = v_s_1888_;
v_pos_1911_ = v_pos_1889_;
goto v___jp_1909_;
}
else
{
lean_object* v___x_1915_; lean_object* v_pos_1916_; 
v___x_1915_ = l_Lean_Parser_whitespace(v_c_1887_, v_s_1888_);
v_pos_1916_ = lean_ctor_get(v___x_1915_, 2);
lean_inc(v_pos_1916_);
v___y_1910_ = v___x_1915_;
v_pos_1911_ = v_pos_1916_;
goto v___jp_1909_;
}
v___jp_1901_:
{
lean_object* v_info_1905_; 
if (v_isShared_1898_ == 0)
{
lean_ctor_set(v___x_1897_, 3, v_pos_1889_);
lean_ctor_set(v___x_1897_, 2, v___y_1903_);
lean_ctor_set(v___x_1897_, 1, v_startPos_1885_);
lean_ctor_set(v___x_1897_, 0, v_leading_1899_);
v_info_1905_ = v___x_1897_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v_leading_1899_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_startPos_1885_);
lean_ctor_set(v_reuseFailAlloc_1908_, 2, v___y_1903_);
lean_ctor_set(v_reuseFailAlloc_1908_, 3, v_pos_1889_);
v_info_1905_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1906_ = l_Lean_Syntax_mkLit(v_n_1884_, v_val_1900_, v_info_1905_);
v___x_1907_ = l_Lean_Parser_ParserState_pushSyntax(v___y_1902_, v___x_1906_);
return v___x_1907_;
}
}
v___jp_1909_:
{
uint8_t v___x_1912_; 
v___x_1912_ = lean_nat_dec_le(v_pos_1911_, v_endPos_1895_);
if (v___x_1912_ == 0)
{
lean_object* v___x_1913_; 
lean_dec(v_pos_1911_);
lean_inc(v_pos_1889_);
v___x_1913_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1913_, 0, v_inputString_1894_);
lean_ctor_set(v___x_1913_, 1, v_pos_1889_);
lean_ctor_set(v___x_1913_, 2, v_endPos_1895_);
v___y_1902_ = v___y_1910_;
v___y_1903_ = v___x_1913_;
goto v___jp_1901_;
}
else
{
lean_object* v___x_1914_; 
lean_dec(v_endPos_1895_);
lean_inc(v_pos_1889_);
v___x_1914_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1914_, 0, v_inputString_1894_);
lean_ctor_set(v___x_1914_, 1, v_pos_1889_);
lean_ctor_set(v___x_1914_, 2, v_pos_1911_);
v___y_1902_ = v___y_1910_;
v___y_1903_ = v___x_1914_;
goto v___jp_1901_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkNodeToken___boxed(lean_object* v_n_1920_, lean_object* v_startPos_1921_, lean_object* v_includeWhitespace_1922_, lean_object* v_c_1923_, lean_object* v_s_1924_){
_start:
{
uint8_t v_includeWhitespace_boxed_1925_; lean_object* v_res_1926_; 
v_includeWhitespace_boxed_1925_ = lean_unbox(v_includeWhitespace_1922_);
v_res_1926_ = l_Lean_Parser_mkNodeToken(v_n_1920_, v_startPos_1921_, v_includeWhitespace_boxed_1925_, v_c_1923_, v_s_1924_);
return v_res_1926_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_charLitFnAux(lean_object* v_startPos_1931_, lean_object* v_c_1932_, lean_object* v_s_1933_){
_start:
{
lean_object* v_pos_1934_; lean_object* v_toInputContext_1935_; uint8_t v___x_1936_; 
v_pos_1934_ = lean_ctor_get(v_s_1933_, 2);
v_toInputContext_1935_ = lean_ctor_get(v_c_1932_, 0);
v___x_1936_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1935_, v_pos_1934_);
if (v___x_1936_ == 0)
{
lean_object* v_inputString_1937_; uint8_t v___x_1938_; lean_object* v___y_1940_; uint32_t v_curr_1955_; lean_object* v___x_1956_; lean_object* v_s_1957_; uint32_t v___x_1958_; uint8_t v___x_1959_; 
v_inputString_1937_ = lean_ctor_get(v_toInputContext_1935_, 0);
v___x_1938_ = 1;
v_curr_1955_ = lean_string_utf8_get_fast(v_inputString_1937_, v_pos_1934_);
v___x_1956_ = lean_string_utf8_next_fast(v_inputString_1937_, v_pos_1934_);
v_s_1957_ = l_Lean_Parser_ParserState_setPos(v_s_1933_, v___x_1956_);
v___x_1958_ = 92;
v___x_1959_ = lean_uint32_dec_eq(v_curr_1955_, v___x_1958_);
if (v___x_1959_ == 0)
{
v___y_1940_ = v_s_1957_;
goto v___jp_1939_;
}
else
{
lean_object* v___x_1960_; 
lean_inc_ref(v_c_1932_);
v___x_1960_ = l_Lean_Parser_quotedCharFn(v_c_1932_, v_s_1957_);
v___y_1940_ = v___x_1960_;
goto v___jp_1939_;
}
v___jp_1939_:
{
lean_object* v_pos_1941_; lean_object* v_errorMsg_1942_; lean_object* v___x_1943_; uint8_t v___x_1944_; 
v_pos_1941_ = lean_ctor_get(v___y_1940_, 2);
v_errorMsg_1942_ = lean_ctor_get(v___y_1940_, 4);
v___x_1943_ = lean_box(0);
v___x_1944_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_1942_, v___x_1943_);
if (v___x_1944_ == 0)
{
lean_dec_ref(v_c_1932_);
lean_dec(v_startPos_1931_);
return v___y_1940_;
}
else
{
uint32_t v_curr_1945_; lean_object* v___x_1946_; lean_object* v_s_1947_; uint32_t v___x_1948_; uint8_t v___x_1949_; 
v_curr_1945_ = lean_string_utf8_get(v_inputString_1937_, v_pos_1941_);
v___x_1946_ = lean_string_utf8_next(v_inputString_1937_, v_pos_1941_);
v_s_1947_ = l_Lean_Parser_ParserState_setPos(v___y_1940_, v___x_1946_);
v___x_1948_ = 39;
v___x_1949_ = lean_uint32_dec_eq(v_curr_1945_, v___x_1948_);
if (v___x_1949_ == 0)
{
lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; 
lean_dec_ref(v_c_1932_);
lean_dec(v_startPos_1931_);
v___x_1950_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__0));
v___x_1951_ = lean_box(0);
v___x_1952_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_1947_, v___x_1950_, v___x_1951_, v___x_1938_);
return v___x_1952_;
}
else
{
lean_object* v___x_1953_; lean_object* v___x_1954_; 
v___x_1953_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__2));
v___x_1954_ = l_Lean_Parser_mkNodeToken(v___x_1953_, v_startPos_1931_, v___x_1938_, v_c_1932_, v_s_1947_);
return v___x_1954_;
}
}
}
}
else
{
lean_object* v___x_1961_; lean_object* v___x_1962_; 
lean_dec_ref(v_c_1932_);
lean_dec(v_startPos_1931_);
v___x_1961_ = lean_box(0);
v___x_1962_ = l_Lean_Parser_ParserState_mkEOIError(v_s_1933_, v___x_1961_);
return v___x_1962_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFnAux___boxed(lean_object* v_startPos_1967_, lean_object* v_includeWhitespace_1968_, lean_object* v_c_1969_, lean_object* v_s_1970_){
_start:
{
uint8_t v_includeWhitespace_boxed_1971_; lean_object* v_res_1972_; 
v_includeWhitespace_boxed_1971_ = lean_unbox(v_includeWhitespace_1968_);
v_res_1972_ = l_Lean_Parser_strLitFnAux(v_startPos_1967_, v_includeWhitespace_boxed_1971_, v_c_1969_, v_s_1970_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFnAux(lean_object* v_startPos_1973_, uint8_t v_includeWhitespace_1974_, lean_object* v_c_1975_, lean_object* v_s_1976_){
_start:
{
lean_object* v_pos_1977_; lean_object* v_toInputContext_1978_; uint8_t v___x_1979_; 
v_pos_1977_ = lean_ctor_get(v_s_1976_, 2);
v_toInputContext_1978_ = lean_ctor_get(v_c_1975_, 0);
v___x_1979_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_1978_, v_pos_1977_);
if (v___x_1979_ == 0)
{
lean_object* v_inputString_1980_; uint32_t v_curr_1981_; lean_object* v___x_1982_; lean_object* v_s_1983_; uint32_t v___x_1984_; uint8_t v___x_1985_; 
v_inputString_1980_ = lean_ctor_get(v_toInputContext_1978_, 0);
v_curr_1981_ = lean_string_utf8_get_fast(v_inputString_1980_, v_pos_1977_);
v___x_1982_ = lean_string_utf8_next_fast(v_inputString_1980_, v_pos_1977_);
v_s_1983_ = l_Lean_Parser_ParserState_setPos(v_s_1976_, v___x_1982_);
v___x_1984_ = 34;
v___x_1985_ = lean_uint32_dec_eq(v_curr_1981_, v___x_1984_);
if (v___x_1985_ == 0)
{
uint32_t v___x_1986_; uint8_t v___x_1987_; 
v___x_1986_ = 92;
v___x_1987_ = lean_uint32_dec_eq(v_curr_1981_, v___x_1986_);
if (v___x_1987_ == 0)
{
v_s_1976_ = v_s_1983_;
goto _start;
}
else
{
lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
v___x_1989_ = lean_alloc_closure((void*)(l_Lean_Parser_quotedStringFn), 2, 0);
v___x_1990_ = lean_box(v_includeWhitespace_1974_);
v___x_1991_ = lean_alloc_closure((void*)(l_Lean_Parser_strLitFnAux___boxed), 4, 2);
lean_closure_set(v___x_1991_, 0, v_startPos_1973_);
lean_closure_set(v___x_1991_, 1, v___x_1990_);
v___x_1992_ = l_Lean_Parser_andthenFn(v___x_1989_, v___x_1991_, v_c_1975_, v_s_1983_);
return v___x_1992_;
}
}
else
{
lean_object* v___x_1993_; lean_object* v___x_1994_; 
v___x_1993_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_1994_ = l_Lean_Parser_mkNodeToken(v___x_1993_, v_startPos_1973_, v_includeWhitespace_1974_, v_c_1975_, v_s_1983_);
return v___x_1994_;
}
}
else
{
lean_object* v___x_1995_; lean_object* v___x_1996_; 
lean_dec_ref(v_c_1975_);
v___x_1995_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__2));
v___x_1996_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_1976_, v___x_1995_, v_startPos_1973_);
return v___x_1996_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_byteStrLitFnAux(lean_object* v_startPos_2003_, lean_object* v_c_2004_, lean_object* v_s_2005_){
_start:
{
lean_object* v_pos_2006_; lean_object* v_toInputContext_2007_; uint8_t v___x_2008_; 
v_pos_2006_ = lean_ctor_get(v_s_2005_, 2);
v_toInputContext_2007_ = lean_ctor_get(v_c_2004_, 0);
v___x_2008_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2007_, v_pos_2006_);
if (v___x_2008_ == 0)
{
lean_object* v_inputString_2009_; uint8_t v___x_2010_; uint32_t v_curr_2011_; uint32_t v___x_2012_; uint8_t v___x_2013_; 
v_inputString_2009_ = lean_ctor_get(v_toInputContext_2007_, 0);
v___x_2010_ = 1;
v_curr_2011_ = lean_string_utf8_get_fast(v_inputString_2009_, v_pos_2006_);
v___x_2012_ = 34;
v___x_2013_ = lean_uint32_dec_eq(v_curr_2011_, v___x_2012_);
if (v___x_2013_ == 0)
{
uint32_t v___x_2014_; uint8_t v___x_2015_; 
v___x_2014_ = 92;
v___x_2015_ = lean_uint32_dec_eq(v_curr_2011_, v___x_2014_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; lean_object* v___x_2017_; uint8_t v___x_2018_; 
v___x_2016_ = lean_unsigned_to_nat(128u);
v___x_2017_ = lean_uint32_to_nat(v_curr_2011_);
v___x_2018_ = lean_nat_dec_le(v___x_2016_, v___x_2017_);
lean_dec(v___x_2017_);
if (v___x_2018_ == 0)
{
lean_object* v___x_2019_; 
lean_inc(v_pos_2006_);
v___x_2019_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2005_, v_c_2004_, v_pos_2006_);
lean_dec(v_pos_2006_);
v_s_2005_ = v___x_2019_;
goto _start;
}
else
{
lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; 
lean_dec_ref(v_c_2004_);
lean_dec(v_startPos_2003_);
v___x_2021_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__0));
v___x_2022_ = lean_box(0);
v___x_2023_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2005_, v___x_2021_, v___x_2022_, v___x_2010_);
return v___x_2023_;
}
}
else
{
lean_object* v_s_2024_; lean_object* v_pos_2025_; uint8_t v___x_2026_; 
lean_inc(v_pos_2006_);
v_s_2024_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2005_, v_c_2004_, v_pos_2006_);
lean_dec(v_pos_2006_);
v_pos_2025_ = lean_ctor_get(v_s_2024_, 2);
v___x_2026_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2007_, v_pos_2025_);
if (v___x_2026_ == 0)
{
uint32_t v___x_2027_; uint32_t v___x_2028_; uint8_t v___x_2029_; 
v___x_2027_ = lean_string_utf8_get_fast(v_inputString_2009_, v_pos_2025_);
v___x_2028_ = 117;
v___x_2029_ = lean_uint32_dec_eq(v___x_2027_, v___x_2028_);
if (v___x_2029_ == 0)
{
lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2030_ = lean_alloc_closure((void*)(l_Lean_Parser_quotedStringFn), 2, 0);
v___x_2031_ = lean_alloc_closure((void*)(l_Lean_Parser_byteStrLitFnAux), 3, 1);
lean_closure_set(v___x_2031_, 0, v_startPos_2003_);
v___x_2032_ = l_Lean_Parser_andthenFn(v___x_2030_, v___x_2031_, v_c_2004_, v_s_2024_);
return v___x_2032_;
}
else
{
lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
lean_dec_ref(v_c_2004_);
lean_dec(v_startPos_2003_);
v___x_2033_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__1));
v___x_2034_ = lean_box(0);
v___x_2035_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2024_, v___x_2033_, v___x_2034_, v___x_2010_);
return v___x_2035_;
}
}
else
{
lean_object* v___x_2036_; lean_object* v___x_2037_; 
lean_dec_ref(v_c_2004_);
lean_dec(v_startPos_2003_);
v___x_2036_ = lean_box(0);
v___x_2037_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2024_, v___x_2036_);
return v___x_2037_;
}
}
}
else
{
lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; 
lean_inc(v_pos_2006_);
v___x_2038_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__3));
v___x_2039_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2005_, v_c_2004_, v_pos_2006_);
lean_dec(v_pos_2006_);
v___x_2040_ = l_Lean_Parser_mkNodeToken(v___x_2038_, v_startPos_2003_, v___x_2010_, v_c_2004_, v___x_2039_);
return v___x_2040_;
}
}
else
{
lean_object* v___x_2041_; lean_object* v___x_2042_; 
lean_dec_ref(v_c_2004_);
v___x_2041_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__4));
v___x_2042_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_2005_, v___x_2041_, v_startPos_2003_);
return v___x_2042_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isRawStrLitStart(lean_object* v_c_2043_, lean_object* v_i_2044_){
_start:
{
lean_object* v_toInputContext_2045_; uint8_t v___x_2046_; 
v_toInputContext_2045_ = lean_ctor_get(v_c_2043_, 0);
v___x_2046_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2045_, v_i_2044_);
if (v___x_2046_ == 0)
{
lean_object* v_inputString_2047_; uint32_t v_curr_2048_; uint32_t v___x_2049_; uint8_t v___x_2050_; 
v_inputString_2047_ = lean_ctor_get(v_toInputContext_2045_, 0);
v_curr_2048_ = lean_string_utf8_get_fast(v_inputString_2047_, v_i_2044_);
v___x_2049_ = 35;
v___x_2050_ = lean_uint32_dec_eq(v_curr_2048_, v___x_2049_);
if (v___x_2050_ == 0)
{
uint32_t v___x_2051_; uint8_t v___x_2052_; 
lean_dec(v_i_2044_);
v___x_2051_ = 34;
v___x_2052_ = lean_uint32_dec_eq(v_curr_2048_, v___x_2051_);
return v___x_2052_;
}
else
{
lean_object* v___x_2053_; 
v___x_2053_ = lean_string_utf8_next_fast(v_inputString_2047_, v_i_2044_);
lean_dec(v_i_2044_);
v_i_2044_ = v___x_2053_;
goto _start;
}
}
else
{
uint8_t v___x_2055_; 
lean_dec(v_i_2044_);
v___x_2055_ = 0;
return v___x_2055_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isRawStrLitStart___boxed(lean_object* v_c_2056_, lean_object* v_i_2057_){
_start:
{
uint8_t v_res_2058_; lean_object* v_r_2059_; 
v_res_2058_ = l_Lean_Parser_isRawStrLitStart(v_c_2056_, v_i_2057_);
lean_dec_ref(v_c_2056_);
v_r_2059_ = lean_box(v_res_2058_);
return v_r_2059_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(lean_object* v_startPos_2061_, lean_object* v_s_2062_){
_start:
{
lean_object* v___x_2063_; lean_object* v___x_2064_; 
v___x_2063_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated___closed__0));
v___x_2064_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_2062_, v___x_2063_, v_startPos_2061_);
return v___x_2064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState(lean_object* v_startPos_2065_, lean_object* v_num_2066_, lean_object* v_closingNum_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_){
_start:
{
lean_object* v_pos_2070_; lean_object* v_toInputContext_2071_; uint8_t v___x_2072_; 
v_pos_2070_ = lean_ctor_get(v_a_2069_, 2);
v_toInputContext_2071_ = lean_ctor_get(v_a_2068_, 0);
v___x_2072_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2071_, v_pos_2070_);
if (v___x_2072_ == 0)
{
lean_object* v_inputString_2073_; uint32_t v_curr_2074_; lean_object* v___x_2075_; lean_object* v_s_2076_; uint32_t v___x_2077_; uint8_t v___x_2078_; 
v_inputString_2073_ = lean_ctor_get(v_toInputContext_2071_, 0);
v_curr_2074_ = lean_string_utf8_get_fast(v_inputString_2073_, v_pos_2070_);
v___x_2075_ = lean_string_utf8_next_fast(v_inputString_2073_, v_pos_2070_);
v_s_2076_ = l_Lean_Parser_ParserState_setPos(v_a_2069_, v___x_2075_);
v___x_2077_ = 35;
v___x_2078_ = lean_uint32_dec_eq(v_curr_2074_, v___x_2077_);
if (v___x_2078_ == 0)
{
uint32_t v___x_2079_; uint8_t v___x_2080_; 
lean_dec(v_closingNum_2067_);
v___x_2079_ = 34;
v___x_2080_ = lean_uint32_dec_eq(v_curr_2074_, v___x_2079_);
if (v___x_2080_ == 0)
{
lean_object* v___x_2081_; 
v___x_2081_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(v_startPos_2065_, v_num_2066_, v_a_2068_, v_s_2076_);
return v___x_2081_;
}
else
{
lean_object* v___x_2082_; 
v___x_2082_ = lean_unsigned_to_nat(0u);
v_closingNum_2067_ = v___x_2082_;
v_a_2069_ = v_s_2076_;
goto _start;
}
}
else
{
lean_object* v___x_2084_; lean_object* v___x_2085_; uint8_t v___x_2086_; 
v___x_2084_ = lean_unsigned_to_nat(1u);
v___x_2085_ = lean_nat_add(v_closingNum_2067_, v___x_2084_);
lean_dec(v_closingNum_2067_);
v___x_2086_ = lean_nat_dec_eq(v___x_2085_, v_num_2066_);
if (v___x_2086_ == 0)
{
v_closingNum_2067_ = v___x_2085_;
v_a_2069_ = v_s_2076_;
goto _start;
}
else
{
lean_object* v___x_2088_; lean_object* v___x_2089_; 
lean_dec(v___x_2085_);
v___x_2088_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_2089_ = l_Lean_Parser_mkNodeToken(v___x_2088_, v_startPos_2065_, v___x_2086_, v_a_2068_, v_s_2076_);
return v___x_2089_;
}
}
}
else
{
lean_object* v___x_2090_; 
lean_dec_ref(v_a_2068_);
lean_dec(v_closingNum_2067_);
v___x_2090_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2065_, v_a_2069_);
return v___x_2090_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(lean_object* v_startPos_2091_, lean_object* v_num_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_){
_start:
{
lean_object* v_pos_2095_; lean_object* v_toInputContext_2096_; uint8_t v___x_2097_; 
v_pos_2095_ = lean_ctor_get(v_a_2094_, 2);
v_toInputContext_2096_ = lean_ctor_get(v_a_2093_, 0);
v___x_2097_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2096_, v_pos_2095_);
if (v___x_2097_ == 0)
{
lean_object* v_inputString_2098_; uint32_t v_curr_2099_; lean_object* v___x_2100_; lean_object* v_s_2101_; uint32_t v___x_2102_; uint8_t v___x_2103_; 
v_inputString_2098_ = lean_ctor_get(v_toInputContext_2096_, 0);
v_curr_2099_ = lean_string_utf8_get_fast(v_inputString_2098_, v_pos_2095_);
v___x_2100_ = lean_string_utf8_next_fast(v_inputString_2098_, v_pos_2095_);
v_s_2101_ = l_Lean_Parser_ParserState_setPos(v_a_2094_, v___x_2100_);
v___x_2102_ = 34;
v___x_2103_ = lean_uint32_dec_eq(v_curr_2099_, v___x_2102_);
if (v___x_2103_ == 0)
{
v_a_2094_ = v_s_2101_;
goto _start;
}
else
{
lean_object* v___x_2105_; uint8_t v___x_2106_; 
v___x_2105_ = lean_unsigned_to_nat(0u);
v___x_2106_ = lean_nat_dec_eq(v_num_2092_, v___x_2105_);
if (v___x_2106_ == 0)
{
lean_object* v___x_2107_; 
v___x_2107_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState(v_startPos_2091_, v_num_2092_, v___x_2105_, v_a_2093_, v_s_2101_);
return v___x_2107_;
}
else
{
lean_object* v___x_2108_; lean_object* v___x_2109_; 
v___x_2108_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_2109_ = l_Lean_Parser_mkNodeToken(v___x_2108_, v_startPos_2091_, v___x_2106_, v_a_2093_, v_s_2101_);
return v___x_2109_;
}
}
}
else
{
lean_object* v___x_2110_; 
lean_dec_ref(v_a_2093_);
v___x_2110_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2091_, v_a_2094_);
return v___x_2110_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState___boxed(lean_object* v_startPos_2111_, lean_object* v_num_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_){
_start:
{
lean_object* v_res_2115_; 
v_res_2115_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(v_startPos_2111_, v_num_2112_, v_a_2113_, v_a_2114_);
lean_dec(v_num_2112_);
return v_res_2115_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState___boxed(lean_object* v_startPos_2116_, lean_object* v_num_2117_, lean_object* v_closingNum_2118_, lean_object* v_a_2119_, lean_object* v_a_2120_){
_start:
{
lean_object* v_res_2121_; 
v_res_2121_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_closingState(v_startPos_2116_, v_num_2117_, v_closingNum_2118_, v_a_2119_, v_a_2120_);
lean_dec(v_num_2117_);
return v_res_2121_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_initState(lean_object* v_startPos_2122_, lean_object* v_num_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_){
_start:
{
lean_object* v_pos_2126_; lean_object* v_toInputContext_2127_; uint8_t v___x_2128_; 
v_pos_2126_ = lean_ctor_get(v_a_2125_, 2);
v_toInputContext_2127_ = lean_ctor_get(v_a_2124_, 0);
v___x_2128_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2127_, v_pos_2126_);
if (v___x_2128_ == 0)
{
lean_object* v_inputString_2129_; uint32_t v_curr_2130_; lean_object* v___x_2131_; lean_object* v_s_2132_; uint32_t v___x_2133_; uint8_t v___x_2134_; 
v_inputString_2129_ = lean_ctor_get(v_toInputContext_2127_, 0);
v_curr_2130_ = lean_string_utf8_get_fast(v_inputString_2129_, v_pos_2126_);
v___x_2131_ = lean_string_utf8_next_fast(v_inputString_2129_, v_pos_2126_);
v_s_2132_ = l_Lean_Parser_ParserState_setPos(v_a_2125_, v___x_2131_);
v___x_2133_ = 35;
v___x_2134_ = lean_uint32_dec_eq(v_curr_2130_, v___x_2133_);
if (v___x_2134_ == 0)
{
uint32_t v___x_2135_; uint8_t v___x_2136_; 
v___x_2135_ = 34;
v___x_2136_ = lean_uint32_dec_eq(v_curr_2130_, v___x_2135_);
if (v___x_2136_ == 0)
{
lean_object* v___x_2137_; 
lean_dec_ref(v_a_2124_);
lean_dec(v_num_2123_);
v___x_2137_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2122_, v_s_2132_);
return v___x_2137_;
}
else
{
lean_object* v___x_2138_; 
v___x_2138_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_normalState(v_startPos_2122_, v_num_2123_, v_a_2124_, v_s_2132_);
lean_dec(v_num_2123_);
return v___x_2138_;
}
}
else
{
lean_object* v___x_2139_; lean_object* v___x_2140_; 
v___x_2139_ = lean_unsigned_to_nat(1u);
v___x_2140_ = lean_nat_add(v_num_2123_, v___x_2139_);
lean_dec(v_num_2123_);
v_num_2123_ = v___x_2140_;
v_a_2125_ = v_s_2132_;
goto _start;
}
}
else
{
lean_object* v___x_2142_; 
lean_dec_ref(v_a_2124_);
lean_dec(v_num_2123_);
v___x_2142_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_errorUnterminated(v_startPos_2122_, v_a_2125_);
return v___x_2142_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawStrLitFnAux(lean_object* v_startPos_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_){
_start:
{
lean_object* v___x_2146_; lean_object* v___x_2147_; 
v___x_2146_ = lean_unsigned_to_nat(0u);
v___x_2147_ = l___private_Lean_Parser_Basic_0__Lean_Parser_rawStrLitFnAux_initState(v_startPos_2143_, v___x_2146_, v_a_2144_, v_a_2145_);
return v___x_2147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeDigitsFn(lean_object* v_isDigit_2149_, lean_object* v_expecting_2150_, uint8_t v_needDigit_2151_, lean_object* v_c_2152_, lean_object* v_s_2153_){
_start:
{
lean_object* v_pos_2154_; lean_object* v_toInputContext_2155_; uint8_t v___x_2156_; 
v_pos_2154_ = lean_ctor_get(v_s_2153_, 2);
v_toInputContext_2155_ = lean_ctor_get(v_c_2152_, 0);
v___x_2156_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2155_, v_pos_2154_);
if (v___x_2156_ == 0)
{
lean_object* v_inputString_2157_; uint8_t v___x_2158_; uint32_t v_curr_2159_; uint32_t v___x_2160_; uint8_t v___x_2161_; 
v_inputString_2157_ = lean_ctor_get(v_toInputContext_2155_, 0);
v___x_2158_ = 1;
v_curr_2159_ = lean_string_utf8_get_fast(v_inputString_2157_, v_pos_2154_);
v___x_2160_ = 95;
v___x_2161_ = lean_uint32_dec_eq(v_curr_2159_, v___x_2160_);
if (v___x_2161_ == 0)
{
lean_object* v___x_2162_; lean_object* v___x_2163_; uint8_t v___x_2164_; 
v___x_2162_ = lean_box_uint32(v_curr_2159_);
lean_inc_ref(v_isDigit_2149_);
v___x_2163_ = lean_apply_1(v_isDigit_2149_, v___x_2162_);
v___x_2164_ = lean_unbox(v___x_2163_);
if (v___x_2164_ == 0)
{
lean_dec_ref(v_isDigit_2149_);
if (v_needDigit_2151_ == 0)
{
lean_dec_ref(v_expecting_2150_);
return v_s_2153_;
}
else
{
lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; 
v___x_2165_ = ((lean_object*)(l_Lean_Parser_takeDigitsFn___closed__0));
v___x_2166_ = lean_box(0);
v___x_2167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2167_, 0, v_expecting_2150_);
lean_ctor_set(v___x_2167_, 1, v___x_2166_);
v___x_2168_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2153_, v___x_2165_, v___x_2167_, v___x_2158_);
return v___x_2168_;
}
}
else
{
lean_object* v___x_2169_; 
lean_inc(v_pos_2154_);
v___x_2169_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2153_, v_c_2152_, v_pos_2154_);
lean_dec(v_pos_2154_);
v_needDigit_2151_ = v___x_2161_;
v_s_2153_ = v___x_2169_;
goto _start;
}
}
else
{
lean_object* v___x_2171_; 
lean_inc(v_pos_2154_);
v___x_2171_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2153_, v_c_2152_, v_pos_2154_);
lean_dec(v_pos_2154_);
v_needDigit_2151_ = v___x_2158_;
v_s_2153_ = v___x_2171_;
goto _start;
}
}
else
{
lean_dec_ref(v_isDigit_2149_);
if (v_needDigit_2151_ == 0)
{
lean_dec_ref(v_expecting_2150_);
return v_s_2153_;
}
else
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; 
v___x_2173_ = lean_box(0);
v___x_2174_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2174_, 0, v_expecting_2150_);
lean_ctor_set(v___x_2174_, 1, v___x_2173_);
v___x_2175_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2153_, v___x_2174_);
return v___x_2175_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_takeDigitsFn___boxed(lean_object* v_isDigit_2176_, lean_object* v_expecting_2177_, lean_object* v_needDigit_2178_, lean_object* v_c_2179_, lean_object* v_s_2180_){
_start:
{
uint8_t v_needDigit_boxed_2181_; lean_object* v_res_2182_; 
v_needDigit_boxed_2181_ = lean_unbox(v_needDigit_2178_);
v_res_2182_ = l_Lean_Parser_takeDigitsFn(v_isDigit_2176_, v_expecting_2177_, v_needDigit_boxed_2181_, v_c_2179_, v_s_2180_);
lean_dec_ref(v_c_2179_);
return v_res_2182_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0(uint32_t v_c_2183_){
_start:
{
uint32_t v___x_2184_; uint8_t v___x_2185_; 
v___x_2184_ = 48;
v___x_2185_ = lean_uint32_dec_le(v___x_2184_, v_c_2183_);
if (v___x_2185_ == 0)
{
return v___x_2185_;
}
else
{
uint32_t v___x_2186_; uint8_t v___x_2187_; 
v___x_2186_ = 57;
v___x_2187_ = lean_uint32_dec_le(v_c_2183_, v___x_2186_);
return v___x_2187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0___boxed(lean_object* v_c_2188_){
_start:
{
uint32_t v_c_boxed_2189_; uint8_t v_res_2190_; lean_object* v_r_2191_; 
v_c_boxed_2189_ = lean_unbox_uint32(v_c_2188_);
lean_dec(v_c_2188_);
v_res_2190_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___lam__0(v_c_boxed_2189_);
v_r_2191_ = lean_box(v_res_2190_);
return v_r_2191_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp(lean_object* v_startPos_2196_, lean_object* v_c_2197_, lean_object* v_s_2198_, uint8_t v_hasBareDot_2199_){
_start:
{
lean_object* v_toInputContext_2200_; lean_object* v_pos_2201_; uint8_t v___x_2202_; 
v_toInputContext_2200_ = lean_ctor_get(v_c_2197_, 0);
v_pos_2201_ = lean_ctor_get(v_s_2198_, 2);
v___x_2202_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2200_, v_pos_2201_);
if (v___x_2202_ == 0)
{
lean_object* v_inputString_2203_; lean_object* v___f_2204_; uint8_t v___x_2205_; lean_object* v___y_2211_; lean_object* v___y_2221_; lean_object* v___y_2222_; uint32_t v_curr_2236_; uint32_t v___x_2248_; uint8_t v___x_2249_; 
v_inputString_2203_ = lean_ctor_get(v_toInputContext_2200_, 0);
v___f_2204_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v___x_2205_ = 1;
v_curr_2236_ = lean_string_utf8_get_fast(v_inputString_2203_, v_pos_2201_);
v___x_2248_ = 101;
v___x_2249_ = lean_uint32_dec_eq(v_curr_2236_, v___x_2248_);
if (v___x_2249_ == 0)
{
uint32_t v___x_2250_; uint8_t v___x_2251_; 
v___x_2250_ = 69;
v___x_2251_ = lean_uint32_dec_eq(v_curr_2236_, v___x_2250_);
if (v___x_2251_ == 0)
{
if (v_hasBareDot_2199_ == 0)
{
lean_dec(v_startPos_2196_);
return v_s_2198_;
}
else
{
uint32_t v___x_2252_; uint8_t v___x_2253_; 
v___x_2252_ = 65;
v___x_2253_ = lean_uint32_dec_le(v___x_2252_, v_curr_2236_);
if (v___x_2253_ == 0)
{
goto v___jp_2243_;
}
else
{
uint32_t v___x_2254_; uint8_t v___x_2255_; 
v___x_2254_ = 90;
v___x_2255_ = lean_uint32_dec_le(v_curr_2236_, v___x_2254_);
if (v___x_2255_ == 0)
{
goto v___jp_2243_;
}
else
{
goto v___jp_2231_;
}
}
}
}
else
{
lean_dec(v_startPos_2196_);
goto v___jp_2224_;
}
}
else
{
lean_dec(v_startPos_2196_);
goto v___jp_2224_;
}
v___jp_2206_:
{
lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; 
v___x_2207_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__1));
v___x_2208_ = lean_box(0);
v___x_2209_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_2198_, v___x_2207_, v___x_2208_, v___x_2205_);
return v___x_2209_;
}
v___jp_2210_:
{
uint32_t v_curr_2212_; uint32_t v___x_2213_; uint8_t v___x_2214_; 
v_curr_2212_ = lean_string_utf8_get(v_inputString_2203_, v___y_2211_);
v___x_2213_ = 48;
v___x_2214_ = lean_uint32_dec_le(v___x_2213_, v_curr_2212_);
if (v___x_2214_ == 0)
{
lean_dec(v___y_2211_);
goto v___jp_2206_;
}
else
{
uint32_t v___x_2215_; uint8_t v___x_2216_; 
v___x_2215_ = 57;
v___x_2216_ = lean_uint32_dec_le(v_curr_2212_, v___x_2215_);
if (v___x_2216_ == 0)
{
lean_dec(v___y_2211_);
goto v___jp_2206_;
}
else
{
lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2217_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2));
v___x_2218_ = l_Lean_Parser_ParserState_setPos(v_s_2198_, v___y_2211_);
v___x_2219_ = l_Lean_Parser_takeDigitsFn(v___f_2204_, v___x_2217_, v___x_2202_, v_c_2197_, v___x_2218_);
return v___x_2219_;
}
}
}
v___jp_2220_:
{
lean_object* v___x_2223_; 
v___x_2223_ = lean_string_utf8_next(v___y_2221_, v___y_2222_);
lean_dec(v___y_2222_);
v___y_2211_ = v___x_2223_;
goto v___jp_2210_;
}
v___jp_2224_:
{
lean_object* v_i_2225_; uint32_t v___x_2226_; uint32_t v___x_2227_; uint8_t v___x_2228_; 
v_i_2225_ = lean_string_utf8_next(v_inputString_2203_, v_pos_2201_);
v___x_2226_ = lean_string_utf8_get(v_inputString_2203_, v_i_2225_);
v___x_2227_ = 45;
v___x_2228_ = lean_uint32_dec_eq(v___x_2226_, v___x_2227_);
if (v___x_2228_ == 0)
{
uint32_t v___x_2229_; uint8_t v___x_2230_; 
v___x_2229_ = 43;
v___x_2230_ = lean_uint32_dec_eq(v___x_2226_, v___x_2229_);
if (v___x_2230_ == 0)
{
v___y_2211_ = v_i_2225_;
goto v___jp_2210_;
}
else
{
v___y_2221_ = v_inputString_2203_;
v___y_2222_ = v_i_2225_;
goto v___jp_2220_;
}
}
else
{
v___y_2221_ = v_inputString_2203_;
v___y_2222_ = v_i_2225_;
goto v___jp_2220_;
}
}
v___jp_2231_:
{
lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; 
v___x_2232_ = l_Lean_Parser_ParserState_setPos(v_s_2198_, v_startPos_2196_);
v___x_2233_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__3));
v___x_2234_ = lean_box(0);
v___x_2235_ = l_Lean_Parser_ParserState_mkUnexpectedError(v___x_2232_, v___x_2233_, v___x_2234_, v___x_2205_);
return v___x_2235_;
}
v___jp_2237_:
{
uint32_t v___x_2238_; uint8_t v___x_2239_; 
v___x_2238_ = 95;
v___x_2239_ = lean_uint32_dec_eq(v_curr_2236_, v___x_2238_);
if (v___x_2239_ == 0)
{
uint8_t v___x_2240_; 
v___x_2240_ = l_Lean_isLetterLike(v_curr_2236_);
if (v___x_2240_ == 0)
{
uint32_t v___x_2241_; uint8_t v___x_2242_; 
v___x_2241_ = l_Lean_idBeginEscape;
v___x_2242_ = lean_uint32_dec_eq(v_curr_2236_, v___x_2241_);
if (v___x_2242_ == 0)
{
lean_dec(v_startPos_2196_);
return v_s_2198_;
}
else
{
goto v___jp_2231_;
}
}
else
{
goto v___jp_2231_;
}
}
else
{
goto v___jp_2231_;
}
}
v___jp_2243_:
{
uint32_t v___x_2244_; uint8_t v___x_2245_; 
v___x_2244_ = 97;
v___x_2245_ = lean_uint32_dec_le(v___x_2244_, v_curr_2236_);
if (v___x_2245_ == 0)
{
goto v___jp_2237_;
}
else
{
uint32_t v___x_2246_; uint8_t v___x_2247_; 
v___x_2246_ = 122;
v___x_2247_ = lean_uint32_dec_le(v_curr_2236_, v___x_2246_);
if (v___x_2247_ == 0)
{
goto v___jp_2237_;
}
else
{
goto v___jp_2231_;
}
}
}
}
else
{
lean_dec(v_startPos_2196_);
return v_s_2198_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___boxed(lean_object* v_startPos_2256_, lean_object* v_c_2257_, lean_object* v_s_2258_, lean_object* v_hasBareDot_2259_){
_start:
{
uint8_t v_hasBareDot_boxed_2260_; lean_object* v_res_2261_; 
v_hasBareDot_boxed_2260_ = lean_unbox(v_hasBareDot_2259_);
v_res_2261_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp(v_startPos_2256_, v_c_2257_, v_s_2258_, v_hasBareDot_boxed_2260_);
lean_dec_ref(v_c_2257_);
return v_res_2261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot(lean_object* v_c_2262_, lean_object* v_s_2263_){
_start:
{
lean_object* v_toInputContext_2264_; lean_object* v_pos_2265_; lean_object* v_inputString_2266_; uint32_t v_curr_2267_; uint32_t v___x_2268_; uint8_t v___x_2269_; 
v_toInputContext_2264_ = lean_ctor_get(v_c_2262_, 0);
v_pos_2265_ = lean_ctor_get(v_s_2263_, 2);
v_inputString_2266_ = lean_ctor_get(v_toInputContext_2264_, 0);
v_curr_2267_ = lean_string_utf8_get(v_inputString_2266_, v_pos_2265_);
v___x_2268_ = 46;
v___x_2269_ = lean_uint32_dec_eq(v_curr_2267_, v___x_2268_);
if (v___x_2269_ == 0)
{
lean_object* v___x_2270_; lean_object* v___x_2271_; 
v___x_2270_ = lean_box(v___x_2269_);
v___x_2271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2271_, 0, v_s_2263_);
lean_ctor_set(v___x_2271_, 1, v___x_2270_);
return v___x_2271_;
}
else
{
lean_object* v_i_2272_; uint32_t v_curr_2277_; uint32_t v___x_2278_; uint8_t v___x_2279_; 
v_i_2272_ = lean_string_utf8_next(v_inputString_2266_, v_pos_2265_);
v_curr_2277_ = lean_string_utf8_get(v_inputString_2266_, v_i_2272_);
v___x_2278_ = 48;
v___x_2279_ = lean_uint32_dec_le(v___x_2278_, v_curr_2277_);
if (v___x_2279_ == 0)
{
goto v___jp_2273_;
}
else
{
uint32_t v___x_2280_; uint8_t v___x_2281_; 
v___x_2280_ = 57;
v___x_2281_ = lean_uint32_dec_le(v_curr_2277_, v___x_2280_);
if (v___x_2281_ == 0)
{
goto v___jp_2273_;
}
else
{
lean_object* v___f_2282_; lean_object* v___x_2283_; uint8_t v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; 
v___f_2282_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v___x_2283_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2));
v___x_2284_ = 0;
v___x_2285_ = l_Lean_Parser_ParserState_setPos(v_s_2263_, v_i_2272_);
v___x_2286_ = l_Lean_Parser_takeDigitsFn(v___f_2282_, v___x_2283_, v___x_2284_, v_c_2262_, v___x_2285_);
v___x_2287_ = lean_box(v___x_2284_);
v___x_2288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2288_, 0, v___x_2286_);
lean_ctor_set(v___x_2288_, 1, v___x_2287_);
return v___x_2288_;
}
}
v___jp_2273_:
{
lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; 
v___x_2274_ = l_Lean_Parser_ParserState_setPos(v_s_2263_, v_i_2272_);
v___x_2275_ = lean_box(v___x_2269_);
v___x_2276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2276_, 0, v___x_2274_);
lean_ctor_set(v___x_2276_, 1, v___x_2275_);
return v___x_2276_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot___boxed(lean_object* v_c_2289_, lean_object* v_s_2290_){
_start:
{
lean_object* v_res_2291_; 
v_res_2291_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot(v_c_2289_, v_s_2290_);
lean_dec_ref(v_c_2289_);
return v_res_2291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(lean_object* v_startPos_2295_, uint8_t v_includeWhitespace_2296_, lean_object* v_c_2297_, lean_object* v_s_2298_){
_start:
{
lean_object* v___x_2299_; lean_object* v_fst_2300_; lean_object* v_snd_2301_; uint8_t v___x_2302_; lean_object* v_s_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; 
v___x_2299_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptDot(v_c_2297_, v_s_2298_);
v_fst_2300_ = lean_ctor_get(v___x_2299_, 0);
lean_inc(v_fst_2300_);
v_snd_2301_ = lean_ctor_get(v___x_2299_, 1);
lean_inc(v_snd_2301_);
lean_dec_ref(v___x_2299_);
v___x_2302_ = lean_unbox(v_snd_2301_);
lean_dec(v_snd_2301_);
lean_inc(v_startPos_2295_);
v_s_2303_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp(v_startPos_2295_, v_c_2297_, v_fst_2300_, v___x_2302_);
v___x_2304_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__1));
v___x_2305_ = l_Lean_Parser_mkNodeToken(v___x_2304_, v_startPos_2295_, v_includeWhitespace_2296_, v_c_2297_, v_s_2303_);
return v___x_2305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___boxed(lean_object* v_startPos_2306_, lean_object* v_includeWhitespace_2307_, lean_object* v_c_2308_, lean_object* v_s_2309_){
_start:
{
uint8_t v_includeWhitespace_boxed_2310_; lean_object* v_res_2311_; 
v_includeWhitespace_boxed_2310_ = lean_unbox(v_includeWhitespace_2307_);
v_res_2311_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2306_, v_includeWhitespace_boxed_2310_, v_c_2308_, v_s_2309_);
return v_res_2311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_decimalNumberFn(lean_object* v_startPos_2315_, uint8_t v_includeWhitespace_2316_, lean_object* v_c_2317_, lean_object* v_s_2318_){
_start:
{
lean_object* v___f_2319_; lean_object* v___x_2320_; uint8_t v___x_2321_; lean_object* v_s_2322_; lean_object* v_pos_2323_; lean_object* v_toInputContext_2324_; uint8_t v___x_2325_; 
v___f_2319_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v___x_2320_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__2));
v___x_2321_ = 0;
v_s_2322_ = l_Lean_Parser_takeDigitsFn(v___f_2319_, v___x_2320_, v___x_2321_, v_c_2317_, v_s_2318_);
v_pos_2323_ = lean_ctor_get(v_s_2322_, 2);
v_toInputContext_2324_ = lean_ctor_get(v_c_2317_, 0);
v___x_2325_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2324_, v_pos_2323_);
if (v___x_2325_ == 0)
{
lean_object* v_inputString_2326_; uint32_t v_curr_2327_; lean_object* v_j_2340_; uint8_t v___x_2341_; 
v_inputString_2326_ = lean_ctor_get(v_toInputContext_2324_, 0);
v_curr_2327_ = lean_string_utf8_get_fast(v_inputString_2326_, v_pos_2323_);
v_j_2340_ = lean_string_utf8_next(v_inputString_2326_, v_pos_2323_);
v___x_2341_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2324_, v_j_2340_);
if (v___x_2341_ == 0)
{
uint32_t v___x_2342_; uint8_t v___x_2343_; 
v___x_2342_ = 46;
v___x_2343_ = lean_uint32_dec_eq(v_curr_2327_, v___x_2342_);
if (v___x_2343_ == 0)
{
lean_dec(v_j_2340_);
goto v___jp_2328_;
}
else
{
uint32_t v___x_2344_; uint8_t v___x_2345_; 
v___x_2344_ = lean_string_utf8_get_fast(v_inputString_2326_, v_j_2340_);
lean_dec(v_j_2340_);
v___x_2345_ = lean_uint32_dec_eq(v___x_2344_, v___x_2342_);
if (v___x_2345_ == 0)
{
goto v___jp_2328_;
}
else
{
lean_object* v___x_2346_; lean_object* v___x_2347_; 
v___x_2346_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2347_ = l_Lean_Parser_mkNodeToken(v___x_2346_, v_startPos_2315_, v_includeWhitespace_2316_, v_c_2317_, v_s_2322_);
return v___x_2347_;
}
}
}
else
{
lean_dec(v_j_2340_);
goto v___jp_2328_;
}
v___jp_2328_:
{
uint32_t v___x_2329_; uint8_t v___x_2330_; 
v___x_2329_ = 46;
v___x_2330_ = lean_uint32_dec_eq(v_curr_2327_, v___x_2329_);
if (v___x_2330_ == 0)
{
uint32_t v___x_2331_; uint8_t v___x_2332_; 
v___x_2331_ = 101;
v___x_2332_ = lean_uint32_dec_eq(v_curr_2327_, v___x_2331_);
if (v___x_2332_ == 0)
{
uint32_t v___x_2333_; uint8_t v___x_2334_; 
v___x_2333_ = 69;
v___x_2334_ = lean_uint32_dec_eq(v_curr_2327_, v___x_2333_);
if (v___x_2334_ == 0)
{
lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2335_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2336_ = l_Lean_Parser_mkNodeToken(v___x_2335_, v_startPos_2315_, v_includeWhitespace_2316_, v_c_2317_, v_s_2322_);
return v___x_2336_;
}
else
{
lean_object* v___x_2337_; 
v___x_2337_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2315_, v_includeWhitespace_2316_, v_c_2317_, v_s_2322_);
return v___x_2337_;
}
}
else
{
lean_object* v___x_2338_; 
v___x_2338_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2315_, v_includeWhitespace_2316_, v_c_2317_, v_s_2322_);
return v___x_2338_;
}
}
else
{
lean_object* v___x_2339_; 
v___x_2339_ = l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific(v_startPos_2315_, v_includeWhitespace_2316_, v_c_2317_, v_s_2322_);
return v___x_2339_;
}
}
}
else
{
lean_object* v___x_2348_; lean_object* v___x_2349_; 
v___x_2348_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2349_ = l_Lean_Parser_mkNodeToken(v___x_2348_, v_startPos_2315_, v___x_2325_, v_c_2317_, v_s_2322_);
return v___x_2349_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_decimalNumberFn___boxed(lean_object* v_startPos_2350_, lean_object* v_includeWhitespace_2351_, lean_object* v_c_2352_, lean_object* v_s_2353_){
_start:
{
uint8_t v_includeWhitespace_boxed_2354_; lean_object* v_res_2355_; 
v_includeWhitespace_boxed_2354_ = lean_unbox(v_includeWhitespace_2351_);
v_res_2355_ = l_Lean_Parser_decimalNumberFn(v_startPos_2350_, v_includeWhitespace_boxed_2354_, v_c_2352_, v_s_2353_);
return v_res_2355_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_binNumberFn___lam__0(uint32_t v_c_2356_){
_start:
{
uint32_t v___x_2357_; uint8_t v___x_2358_; 
v___x_2357_ = 48;
v___x_2358_ = lean_uint32_dec_eq(v_c_2356_, v___x_2357_);
if (v___x_2358_ == 0)
{
uint32_t v___x_2359_; uint8_t v___x_2360_; 
v___x_2359_ = 49;
v___x_2360_ = lean_uint32_dec_eq(v_c_2356_, v___x_2359_);
return v___x_2360_;
}
else
{
return v___x_2358_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn___lam__0___boxed(lean_object* v_c_2361_){
_start:
{
uint32_t v_c_boxed_2362_; uint8_t v_res_2363_; lean_object* v_r_2364_; 
v_c_boxed_2362_ = lean_unbox_uint32(v_c_2361_);
lean_dec(v_c_2361_);
v_res_2363_ = l_Lean_Parser_binNumberFn___lam__0(v_c_boxed_2362_);
v_r_2364_ = lean_box(v_res_2363_);
return v_r_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn(lean_object* v_startPos_2367_, uint8_t v_includeWhitespace_2368_, lean_object* v_c_2369_, lean_object* v_s_2370_){
_start:
{
lean_object* v___f_2371_; lean_object* v___x_2372_; uint8_t v___x_2373_; lean_object* v_s_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; 
v___f_2371_ = ((lean_object*)(l_Lean_Parser_binNumberFn___closed__0));
v___x_2372_ = ((lean_object*)(l_Lean_Parser_binNumberFn___closed__1));
v___x_2373_ = 1;
v_s_2374_ = l_Lean_Parser_takeDigitsFn(v___f_2371_, v___x_2372_, v___x_2373_, v_c_2369_, v_s_2370_);
v___x_2375_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2376_ = l_Lean_Parser_mkNodeToken(v___x_2375_, v_startPos_2367_, v_includeWhitespace_2368_, v_c_2369_, v_s_2374_);
return v___x_2376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_binNumberFn___boxed(lean_object* v_startPos_2377_, lean_object* v_includeWhitespace_2378_, lean_object* v_c_2379_, lean_object* v_s_2380_){
_start:
{
uint8_t v_includeWhitespace_boxed_2381_; lean_object* v_res_2382_; 
v_includeWhitespace_boxed_2381_ = lean_unbox(v_includeWhitespace_2378_);
v_res_2382_ = l_Lean_Parser_binNumberFn(v_startPos_2377_, v_includeWhitespace_boxed_2381_, v_c_2379_, v_s_2380_);
return v_res_2382_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_octalNumberFn___lam__0(uint32_t v_c_2383_){
_start:
{
uint32_t v___x_2384_; uint8_t v___x_2385_; 
v___x_2384_ = 48;
v___x_2385_ = lean_uint32_dec_le(v___x_2384_, v_c_2383_);
if (v___x_2385_ == 0)
{
return v___x_2385_;
}
else
{
uint32_t v___x_2386_; uint8_t v___x_2387_; 
v___x_2386_ = 55;
v___x_2387_ = lean_uint32_dec_le(v_c_2383_, v___x_2386_);
return v___x_2387_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn___lam__0___boxed(lean_object* v_c_2388_){
_start:
{
uint32_t v_c_boxed_2389_; uint8_t v_res_2390_; lean_object* v_r_2391_; 
v_c_boxed_2389_ = lean_unbox_uint32(v_c_2388_);
lean_dec(v_c_2388_);
v_res_2390_ = l_Lean_Parser_octalNumberFn___lam__0(v_c_boxed_2389_);
v_r_2391_ = lean_box(v_res_2390_);
return v_r_2391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn(lean_object* v_startPos_2394_, uint8_t v_includeWhitespace_2395_, lean_object* v_c_2396_, lean_object* v_s_2397_){
_start:
{
lean_object* v___f_2398_; lean_object* v___x_2399_; uint8_t v___x_2400_; lean_object* v_s_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; 
v___f_2398_ = ((lean_object*)(l_Lean_Parser_octalNumberFn___closed__0));
v___x_2399_ = ((lean_object*)(l_Lean_Parser_octalNumberFn___closed__1));
v___x_2400_ = 1;
v_s_2401_ = l_Lean_Parser_takeDigitsFn(v___f_2398_, v___x_2399_, v___x_2400_, v_c_2396_, v_s_2397_);
v___x_2402_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2403_ = l_Lean_Parser_mkNodeToken(v___x_2402_, v_startPos_2394_, v_includeWhitespace_2395_, v_c_2396_, v_s_2401_);
return v___x_2403_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_octalNumberFn___boxed(lean_object* v_startPos_2404_, lean_object* v_includeWhitespace_2405_, lean_object* v_c_2406_, lean_object* v_s_2407_){
_start:
{
uint8_t v_includeWhitespace_boxed_2408_; lean_object* v_res_2409_; 
v_includeWhitespace_boxed_2408_ = lean_unbox(v_includeWhitespace_2405_);
v_res_2409_ = l_Lean_Parser_octalNumberFn(v_startPos_2404_, v_includeWhitespace_boxed_2408_, v_c_2406_, v_s_2407_);
return v_res_2409_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit(uint32_t v_c_2410_){
_start:
{
uint32_t v___x_2421_; uint8_t v___x_2422_; 
v___x_2421_ = 48;
v___x_2422_ = lean_uint32_dec_le(v___x_2421_, v_c_2410_);
if (v___x_2422_ == 0)
{
goto v___jp_2416_;
}
else
{
uint32_t v___x_2423_; uint8_t v___x_2424_; 
v___x_2423_ = 57;
v___x_2424_ = lean_uint32_dec_le(v_c_2410_, v___x_2423_);
if (v___x_2424_ == 0)
{
goto v___jp_2416_;
}
else
{
return v___x_2424_;
}
}
v___jp_2411_:
{
uint32_t v___x_2412_; uint8_t v___x_2413_; 
v___x_2412_ = 65;
v___x_2413_ = lean_uint32_dec_le(v___x_2412_, v_c_2410_);
if (v___x_2413_ == 0)
{
return v___x_2413_;
}
else
{
uint32_t v___x_2414_; uint8_t v___x_2415_; 
v___x_2414_ = 70;
v___x_2415_ = lean_uint32_dec_le(v_c_2410_, v___x_2414_);
return v___x_2415_;
}
}
v___jp_2416_:
{
uint32_t v___x_2417_; uint8_t v___x_2418_; 
v___x_2417_ = 97;
v___x_2418_ = lean_uint32_dec_le(v___x_2417_, v_c_2410_);
if (v___x_2418_ == 0)
{
goto v___jp_2411_;
}
else
{
uint32_t v___x_2419_; uint8_t v___x_2420_; 
v___x_2419_ = 102;
v___x_2420_ = lean_uint32_dec_le(v_c_2410_, v___x_2419_);
if (v___x_2420_ == 0)
{
goto v___jp_2411_;
}
else
{
return v___x_2420_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit___boxed(lean_object* v_c_2425_){
_start:
{
uint32_t v_c_boxed_2426_; uint8_t v_res_2427_; lean_object* v_r_2428_; 
v_c_boxed_2426_ = lean_unbox_uint32(v_c_2425_);
lean_dec(v_c_2425_);
v_res_2427_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isHexDigit(v_c_boxed_2426_);
v_r_2428_ = lean_box(v_res_2427_);
return v_r_2428_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_hexNumberFn___lam__0(uint32_t v___y_2429_){
_start:
{
uint32_t v___x_2440_; uint8_t v___x_2441_; 
v___x_2440_ = 48;
v___x_2441_ = lean_uint32_dec_le(v___x_2440_, v___y_2429_);
if (v___x_2441_ == 0)
{
goto v___jp_2435_;
}
else
{
uint32_t v___x_2442_; uint8_t v___x_2443_; 
v___x_2442_ = 57;
v___x_2443_ = lean_uint32_dec_le(v___y_2429_, v___x_2442_);
if (v___x_2443_ == 0)
{
goto v___jp_2435_;
}
else
{
return v___x_2443_;
}
}
v___jp_2430_:
{
uint32_t v___x_2431_; uint8_t v___x_2432_; 
v___x_2431_ = 65;
v___x_2432_ = lean_uint32_dec_le(v___x_2431_, v___y_2429_);
if (v___x_2432_ == 0)
{
return v___x_2432_;
}
else
{
uint32_t v___x_2433_; uint8_t v___x_2434_; 
v___x_2433_ = 70;
v___x_2434_ = lean_uint32_dec_le(v___y_2429_, v___x_2433_);
return v___x_2434_;
}
}
v___jp_2435_:
{
uint32_t v___x_2436_; uint8_t v___x_2437_; 
v___x_2436_ = 97;
v___x_2437_ = lean_uint32_dec_le(v___x_2436_, v___y_2429_);
if (v___x_2437_ == 0)
{
goto v___jp_2430_;
}
else
{
uint32_t v___x_2438_; uint8_t v___x_2439_; 
v___x_2438_ = 102;
v___x_2439_ = lean_uint32_dec_le(v___y_2429_, v___x_2438_);
if (v___x_2439_ == 0)
{
goto v___jp_2430_;
}
else
{
return v___x_2439_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn___lam__0___boxed(lean_object* v___y_2444_){
_start:
{
uint32_t v___y_110__boxed_2445_; uint8_t v_res_2446_; lean_object* v_r_2447_; 
v___y_110__boxed_2445_ = lean_unbox_uint32(v___y_2444_);
lean_dec(v___y_2444_);
v_res_2446_ = l_Lean_Parser_hexNumberFn___lam__0(v___y_110__boxed_2445_);
v_r_2447_ = lean_box(v_res_2446_);
return v_r_2447_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn(lean_object* v_startPos_2450_, uint8_t v_includeWhitespace_2451_, lean_object* v_kind_2452_, lean_object* v_c_2453_, lean_object* v_s_2454_){
_start:
{
lean_object* v___f_2455_; lean_object* v___x_2456_; uint8_t v___x_2457_; lean_object* v_s_2458_; lean_object* v___x_2459_; 
v___f_2455_ = ((lean_object*)(l_Lean_Parser_hexNumberFn___closed__0));
v___x_2456_ = ((lean_object*)(l_Lean_Parser_hexNumberFn___closed__1));
v___x_2457_ = 1;
v_s_2458_ = l_Lean_Parser_takeDigitsFn(v___f_2455_, v___x_2456_, v___x_2457_, v_c_2453_, v_s_2454_);
v___x_2459_ = l_Lean_Parser_mkNodeToken(v_kind_2452_, v_startPos_2450_, v_includeWhitespace_2451_, v_c_2453_, v_s_2458_);
return v___x_2459_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexNumberFn___boxed(lean_object* v_startPos_2460_, lean_object* v_includeWhitespace_2461_, lean_object* v_kind_2462_, lean_object* v_c_2463_, lean_object* v_s_2464_){
_start:
{
uint8_t v_includeWhitespace_boxed_2465_; lean_object* v_res_2466_; 
v_includeWhitespace_boxed_2465_ = lean_unbox(v_includeWhitespace_2461_);
v_res_2466_ = l_Lean_Parser_hexNumberFn(v_startPos_2460_, v_includeWhitespace_boxed_2465_, v_kind_2462_, v_c_2463_, v_s_2464_);
return v_res_2466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_numberFnAux(uint8_t v_includeWhitespace_2468_, lean_object* v_c_2469_, lean_object* v_s_2470_){
_start:
{
lean_object* v_pos_2474_; lean_object* v_toInputContext_2475_; uint8_t v___x_2476_; 
v_pos_2474_ = lean_ctor_get(v_s_2470_, 2);
v_toInputContext_2475_ = lean_ctor_get(v_c_2469_, 0);
v___x_2476_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2475_, v_pos_2474_);
if (v___x_2476_ == 0)
{
lean_object* v_inputString_2477_; uint32_t v_curr_2478_; uint32_t v___x_2479_; uint8_t v___x_2480_; 
v_inputString_2477_ = lean_ctor_get(v_toInputContext_2475_, 0);
v_curr_2478_ = lean_string_utf8_get_fast(v_inputString_2477_, v_pos_2474_);
v___x_2479_ = 48;
v___x_2480_ = lean_uint32_dec_eq(v_curr_2478_, v___x_2479_);
if (v___x_2480_ == 0)
{
uint8_t v___x_2481_; 
v___x_2481_ = lean_uint32_dec_le(v___x_2479_, v_curr_2478_);
if (v___x_2481_ == 0)
{
lean_dec_ref(v_c_2469_);
goto v___jp_2471_;
}
else
{
uint32_t v___x_2482_; uint8_t v___x_2483_; 
v___x_2482_ = 57;
v___x_2483_ = lean_uint32_dec_le(v_curr_2478_, v___x_2482_);
if (v___x_2483_ == 0)
{
lean_dec_ref(v_c_2469_);
goto v___jp_2471_;
}
else
{
lean_object* v___x_2484_; lean_object* v___x_2485_; 
lean_inc(v_pos_2474_);
v___x_2484_ = l_Lean_Parser_ParserState_next(v_s_2470_, v_c_2469_, v_pos_2474_);
v___x_2485_ = l_Lean_Parser_decimalNumberFn(v_pos_2474_, v_includeWhitespace_2468_, v_c_2469_, v___x_2484_);
return v___x_2485_;
}
}
}
else
{
lean_object* v_i_2486_; uint32_t v_curr_2497_; uint32_t v___x_2498_; uint8_t v___x_2499_; 
lean_inc(v_pos_2474_);
v_i_2486_ = lean_string_utf8_next_fast(v_inputString_2477_, v_pos_2474_);
v_curr_2497_ = lean_string_utf8_get(v_inputString_2477_, v_i_2486_);
v___x_2498_ = 98;
v___x_2499_ = lean_uint32_dec_eq(v_curr_2497_, v___x_2498_);
if (v___x_2499_ == 0)
{
uint32_t v___x_2500_; uint8_t v___x_2501_; 
v___x_2500_ = 66;
v___x_2501_ = lean_uint32_dec_eq(v_curr_2497_, v___x_2500_);
if (v___x_2501_ == 0)
{
uint32_t v___x_2502_; uint8_t v___x_2503_; 
v___x_2502_ = 111;
v___x_2503_ = lean_uint32_dec_eq(v_curr_2497_, v___x_2502_);
if (v___x_2503_ == 0)
{
uint32_t v___x_2504_; uint8_t v___x_2505_; 
v___x_2504_ = 79;
v___x_2505_ = lean_uint32_dec_eq(v_curr_2497_, v___x_2504_);
if (v___x_2505_ == 0)
{
uint32_t v___x_2506_; uint8_t v___x_2507_; 
v___x_2506_ = 120;
v___x_2507_ = lean_uint32_dec_eq(v_curr_2497_, v___x_2506_);
if (v___x_2507_ == 0)
{
uint32_t v___x_2508_; uint8_t v___x_2509_; 
v___x_2508_ = 88;
v___x_2509_ = lean_uint32_dec_eq(v_curr_2497_, v___x_2508_);
if (v___x_2509_ == 0)
{
lean_object* v___x_2510_; lean_object* v___x_2511_; 
v___x_2510_ = l_Lean_Parser_ParserState_setPos(v_s_2470_, v_i_2486_);
v___x_2511_ = l_Lean_Parser_decimalNumberFn(v_pos_2474_, v_includeWhitespace_2468_, v_c_2469_, v___x_2510_);
return v___x_2511_;
}
else
{
goto v___jp_2487_;
}
}
else
{
goto v___jp_2487_;
}
}
else
{
goto v___jp_2491_;
}
}
else
{
goto v___jp_2491_;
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
v___jp_2487_:
{
lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2488_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_2489_ = l_Lean_Parser_ParserState_next(v_s_2470_, v_c_2469_, v_i_2486_);
v___x_2490_ = l_Lean_Parser_hexNumberFn(v_pos_2474_, v_includeWhitespace_2468_, v___x_2488_, v_c_2469_, v___x_2489_);
return v___x_2490_;
}
v___jp_2491_:
{
lean_object* v___x_2492_; lean_object* v___x_2493_; 
v___x_2492_ = l_Lean_Parser_ParserState_next(v_s_2470_, v_c_2469_, v_i_2486_);
v___x_2493_ = l_Lean_Parser_octalNumberFn(v_pos_2474_, v_includeWhitespace_2468_, v_c_2469_, v___x_2492_);
return v___x_2493_;
}
v___jp_2494_:
{
lean_object* v___x_2495_; lean_object* v___x_2496_; 
v___x_2495_ = l_Lean_Parser_ParserState_next(v_s_2470_, v_c_2469_, v_i_2486_);
v___x_2496_ = l_Lean_Parser_binNumberFn(v_pos_2474_, v_includeWhitespace_2468_, v_c_2469_, v___x_2495_);
return v___x_2496_;
}
}
}
else
{
lean_object* v___x_2512_; lean_object* v___x_2513_; 
lean_dec_ref(v_c_2469_);
v___x_2512_ = lean_box(0);
v___x_2513_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2470_, v___x_2512_);
return v___x_2513_;
}
v___jp_2471_:
{
lean_object* v___x_2472_; lean_object* v___x_2473_; 
v___x_2472_ = ((lean_object*)(l_Lean_Parser_numberFnAux___closed__0));
v___x_2473_ = l_Lean_Parser_ParserState_mkError(v_s_2470_, v___x_2472_);
return v___x_2473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_numberFnAux___boxed(lean_object* v_includeWhitespace_2514_, lean_object* v_c_2515_, lean_object* v_s_2516_){
_start:
{
uint8_t v_includeWhitespace_boxed_2517_; lean_object* v_res_2518_; 
v_includeWhitespace_boxed_2517_ = lean_unbox(v_includeWhitespace_2514_);
v_res_2518_ = l_Lean_Parser_numberFnAux(v_includeWhitespace_boxed_2517_, v_c_2515_, v_s_2516_);
return v_res_2518_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_isIdCont(lean_object* v_c_2519_, lean_object* v_s_2520_){
_start:
{
lean_object* v_toInputContext_2521_; lean_object* v_pos_2522_; lean_object* v_inputString_2523_; uint32_t v_curr_2524_; uint32_t v___x_2525_; uint8_t v___x_2526_; 
v_toInputContext_2521_ = lean_ctor_get(v_c_2519_, 0);
v_pos_2522_ = lean_ctor_get(v_s_2520_, 2);
v_inputString_2523_ = lean_ctor_get(v_toInputContext_2521_, 0);
v_curr_2524_ = lean_string_utf8_get(v_inputString_2523_, v_pos_2522_);
v___x_2525_ = 46;
v___x_2526_ = lean_uint32_dec_eq(v_curr_2524_, v___x_2525_);
if (v___x_2526_ == 0)
{
return v___x_2526_;
}
else
{
lean_object* v_i_2527_; uint8_t v___x_2528_; 
v_i_2527_ = lean_string_utf8_next(v_inputString_2523_, v_pos_2522_);
v___x_2528_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2521_, v_i_2527_);
if (v___x_2528_ == 0)
{
uint32_t v_curr_2529_; uint32_t v___x_2541_; uint8_t v___x_2542_; 
v_curr_2529_ = lean_string_utf8_get(v_inputString_2523_, v_i_2527_);
lean_dec(v_i_2527_);
v___x_2541_ = 65;
v___x_2542_ = lean_uint32_dec_le(v___x_2541_, v_curr_2529_);
if (v___x_2542_ == 0)
{
goto v___jp_2536_;
}
else
{
uint32_t v___x_2543_; uint8_t v___x_2544_; 
v___x_2543_ = 90;
v___x_2544_ = lean_uint32_dec_le(v_curr_2529_, v___x_2543_);
if (v___x_2544_ == 0)
{
goto v___jp_2536_;
}
else
{
return v___x_2526_;
}
}
v___jp_2530_:
{
uint32_t v___x_2531_; uint8_t v___x_2532_; 
v___x_2531_ = 95;
v___x_2532_ = lean_uint32_dec_eq(v_curr_2529_, v___x_2531_);
if (v___x_2532_ == 0)
{
uint8_t v___x_2533_; 
v___x_2533_ = l_Lean_isLetterLike(v_curr_2529_);
if (v___x_2533_ == 0)
{
uint32_t v___x_2534_; uint8_t v___x_2535_; 
v___x_2534_ = l_Lean_idBeginEscape;
v___x_2535_ = lean_uint32_dec_eq(v_curr_2529_, v___x_2534_);
return v___x_2535_;
}
else
{
return v___x_2526_;
}
}
else
{
return v___x_2526_;
}
}
v___jp_2536_:
{
uint32_t v___x_2537_; uint8_t v___x_2538_; 
v___x_2537_ = 97;
v___x_2538_ = lean_uint32_dec_le(v___x_2537_, v_curr_2529_);
if (v___x_2538_ == 0)
{
goto v___jp_2530_;
}
else
{
uint32_t v___x_2539_; uint8_t v___x_2540_; 
v___x_2539_ = 122;
v___x_2540_ = lean_uint32_dec_le(v_curr_2529_, v___x_2539_);
if (v___x_2540_ == 0)
{
goto v___jp_2530_;
}
else
{
return v___x_2526_;
}
}
}
}
else
{
uint8_t v___x_2545_; 
lean_dec(v_i_2527_);
v___x_2545_ = 0;
return v___x_2545_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_isIdCont___boxed(lean_object* v_c_2546_, lean_object* v_s_2547_){
_start:
{
uint8_t v_res_2548_; lean_object* v_r_2549_; 
v_res_2548_ = l_Lean_Parser_isIdCont(v_c_2546_, v_s_2547_);
lean_dec_ref(v_s_2547_);
lean_dec_ref(v_c_2546_);
v_r_2549_ = lean_box(v_res_2548_);
return v_r_2549_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isToken(lean_object* v_idStartPos_2550_, lean_object* v_idStopPos_2551_, lean_object* v_tk_2552_){
_start:
{
if (lean_obj_tag(v_tk_2552_) == 0)
{
uint8_t v___x_2553_; 
v___x_2553_ = 0;
return v___x_2553_;
}
else
{
lean_object* v_val_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; uint8_t v___x_2557_; 
v_val_2554_ = lean_ctor_get(v_tk_2552_, 0);
v___x_2555_ = lean_nat_sub(v_idStopPos_2551_, v_idStartPos_2550_);
v___x_2556_ = lean_string_utf8_byte_size(v_val_2554_);
v___x_2557_ = lean_nat_dec_le(v___x_2555_, v___x_2556_);
lean_dec(v___x_2555_);
return v___x_2557_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isToken___boxed(lean_object* v_idStartPos_2558_, lean_object* v_idStopPos_2559_, lean_object* v_tk_2560_){
_start:
{
uint8_t v_res_2561_; lean_object* v_r_2562_; 
v_res_2561_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isToken(v_idStartPos_2558_, v_idStopPos_2559_, v_tk_2560_);
lean_dec(v_tk_2560_);
lean_dec(v_idStopPos_2559_);
lean_dec(v_idStartPos_2558_);
v_r_2562_ = lean_box(v_res_2561_);
return v_r_2562_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0(lean_object* v_a_2563_, lean_object* v_as_2564_, size_t v_i_2565_, size_t v_stop_2566_){
_start:
{
uint8_t v___x_2567_; 
v___x_2567_ = lean_usize_dec_eq(v_i_2565_, v_stop_2566_);
if (v___x_2567_ == 0)
{
lean_object* v___x_2568_; uint8_t v___x_2569_; 
v___x_2568_ = lean_array_uget_borrowed(v_as_2564_, v_i_2565_);
v___x_2569_ = lean_string_dec_eq(v_a_2563_, v___x_2568_);
if (v___x_2569_ == 0)
{
size_t v___x_2570_; size_t v___x_2571_; 
v___x_2570_ = ((size_t)1ULL);
v___x_2571_ = lean_usize_add(v_i_2565_, v___x_2570_);
v_i_2565_ = v___x_2571_;
goto _start;
}
else
{
return v___x_2569_;
}
}
else
{
uint8_t v___x_2573_; 
v___x_2573_ = 0;
return v___x_2573_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0___boxed(lean_object* v_a_2574_, lean_object* v_as_2575_, lean_object* v_i_2576_, lean_object* v_stop_2577_){
_start:
{
size_t v_i_boxed_2578_; size_t v_stop_boxed_2579_; uint8_t v_res_2580_; lean_object* v_r_2581_; 
v_i_boxed_2578_ = lean_unbox_usize(v_i_2576_);
lean_dec(v_i_2576_);
v_stop_boxed_2579_ = lean_unbox_usize(v_stop_2577_);
lean_dec(v_stop_2577_);
v_res_2580_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0(v_a_2574_, v_as_2575_, v_i_boxed_2578_, v_stop_boxed_2579_);
lean_dec_ref(v_as_2575_);
lean_dec_ref(v_a_2574_);
v_r_2581_ = lean_box(v_res_2580_);
return v_r_2581_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(lean_object* v_as_2582_, lean_object* v_a_2583_){
_start:
{
lean_object* v___x_2584_; lean_object* v___x_2585_; uint8_t v___x_2586_; 
v___x_2584_ = lean_unsigned_to_nat(0u);
v___x_2585_ = lean_array_get_size(v_as_2582_);
v___x_2586_ = lean_nat_dec_lt(v___x_2584_, v___x_2585_);
if (v___x_2586_ == 0)
{
return v___x_2586_;
}
else
{
size_t v___x_2587_; size_t v___x_2588_; uint8_t v___x_2589_; 
v___x_2587_ = ((size_t)0ULL);
v___x_2588_ = lean_usize_of_nat(v___x_2585_);
v___x_2589_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0_spec__0(v_a_2583_, v_as_2582_, v___x_2587_, v___x_2588_);
return v___x_2589_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0___boxed(lean_object* v_as_2590_, lean_object* v_a_2591_){
_start:
{
uint8_t v_res_2592_; lean_object* v_r_2593_; 
v_res_2592_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_as_2590_, v_a_2591_);
lean_dec_ref(v_a_2591_);
lean_dec_ref(v_as_2590_);
v_r_2593_ = lean_box(v_res_2592_);
return v_r_2593_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkTokenAndFixPos(lean_object* v_startPos_2596_, lean_object* v_tk_2597_, lean_object* v_c_2598_, lean_object* v_s_2599_){
_start:
{
if (lean_obj_tag(v_tk_2597_) == 0)
{
lean_object* v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; 
lean_dec_ref(v_c_2598_);
v___x_2600_ = ((lean_object*)(l_Lean_Parser_mkTokenAndFixPos___closed__0));
v___x_2601_ = lean_box(0);
v___x_2602_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_2599_, v___x_2600_, v_startPos_2596_, v___x_2601_);
return v___x_2602_;
}
else
{
lean_object* v_toCacheableParserContext_2603_; lean_object* v_val_2604_; lean_object* v_toInputContext_2605_; lean_object* v_forbiddenTks_2606_; uint8_t v___x_2607_; 
v_toCacheableParserContext_2603_ = lean_ctor_get(v_c_2598_, 2);
v_val_2604_ = lean_ctor_get(v_tk_2597_, 0);
v_toInputContext_2605_ = lean_ctor_get(v_c_2598_, 0);
lean_inc_ref(v_toInputContext_2605_);
v_forbiddenTks_2606_ = lean_ctor_get(v_toCacheableParserContext_2603_, 3);
v___x_2607_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_forbiddenTks_2606_, v_val_2604_);
if (v___x_2607_ == 0)
{
lean_object* v_leading_2608_; lean_object* v___x_2609_; lean_object* v_stopPos_2610_; lean_object* v_s_2611_; lean_object* v_s_2612_; lean_object* v___y_2614_; lean_object* v_pos_2618_; lean_object* v_inputString_2619_; lean_object* v_endPos_2620_; uint8_t v___x_2621_; 
lean_inc(v_startPos_2596_);
v_leading_2608_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_2598_, v_startPos_2596_);
v___x_2609_ = lean_string_utf8_byte_size(v_val_2604_);
v_stopPos_2610_ = lean_nat_add(v_startPos_2596_, v___x_2609_);
lean_inc(v_stopPos_2610_);
v_s_2611_ = l_Lean_Parser_ParserState_setPos(v_s_2599_, v_stopPos_2610_);
v_s_2612_ = l_Lean_Parser_whitespace(v_c_2598_, v_s_2611_);
v_pos_2618_ = lean_ctor_get(v_s_2612_, 2);
v_inputString_2619_ = lean_ctor_get(v_toInputContext_2605_, 0);
lean_inc_ref(v_inputString_2619_);
v_endPos_2620_ = lean_ctor_get(v_toInputContext_2605_, 3);
lean_inc(v_endPos_2620_);
lean_dec_ref(v_toInputContext_2605_);
v___x_2621_ = lean_nat_dec_le(v_pos_2618_, v_endPos_2620_);
if (v___x_2621_ == 0)
{
lean_object* v___x_2622_; 
lean_inc(v_stopPos_2610_);
v___x_2622_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2622_, 0, v_inputString_2619_);
lean_ctor_set(v___x_2622_, 1, v_stopPos_2610_);
lean_ctor_set(v___x_2622_, 2, v_endPos_2620_);
v___y_2614_ = v___x_2622_;
goto v___jp_2613_;
}
else
{
lean_object* v___x_2623_; 
lean_dec(v_endPos_2620_);
lean_inc(v_pos_2618_);
lean_inc(v_stopPos_2610_);
v___x_2623_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2623_, 0, v_inputString_2619_);
lean_ctor_set(v___x_2623_, 1, v_stopPos_2610_);
lean_ctor_set(v___x_2623_, 2, v_pos_2618_);
v___y_2614_ = v___x_2623_;
goto v___jp_2613_;
}
v___jp_2613_:
{
lean_object* v___x_2615_; lean_object* v_atom_2616_; lean_object* v___x_2617_; 
v___x_2615_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2615_, 0, v_leading_2608_);
lean_ctor_set(v___x_2615_, 1, v_startPos_2596_);
lean_ctor_set(v___x_2615_, 2, v___y_2614_);
lean_ctor_set(v___x_2615_, 3, v_stopPos_2610_);
lean_inc(v_val_2604_);
v_atom_2616_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_atom_2616_, 0, v___x_2615_);
lean_ctor_set(v_atom_2616_, 1, v_val_2604_);
v___x_2617_ = l_Lean_Parser_ParserState_pushSyntax(v_s_2612_, v_atom_2616_);
return v___x_2617_;
}
}
else
{
lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; 
lean_dec_ref(v_toInputContext_2605_);
lean_dec_ref(v_c_2598_);
v___x_2624_ = ((lean_object*)(l_Lean_Parser_mkTokenAndFixPos___closed__1));
v___x_2625_ = lean_box(0);
v___x_2626_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_2599_, v___x_2624_, v_startPos_2596_, v___x_2625_);
return v___x_2626_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkTokenAndFixPos___boxed(lean_object* v_startPos_2627_, lean_object* v_tk_2628_, lean_object* v_c_2629_, lean_object* v_s_2630_){
_start:
{
lean_object* v_res_2631_; 
v_res_2631_ = l_Lean_Parser_mkTokenAndFixPos(v_startPos_2627_, v_tk_2628_, v_c_2629_, v_s_2630_);
lean_dec(v_tk_2628_);
return v_res_2631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkIdResult(lean_object* v_startPos_2632_, lean_object* v_tk_2633_, lean_object* v_val_2634_, uint8_t v_includeWhitespace_2635_, lean_object* v_c_2636_, lean_object* v_s_2637_){
_start:
{
lean_object* v_pos_2638_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; uint8_t v___x_2648_; 
v_pos_2638_ = lean_ctor_get(v_s_2637_, 2);
v___x_2648_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isToken(v_startPos_2632_, v_pos_2638_, v_tk_2633_);
if (v___x_2648_ == 0)
{
lean_object* v_toInputContext_2649_; lean_object* v_inputString_2650_; lean_object* v_endPos_2651_; lean_object* v___y_2653_; lean_object* v___y_2654_; lean_object* v_pos_2655_; lean_object* v___y_2661_; uint8_t v___x_2664_; 
lean_inc(v_pos_2638_);
v_toInputContext_2649_ = lean_ctor_get(v_c_2636_, 0);
v_inputString_2650_ = lean_ctor_get(v_toInputContext_2649_, 0);
lean_inc_ref(v_inputString_2650_);
v_endPos_2651_ = lean_ctor_get(v_toInputContext_2649_, 3);
lean_inc(v_endPos_2651_);
v___x_2664_ = lean_nat_dec_le(v_pos_2638_, v_endPos_2651_);
if (v___x_2664_ == 0)
{
lean_object* v___x_2665_; 
lean_inc(v_endPos_2651_);
lean_inc(v_startPos_2632_);
lean_inc_ref(v_inputString_2650_);
v___x_2665_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2665_, 0, v_inputString_2650_);
lean_ctor_set(v___x_2665_, 1, v_startPos_2632_);
lean_ctor_set(v___x_2665_, 2, v_endPos_2651_);
v___y_2661_ = v___x_2665_;
goto v___jp_2660_;
}
else
{
lean_object* v___x_2666_; 
lean_inc(v_pos_2638_);
lean_inc(v_startPos_2632_);
lean_inc_ref(v_inputString_2650_);
v___x_2666_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2666_, 0, v_inputString_2650_);
lean_ctor_set(v___x_2666_, 1, v_startPos_2632_);
lean_ctor_set(v___x_2666_, 2, v_pos_2638_);
v___y_2661_ = v___x_2666_;
goto v___jp_2660_;
}
v___jp_2652_:
{
lean_object* v_leading_2656_; uint8_t v___x_2657_; 
lean_inc(v_startPos_2632_);
v_leading_2656_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_2636_, v_startPos_2632_);
lean_dec_ref(v_c_2636_);
v___x_2657_ = lean_nat_dec_le(v_pos_2655_, v_endPos_2651_);
if (v___x_2657_ == 0)
{
lean_object* v___x_2658_; 
lean_dec(v_pos_2655_);
lean_inc(v_pos_2638_);
v___x_2658_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2658_, 0, v_inputString_2650_);
lean_ctor_set(v___x_2658_, 1, v_pos_2638_);
lean_ctor_set(v___x_2658_, 2, v_endPos_2651_);
v___y_2640_ = v_leading_2656_;
v___y_2641_ = v___y_2654_;
v___y_2642_ = v___y_2653_;
v___y_2643_ = v___x_2658_;
goto v___jp_2639_;
}
else
{
lean_object* v___x_2659_; 
lean_dec(v_endPos_2651_);
lean_inc(v_pos_2638_);
v___x_2659_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2659_, 0, v_inputString_2650_);
lean_ctor_set(v___x_2659_, 1, v_pos_2638_);
lean_ctor_set(v___x_2659_, 2, v_pos_2655_);
v___y_2640_ = v_leading_2656_;
v___y_2641_ = v___y_2654_;
v___y_2642_ = v___y_2653_;
v___y_2643_ = v___x_2659_;
goto v___jp_2639_;
}
}
v___jp_2660_:
{
if (v_includeWhitespace_2635_ == 0)
{
lean_inc(v_pos_2638_);
v___y_2653_ = v___y_2661_;
v___y_2654_ = v_s_2637_;
v_pos_2655_ = v_pos_2638_;
goto v___jp_2652_;
}
else
{
lean_object* v___x_2662_; lean_object* v_pos_2663_; 
lean_inc_ref(v_c_2636_);
v___x_2662_ = l_Lean_Parser_whitespace(v_c_2636_, v_s_2637_);
v_pos_2663_ = lean_ctor_get(v___x_2662_, 2);
lean_inc(v_pos_2663_);
v___y_2653_ = v___y_2661_;
v___y_2654_ = v___x_2662_;
v_pos_2655_ = v_pos_2663_;
goto v___jp_2652_;
}
}
}
else
{
lean_object* v___x_2667_; 
lean_dec(v_val_2634_);
v___x_2667_ = l_Lean_Parser_mkTokenAndFixPos(v_startPos_2632_, v_tk_2633_, v_c_2636_, v_s_2637_);
return v___x_2667_;
}
v___jp_2639_:
{
lean_object* v_info_2644_; lean_object* v___x_2645_; lean_object* v_atom_2646_; lean_object* v___x_2647_; 
v_info_2644_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_2644_, 0, v___y_2640_);
lean_ctor_set(v_info_2644_, 1, v_startPos_2632_);
lean_ctor_set(v_info_2644_, 2, v___y_2643_);
lean_ctor_set(v_info_2644_, 3, v_pos_2638_);
v___x_2645_ = lean_box(0);
v_atom_2646_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_atom_2646_, 0, v_info_2644_);
lean_ctor_set(v_atom_2646_, 1, v___y_2642_);
lean_ctor_set(v_atom_2646_, 2, v_val_2634_);
lean_ctor_set(v_atom_2646_, 3, v___x_2645_);
v___x_2647_ = l_Lean_Parser_ParserState_pushSyntax(v___y_2641_, v_atom_2646_);
return v___x_2647_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkIdResult___boxed(lean_object* v_startPos_2668_, lean_object* v_tk_2669_, lean_object* v_val_2670_, lean_object* v_includeWhitespace_2671_, lean_object* v_c_2672_, lean_object* v_s_2673_){
_start:
{
uint8_t v_includeWhitespace_boxed_2674_; lean_object* v_res_2675_; 
v_includeWhitespace_boxed_2674_ = lean_unbox(v_includeWhitespace_2671_);
v_res_2675_ = l_Lean_Parser_mkIdResult(v_startPos_2668_, v_tk_2669_, v_val_2670_, v_includeWhitespace_boxed_2674_, v_c_2672_, v_s_2673_);
lean_dec(v_tk_2669_);
return v_res_2675_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0(uint32_t v___y_2676_){
_start:
{
uint32_t v___x_2698_; uint8_t v___x_2699_; 
v___x_2698_ = 65;
v___x_2699_ = lean_uint32_dec_le(v___x_2698_, v___y_2676_);
if (v___x_2699_ == 0)
{
goto v___jp_2693_;
}
else
{
uint32_t v___x_2700_; uint8_t v___x_2701_; 
v___x_2700_ = 90;
v___x_2701_ = lean_uint32_dec_le(v___y_2676_, v___x_2700_);
if (v___x_2701_ == 0)
{
goto v___jp_2693_;
}
else
{
return v___x_2701_;
}
}
v___jp_2677_:
{
uint32_t v___x_2678_; uint8_t v___x_2679_; 
v___x_2678_ = 95;
v___x_2679_ = lean_uint32_dec_eq(v___y_2676_, v___x_2678_);
if (v___x_2679_ == 0)
{
uint32_t v___x_2680_; uint8_t v___x_2681_; 
v___x_2680_ = 39;
v___x_2681_ = lean_uint32_dec_eq(v___y_2676_, v___x_2680_);
if (v___x_2681_ == 0)
{
uint32_t v___x_2682_; uint8_t v___x_2683_; 
v___x_2682_ = 33;
v___x_2683_ = lean_uint32_dec_eq(v___y_2676_, v___x_2682_);
if (v___x_2683_ == 0)
{
uint32_t v___x_2684_; uint8_t v___x_2685_; 
v___x_2684_ = 63;
v___x_2685_ = lean_uint32_dec_eq(v___y_2676_, v___x_2684_);
if (v___x_2685_ == 0)
{
uint8_t v___x_2686_; 
v___x_2686_ = l_Lean_isLetterLike(v___y_2676_);
if (v___x_2686_ == 0)
{
uint8_t v___x_2687_; 
v___x_2687_ = l_Lean_isSubScriptAlnum(v___y_2676_);
return v___x_2687_;
}
else
{
return v___x_2686_;
}
}
else
{
return v___x_2685_;
}
}
else
{
return v___x_2683_;
}
}
else
{
return v___x_2681_;
}
}
else
{
return v___x_2679_;
}
}
v___jp_2688_:
{
uint32_t v___x_2689_; uint8_t v___x_2690_; 
v___x_2689_ = 48;
v___x_2690_ = lean_uint32_dec_le(v___x_2689_, v___y_2676_);
if (v___x_2690_ == 0)
{
goto v___jp_2677_;
}
else
{
uint32_t v___x_2691_; uint8_t v___x_2692_; 
v___x_2691_ = 57;
v___x_2692_ = lean_uint32_dec_le(v___y_2676_, v___x_2691_);
if (v___x_2692_ == 0)
{
goto v___jp_2677_;
}
else
{
return v___x_2692_;
}
}
}
v___jp_2693_:
{
uint32_t v___x_2694_; uint8_t v___x_2695_; 
v___x_2694_ = 97;
v___x_2695_ = lean_uint32_dec_le(v___x_2694_, v___y_2676_);
if (v___x_2695_ == 0)
{
goto v___jp_2688_;
}
else
{
uint32_t v___x_2696_; uint8_t v___x_2697_; 
v___x_2696_ = 122;
v___x_2697_ = lean_uint32_dec_le(v___y_2676_, v___x_2696_);
if (v___x_2697_ == 0)
{
goto v___jp_2688_;
}
else
{
return v___x_2697_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0___boxed(lean_object* v___y_2702_){
_start:
{
uint32_t v___y_274__boxed_2703_; uint8_t v_res_2704_; lean_object* v_r_2705_; 
v___y_274__boxed_2703_ = lean_unbox_uint32(v___y_2702_);
lean_dec(v___y_2702_);
v_res_2704_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__0(v___y_274__boxed_2703_);
v_r_2705_ = lean_box(v_res_2704_);
return v_r_2705_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1(uint32_t v___y_2706_){
_start:
{
uint32_t v___x_2707_; uint8_t v___x_2708_; 
v___x_2707_ = l_Lean_idEndEscape;
v___x_2708_ = lean_uint32_dec_eq(v___y_2706_, v___x_2707_);
return v___x_2708_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1___boxed(lean_object* v___y_2709_){
_start:
{
uint32_t v___y_327__boxed_2710_; uint8_t v_res_2711_; lean_object* v_r_2712_; 
v___y_327__boxed_2710_ = lean_unbox_uint32(v___y_2709_);
lean_dec(v___y_2709_);
v_res_2711_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___lam__1(v___y_327__boxed_2710_);
v_r_2712_ = lean_box(v_res_2711_);
return v_r_2712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(lean_object* v_startPos_2716_, lean_object* v_tk_2717_, uint8_t v_includeWhitespace_2718_, lean_object* v_r_2719_, lean_object* v_c_2720_, lean_object* v_s_2721_){
_start:
{
lean_object* v_pos_2722_; lean_object* v_toInputContext_2723_; uint8_t v___x_2724_; 
v_pos_2722_ = lean_ctor_get(v_s_2721_, 2);
v_toInputContext_2723_ = lean_ctor_get(v_c_2720_, 0);
v___x_2724_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2723_, v_pos_2722_);
if (v___x_2724_ == 0)
{
lean_object* v_inputString_2725_; uint32_t v_curr_2726_; uint32_t v___x_2727_; uint8_t v___x_2728_; 
v_inputString_2725_ = lean_ctor_get(v_toInputContext_2723_, 0);
v_curr_2726_ = lean_string_utf8_get_fast(v_inputString_2725_, v_pos_2722_);
v___x_2727_ = l_Lean_idBeginEscape;
v___x_2728_ = lean_uint32_dec_eq(v_curr_2726_, v___x_2727_);
if (v___x_2728_ == 0)
{
lean_object* v___f_2729_; uint32_t v___x_2750_; uint8_t v___x_2751_; 
v___f_2729_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__0));
v___x_2750_ = 65;
v___x_2751_ = lean_uint32_dec_le(v___x_2750_, v_curr_2726_);
if (v___x_2751_ == 0)
{
goto v___jp_2745_;
}
else
{
uint32_t v___x_2752_; uint8_t v___x_2753_; 
v___x_2752_ = 90;
v___x_2753_ = lean_uint32_dec_le(v_curr_2726_, v___x_2752_);
if (v___x_2753_ == 0)
{
goto v___jp_2745_;
}
else
{
lean_inc(v_pos_2722_);
goto v___jp_2730_;
}
}
v___jp_2730_:
{
lean_object* v___x_2731_; lean_object* v_s_2732_; lean_object* v_pos_2733_; lean_object* v___x_2734_; lean_object* v_r_2735_; uint8_t v___x_2736_; 
v___x_2731_ = l_Lean_Parser_ParserState_next(v_s_2721_, v_c_2720_, v_pos_2722_);
v_s_2732_ = l_Lean_Parser_takeWhileFn(v___f_2729_, v_c_2720_, v___x_2731_);
v_pos_2733_ = lean_ctor_get(v_s_2732_, 2);
v___x_2734_ = lean_string_utf8_extract(v_inputString_2725_, v_pos_2722_, v_pos_2733_);
lean_dec(v_pos_2722_);
v_r_2735_ = l_Lean_Name_str___override(v_r_2719_, v___x_2734_);
v___x_2736_ = l_Lean_Parser_isIdCont(v_c_2720_, v_s_2732_);
if (v___x_2736_ == 0)
{
lean_object* v___x_2737_; 
v___x_2737_ = l_Lean_Parser_mkIdResult(v_startPos_2716_, v_tk_2717_, v_r_2735_, v_includeWhitespace_2718_, v_c_2720_, v_s_2732_);
return v___x_2737_;
}
else
{
lean_object* v_s_2738_; 
lean_inc(v_pos_2733_);
v_s_2738_ = l_Lean_Parser_ParserState_next(v_s_2732_, v_c_2720_, v_pos_2733_);
lean_dec(v_pos_2733_);
v_r_2719_ = v_r_2735_;
v_s_2721_ = v_s_2738_;
goto _start;
}
}
v___jp_2740_:
{
uint32_t v___x_2741_; uint8_t v___x_2742_; 
v___x_2741_ = 95;
v___x_2742_ = lean_uint32_dec_eq(v_curr_2726_, v___x_2741_);
if (v___x_2742_ == 0)
{
uint8_t v___x_2743_; 
v___x_2743_ = l_Lean_isLetterLike(v_curr_2726_);
if (v___x_2743_ == 0)
{
lean_object* v___x_2744_; 
lean_dec(v_r_2719_);
v___x_2744_ = l_Lean_Parser_mkTokenAndFixPos(v_startPos_2716_, v_tk_2717_, v_c_2720_, v_s_2721_);
return v___x_2744_;
}
else
{
lean_inc(v_pos_2722_);
goto v___jp_2730_;
}
}
else
{
lean_inc(v_pos_2722_);
goto v___jp_2730_;
}
}
v___jp_2745_:
{
uint32_t v___x_2746_; uint8_t v___x_2747_; 
v___x_2746_ = 97;
v___x_2747_ = lean_uint32_dec_le(v___x_2746_, v_curr_2726_);
if (v___x_2747_ == 0)
{
goto v___jp_2740_;
}
else
{
uint32_t v___x_2748_; uint8_t v___x_2749_; 
v___x_2748_ = 122;
v___x_2749_ = lean_uint32_dec_le(v_curr_2726_, v___x_2748_);
if (v___x_2749_ == 0)
{
goto v___jp_2740_;
}
else
{
lean_inc(v_pos_2722_);
goto v___jp_2730_;
}
}
}
}
else
{
lean_object* v___f_2754_; lean_object* v_startPart_2755_; lean_object* v___x_2756_; lean_object* v_s_2757_; lean_object* v_pos_2758_; uint8_t v___x_2759_; 
v___f_2754_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__1));
v_startPart_2755_ = lean_string_utf8_next_fast(v_inputString_2725_, v_pos_2722_);
v___x_2756_ = l_Lean_Parser_ParserState_setPos(v_s_2721_, v_startPart_2755_);
v_s_2757_ = l_Lean_Parser_takeUntilFn(v___f_2754_, v_c_2720_, v___x_2756_);
v_pos_2758_ = lean_ctor_get(v_s_2757_, 2);
v___x_2759_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2723_, v_pos_2758_);
if (v___x_2759_ == 0)
{
lean_object* v_s_2760_; lean_object* v___x_2761_; lean_object* v_r_2762_; uint8_t v___x_2763_; 
lean_inc(v_pos_2758_);
v_s_2760_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_2757_, v_c_2720_, v_pos_2758_);
v___x_2761_ = lean_string_utf8_extract(v_inputString_2725_, v_startPart_2755_, v_pos_2758_);
lean_dec(v_pos_2758_);
v_r_2762_ = l_Lean_Name_str___override(v_r_2719_, v___x_2761_);
v___x_2763_ = l_Lean_Parser_isIdCont(v_c_2720_, v_s_2760_);
if (v___x_2763_ == 0)
{
lean_object* v___x_2764_; 
v___x_2764_ = l_Lean_Parser_mkIdResult(v_startPos_2716_, v_tk_2717_, v_r_2762_, v_includeWhitespace_2718_, v_c_2720_, v_s_2760_);
return v___x_2764_;
}
else
{
lean_object* v_pos_2765_; lean_object* v_s_2766_; 
v_pos_2765_ = lean_ctor_get(v_s_2760_, 2);
lean_inc(v_pos_2765_);
v_s_2766_ = l_Lean_Parser_ParserState_next(v_s_2760_, v_c_2720_, v_pos_2765_);
lean_dec(v_pos_2765_);
v_r_2719_ = v_r_2762_;
v_s_2721_ = v_s_2766_;
goto _start;
}
}
else
{
lean_object* v___x_2768_; lean_object* v___x_2769_; 
lean_dec_ref(v_c_2720_);
lean_dec(v_r_2719_);
lean_dec(v_startPos_2716_);
v___x_2768_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___closed__2));
v___x_2769_ = l_Lean_Parser_ParserState_mkUnexpectedErrorAt(v_s_2757_, v___x_2768_, v_startPart_2755_);
return v___x_2769_;
}
}
}
else
{
lean_object* v___x_2770_; lean_object* v___x_2771_; 
lean_dec_ref(v_c_2720_);
lean_dec(v_r_2719_);
lean_dec(v_startPos_2716_);
v___x_2770_ = lean_box(0);
v___x_2771_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2721_, v___x_2770_);
return v___x_2771_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse___boxed(lean_object* v_startPos_2772_, lean_object* v_tk_2773_, lean_object* v_includeWhitespace_2774_, lean_object* v_r_2775_, lean_object* v_c_2776_, lean_object* v_s_2777_){
_start:
{
uint8_t v_includeWhitespace_boxed_2778_; lean_object* v_res_2779_; 
v_includeWhitespace_boxed_2778_ = lean_unbox(v_includeWhitespace_2774_);
v_res_2779_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_startPos_2772_, v_tk_2773_, v_includeWhitespace_boxed_2778_, v_r_2775_, v_c_2776_, v_s_2777_);
lean_dec(v_tk_2773_);
return v_res_2779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identFnAux(lean_object* v_startPos_2780_, lean_object* v_tk_2781_, lean_object* v_r_2782_, uint8_t v_includeWhitespace_2783_, lean_object* v_c_2784_, lean_object* v_s_2785_){
_start:
{
lean_object* v___x_2786_; 
v___x_2786_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_startPos_2780_, v_tk_2781_, v_includeWhitespace_2783_, v_r_2782_, v_c_2784_, v_s_2785_);
return v___x_2786_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identFnAux___boxed(lean_object* v_startPos_2787_, lean_object* v_tk_2788_, lean_object* v_r_2789_, lean_object* v_includeWhitespace_2790_, lean_object* v_c_2791_, lean_object* v_s_2792_){
_start:
{
uint8_t v_includeWhitespace_boxed_2793_; lean_object* v_res_2794_; 
v_includeWhitespace_boxed_2793_ = lean_unbox(v_includeWhitespace_2790_);
v_res_2794_ = l_Lean_Parser_identFnAux(v_startPos_2787_, v_tk_2788_, v_r_2789_, v_includeWhitespace_boxed_2793_, v_c_2791_, v_s_2792_);
lean_dec(v_tk_2788_);
return v_res_2794_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape(uint32_t v_c_2795_){
_start:
{
uint32_t v___x_2807_; uint8_t v___x_2808_; 
v___x_2807_ = 65;
v___x_2808_ = lean_uint32_dec_le(v___x_2807_, v_c_2795_);
if (v___x_2808_ == 0)
{
goto v___jp_2802_;
}
else
{
uint32_t v___x_2809_; uint8_t v___x_2810_; 
v___x_2809_ = 90;
v___x_2810_ = lean_uint32_dec_le(v_c_2795_, v___x_2809_);
if (v___x_2810_ == 0)
{
goto v___jp_2802_;
}
else
{
return v___x_2810_;
}
}
v___jp_2796_:
{
uint32_t v___x_2797_; uint8_t v___x_2798_; 
v___x_2797_ = 95;
v___x_2798_ = lean_uint32_dec_eq(v_c_2795_, v___x_2797_);
if (v___x_2798_ == 0)
{
uint8_t v___x_2799_; 
v___x_2799_ = l_Lean_isLetterLike(v_c_2795_);
if (v___x_2799_ == 0)
{
uint32_t v___x_2800_; uint8_t v___x_2801_; 
v___x_2800_ = l_Lean_idBeginEscape;
v___x_2801_ = lean_uint32_dec_eq(v_c_2795_, v___x_2800_);
return v___x_2801_;
}
else
{
return v___x_2799_;
}
}
else
{
return v___x_2798_;
}
}
v___jp_2802_:
{
uint32_t v___x_2803_; uint8_t v___x_2804_; 
v___x_2803_ = 97;
v___x_2804_ = lean_uint32_dec_le(v___x_2803_, v_c_2795_);
if (v___x_2804_ == 0)
{
goto v___jp_2796_;
}
else
{
uint32_t v___x_2805_; uint8_t v___x_2806_; 
v___x_2805_ = 122;
v___x_2806_ = lean_uint32_dec_le(v_c_2795_, v___x_2805_);
if (v___x_2806_ == 0)
{
goto v___jp_2796_;
}
else
{
return v___x_2806_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape___boxed(lean_object* v_c_2811_){
_start:
{
uint32_t v_c_boxed_2812_; uint8_t v_res_2813_; lean_object* v_r_2814_; 
v_c_boxed_2812_ = lean_unbox_uint32(v_c_2811_);
lean_dec(v_c_2811_);
v_res_2813_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape(v_c_boxed_2812_);
v_r_2814_ = lean_box(v_res_2813_);
return v_r_2814_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux(lean_object* v_startPos_2816_, lean_object* v_c_2817_, lean_object* v_s_2818_){
_start:
{
lean_object* v___x_2819_; lean_object* v___x_2820_; uint8_t v___x_2821_; lean_object* v___x_2822_; lean_object* v_s_2823_; lean_object* v_stxStack_2824_; lean_object* v_errorMsg_2825_; uint8_t v___x_2826_; 
v___x_2819_ = lean_box(0);
v___x_2820_ = lean_box(0);
v___x_2821_ = 1;
v___x_2822_ = l_Lean_Parser_ParserState_next(v_s_2818_, v_c_2817_, v_startPos_2816_);
v_s_2823_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_startPos_2816_, v___x_2819_, v___x_2821_, v___x_2820_, v_c_2817_, v___x_2822_);
v_stxStack_2824_ = lean_ctor_get(v_s_2823_, 0);
v_errorMsg_2825_ = lean_ctor_get(v_s_2823_, 4);
v___x_2826_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_2825_, v___x_2819_);
if (v___x_2826_ == 0)
{
return v_s_2823_;
}
else
{
lean_object* v_stx_2827_; 
v_stx_2827_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2824_);
if (lean_obj_tag(v_stx_2827_) == 3)
{
lean_object* v_rawVal_2828_; lean_object* v_info_2829_; lean_object* v_str_2830_; lean_object* v_startPos_2831_; lean_object* v_stopPos_2832_; lean_object* v_s_2833_; lean_object* v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; 
v_rawVal_2828_ = lean_ctor_get(v_stx_2827_, 1);
lean_inc_ref(v_rawVal_2828_);
v_info_2829_ = lean_ctor_get(v_stx_2827_, 0);
lean_inc(v_info_2829_);
lean_dec_ref_known(v_stx_2827_, 4);
v_str_2830_ = lean_ctor_get(v_rawVal_2828_, 0);
lean_inc_ref(v_str_2830_);
v_startPos_2831_ = lean_ctor_get(v_rawVal_2828_, 1);
lean_inc(v_startPos_2831_);
v_stopPos_2832_ = lean_ctor_get(v_rawVal_2828_, 2);
lean_inc(v_stopPos_2832_);
lean_dec_ref(v_rawVal_2828_);
v_s_2833_ = l_Lean_Parser_ParserState_popSyntax(v_s_2823_);
v___x_2834_ = lean_string_utf8_extract(v_str_2830_, v_startPos_2831_, v_stopPos_2832_);
lean_dec(v_stopPos_2832_);
lean_dec(v_startPos_2831_);
lean_dec_ref(v_str_2830_);
v___x_2835_ = l_Lean_Syntax_mkNameLit(v___x_2834_, v_info_2829_);
v___x_2836_ = l_Lean_Parser_ParserState_pushSyntax(v_s_2833_, v___x_2835_);
return v___x_2836_;
}
else
{
lean_object* v___x_2837_; lean_object* v___x_2838_; 
lean_dec(v_stx_2827_);
v___x_2837_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux___closed__0));
v___x_2838_ = l_Lean_Parser_ParserState_mkError(v_s_2823_, v___x_2837_);
return v___x_2838_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_tokenFnAux(lean_object* v_c_2839_, lean_object* v_s_2840_){
_start:
{
lean_object* v_toInputContext_2841_; lean_object* v_pos_2842_; lean_object* v_tokens_2843_; lean_object* v_inputString_2844_; lean_object* v_endPos_2845_; uint32_t v_curr_2846_; uint32_t v___x_2847_; uint8_t v___x_2848_; uint8_t v___x_2849_; 
v_toInputContext_2841_ = lean_ctor_get(v_c_2839_, 0);
v_pos_2842_ = lean_ctor_get(v_s_2840_, 2);
v_tokens_2843_ = lean_ctor_get(v_c_2839_, 3);
v_inputString_2844_ = lean_ctor_get(v_toInputContext_2841_, 0);
v_endPos_2845_ = lean_ctor_get(v_toInputContext_2841_, 3);
v_curr_2846_ = lean_string_utf8_get(v_inputString_2844_, v_pos_2842_);
v___x_2847_ = 34;
v___x_2848_ = lean_uint32_dec_eq(v_curr_2846_, v___x_2847_);
v___x_2849_ = 1;
if (v___x_2848_ == 0)
{
uint32_t v___x_2882_; uint8_t v___x_2883_; 
v___x_2882_ = 39;
v___x_2883_ = lean_uint32_dec_eq(v_curr_2846_, v___x_2882_);
if (v___x_2883_ == 0)
{
goto v___jp_2876_;
}
else
{
lean_object* v___x_2884_; uint32_t v___x_2885_; uint8_t v___x_2886_; 
v___x_2884_ = lean_string_utf8_next(v_inputString_2844_, v_pos_2842_);
v___x_2885_ = lean_string_utf8_get(v_inputString_2844_, v___x_2884_);
lean_dec(v___x_2884_);
v___x_2886_ = lean_uint32_dec_eq(v___x_2885_, v___x_2882_);
if (v___x_2886_ == 0)
{
lean_object* v___x_2887_; lean_object* v___x_2888_; 
lean_inc(v_pos_2842_);
v___x_2887_ = l_Lean_Parser_ParserState_next(v_s_2840_, v_c_2839_, v_pos_2842_);
v___x_2888_ = l_Lean_Parser_charLitFnAux(v_pos_2842_, v_c_2839_, v___x_2887_);
return v___x_2888_;
}
else
{
goto v___jp_2876_;
}
}
}
else
{
lean_object* v___x_2889_; lean_object* v___x_2890_; 
lean_inc(v_pos_2842_);
v___x_2889_ = l_Lean_Parser_ParserState_next(v_s_2840_, v_c_2839_, v_pos_2842_);
v___x_2890_ = l_Lean_Parser_strLitFnAux(v_pos_2842_, v___x_2849_, v_c_2839_, v___x_2889_);
return v___x_2890_;
}
v___jp_2850_:
{
lean_object* v_tk_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; 
lean_inc(v_pos_2842_);
v_tk_2851_ = l_Lean_Data_Trie_matchPrefix___redArg(v_inputString_2844_, v_tokens_2843_, v_pos_2842_, v_endPos_2845_);
v___x_2852_ = lean_box(0);
v___x_2853_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_pos_2842_, v_tk_2851_, v___x_2849_, v___x_2852_, v_c_2839_, v_s_2840_);
lean_dec(v_tk_2851_);
return v___x_2853_;
}
v___jp_2854_:
{
uint32_t v___x_2855_; uint8_t v___x_2856_; 
v___x_2855_ = 98;
v___x_2856_ = lean_uint32_dec_eq(v_curr_2846_, v___x_2855_);
if (v___x_2856_ == 0)
{
goto v___jp_2850_;
}
else
{
lean_object* v___x_2857_; uint32_t v___x_2858_; uint8_t v___x_2859_; 
v___x_2857_ = lean_string_utf8_next(v_inputString_2844_, v_pos_2842_);
v___x_2858_ = lean_string_utf8_get(v_inputString_2844_, v___x_2857_);
v___x_2859_ = lean_uint32_dec_eq(v___x_2858_, v___x_2847_);
if (v___x_2859_ == 0)
{
lean_dec(v___x_2857_);
goto v___jp_2850_;
}
else
{
lean_object* v___x_2860_; lean_object* v___x_2861_; 
v___x_2860_ = l_Lean_Parser_ParserState_next(v_s_2840_, v_c_2839_, v___x_2857_);
lean_dec(v___x_2857_);
v___x_2861_ = l_Lean_Parser_byteStrLitFnAux(v_pos_2842_, v_c_2839_, v___x_2860_);
return v___x_2861_;
}
}
}
v___jp_2862_:
{
uint32_t v___x_2863_; uint8_t v___x_2864_; 
v___x_2863_ = 114;
v___x_2864_ = lean_uint32_dec_eq(v_curr_2846_, v___x_2863_);
if (v___x_2864_ == 0)
{
goto v___jp_2854_;
}
else
{
lean_object* v___x_2865_; uint8_t v___x_2866_; 
v___x_2865_ = lean_string_utf8_next(v_inputString_2844_, v_pos_2842_);
v___x_2866_ = l_Lean_Parser_isRawStrLitStart(v_c_2839_, v___x_2865_);
if (v___x_2866_ == 0)
{
goto v___jp_2854_;
}
else
{
lean_object* v___x_2867_; lean_object* v___x_2868_; 
v___x_2867_ = l_Lean_Parser_ParserState_next(v_s_2840_, v_c_2839_, v_pos_2842_);
v___x_2868_ = l_Lean_Parser_rawStrLitFnAux(v_pos_2842_, v_c_2839_, v___x_2867_);
return v___x_2868_;
}
}
}
v___jp_2869_:
{
uint32_t v___x_2870_; uint8_t v___x_2871_; 
v___x_2870_ = 96;
v___x_2871_ = lean_uint32_dec_eq(v_curr_2846_, v___x_2870_);
if (v___x_2871_ == 0)
{
goto v___jp_2862_;
}
else
{
lean_object* v___x_2872_; uint32_t v___x_2873_; uint8_t v___x_2874_; 
v___x_2872_ = lean_string_utf8_next(v_inputString_2844_, v_pos_2842_);
v___x_2873_ = lean_string_utf8_get(v_inputString_2844_, v___x_2872_);
lean_dec(v___x_2872_);
v___x_2874_ = l___private_Lean_Parser_Basic_0__Lean_Parser_isIdFirstOrBeginEscape(v___x_2873_);
if (v___x_2874_ == 0)
{
goto v___jp_2862_;
}
else
{
lean_object* v___x_2875_; 
v___x_2875_ = l___private_Lean_Parser_Basic_0__Lean_Parser_nameLitAux(v_pos_2842_, v_c_2839_, v_s_2840_);
return v___x_2875_;
}
}
}
v___jp_2876_:
{
uint32_t v___x_2877_; uint8_t v___x_2878_; 
v___x_2877_ = 48;
v___x_2878_ = lean_uint32_dec_le(v___x_2877_, v_curr_2846_);
if (v___x_2878_ == 0)
{
lean_inc(v_pos_2842_);
goto v___jp_2869_;
}
else
{
uint32_t v___x_2879_; uint8_t v___x_2880_; 
v___x_2879_ = 57;
v___x_2880_ = lean_uint32_dec_le(v_curr_2846_, v___x_2879_);
if (v___x_2880_ == 0)
{
lean_inc(v_pos_2842_);
goto v___jp_2869_;
}
else
{
lean_object* v___x_2881_; 
v___x_2881_ = l_Lean_Parser_numberFnAux(v___x_2849_, v_c_2839_, v_s_2840_);
return v___x_2881_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_updateTokenCache(lean_object* v_startPos_2891_, lean_object* v_s_2892_){
_start:
{
lean_object* v_cache_2893_; lean_object* v_errorMsg_2894_; 
v_cache_2893_ = lean_ctor_get(v_s_2892_, 3);
lean_inc_ref(v_cache_2893_);
v_errorMsg_2894_ = lean_ctor_get(v_s_2892_, 4);
if (lean_obj_tag(v_errorMsg_2894_) == 0)
{
lean_object* v_stxStack_2895_; lean_object* v_lhsPrec_2896_; lean_object* v_pos_2897_; lean_object* v_recoveredErrors_2898_; lean_object* v_parserCache_2899_; lean_object* v___x_2901_; uint8_t v_isShared_2902_; uint8_t v_isSharedCheck_2924_; 
v_stxStack_2895_ = lean_ctor_get(v_s_2892_, 0);
v_lhsPrec_2896_ = lean_ctor_get(v_s_2892_, 1);
v_pos_2897_ = lean_ctor_get(v_s_2892_, 2);
v_recoveredErrors_2898_ = lean_ctor_get(v_s_2892_, 5);
v_parserCache_2899_ = lean_ctor_get(v_cache_2893_, 1);
v_isSharedCheck_2924_ = !lean_is_exclusive(v_cache_2893_);
if (v_isSharedCheck_2924_ == 0)
{
lean_object* v_unused_2925_; 
v_unused_2925_ = lean_ctor_get(v_cache_2893_, 0);
lean_dec(v_unused_2925_);
v___x_2901_ = v_cache_2893_;
v_isShared_2902_ = v_isSharedCheck_2924_;
goto v_resetjp_2900_;
}
else
{
lean_inc(v_parserCache_2899_);
lean_dec(v_cache_2893_);
v___x_2901_ = lean_box(0);
v_isShared_2902_ = v_isSharedCheck_2924_;
goto v_resetjp_2900_;
}
v_resetjp_2900_:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; uint8_t v___x_2905_; 
v___x_2903_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_2895_);
v___x_2904_ = lean_unsigned_to_nat(0u);
v___x_2905_ = lean_nat_dec_eq(v___x_2903_, v___x_2904_);
lean_dec(v___x_2903_);
if (v___x_2905_ == 0)
{
lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2917_; 
lean_inc_ref(v_recoveredErrors_2898_);
lean_inc(v_pos_2897_);
lean_inc(v_lhsPrec_2896_);
lean_inc_ref(v_stxStack_2895_);
lean_inc(v_errorMsg_2894_);
v_isSharedCheck_2917_ = !lean_is_exclusive(v_s_2892_);
if (v_isSharedCheck_2917_ == 0)
{
lean_object* v_unused_2918_; lean_object* v_unused_2919_; lean_object* v_unused_2920_; lean_object* v_unused_2921_; lean_object* v_unused_2922_; lean_object* v_unused_2923_; 
v_unused_2918_ = lean_ctor_get(v_s_2892_, 5);
lean_dec(v_unused_2918_);
v_unused_2919_ = lean_ctor_get(v_s_2892_, 4);
lean_dec(v_unused_2919_);
v_unused_2920_ = lean_ctor_get(v_s_2892_, 3);
lean_dec(v_unused_2920_);
v_unused_2921_ = lean_ctor_get(v_s_2892_, 2);
lean_dec(v_unused_2921_);
v_unused_2922_ = lean_ctor_get(v_s_2892_, 1);
lean_dec(v_unused_2922_);
v_unused_2923_ = lean_ctor_get(v_s_2892_, 0);
lean_dec(v_unused_2923_);
v___x_2907_ = v_s_2892_;
v_isShared_2908_ = v_isSharedCheck_2917_;
goto v_resetjp_2906_;
}
else
{
lean_dec(v_s_2892_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2917_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v_tk_2909_; lean_object* v___x_2910_; lean_object* v___x_2912_; 
v_tk_2909_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2895_);
lean_inc(v_pos_2897_);
v___x_2910_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2910_, 0, v_startPos_2891_);
lean_ctor_set(v___x_2910_, 1, v_pos_2897_);
lean_ctor_set(v___x_2910_, 2, v_tk_2909_);
if (v_isShared_2902_ == 0)
{
lean_ctor_set(v___x_2901_, 0, v___x_2910_);
v___x_2912_ = v___x_2901_;
goto v_reusejp_2911_;
}
else
{
lean_object* v_reuseFailAlloc_2916_; 
v_reuseFailAlloc_2916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2916_, 0, v___x_2910_);
lean_ctor_set(v_reuseFailAlloc_2916_, 1, v_parserCache_2899_);
v___x_2912_ = v_reuseFailAlloc_2916_;
goto v_reusejp_2911_;
}
v_reusejp_2911_:
{
lean_object* v___x_2914_; 
if (v_isShared_2908_ == 0)
{
lean_ctor_set(v___x_2907_, 3, v___x_2912_);
v___x_2914_ = v___x_2907_;
goto v_reusejp_2913_;
}
else
{
lean_object* v_reuseFailAlloc_2915_; 
v_reuseFailAlloc_2915_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_2915_, 0, v_stxStack_2895_);
lean_ctor_set(v_reuseFailAlloc_2915_, 1, v_lhsPrec_2896_);
lean_ctor_set(v_reuseFailAlloc_2915_, 2, v_pos_2897_);
lean_ctor_set(v_reuseFailAlloc_2915_, 3, v___x_2912_);
lean_ctor_set(v_reuseFailAlloc_2915_, 4, v_errorMsg_2894_);
lean_ctor_set(v_reuseFailAlloc_2915_, 5, v_recoveredErrors_2898_);
v___x_2914_ = v_reuseFailAlloc_2915_;
goto v_reusejp_2913_;
}
v_reusejp_2913_:
{
return v___x_2914_;
}
}
}
}
else
{
lean_del_object(v___x_2901_);
lean_dec_ref(v_parserCache_2899_);
lean_dec(v_startPos_2891_);
return v_s_2892_;
}
}
}
else
{
lean_dec_ref(v_cache_2893_);
lean_dec(v_startPos_2891_);
return v_s_2892_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenFn(lean_object* v_expected_2926_, lean_object* v_c_2927_, lean_object* v_s_2928_){
_start:
{
lean_object* v_pos_2929_; lean_object* v_cache_2930_; lean_object* v_toInputContext_2931_; uint8_t v___x_2932_; 
v_pos_2929_ = lean_ctor_get(v_s_2928_, 2);
v_cache_2930_ = lean_ctor_get(v_s_2928_, 3);
v_toInputContext_2931_ = lean_ctor_get(v_c_2927_, 0);
v___x_2932_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2931_, v_pos_2929_);
if (v___x_2932_ == 0)
{
lean_object* v_tokenCache_2933_; lean_object* v_startPos_2934_; lean_object* v_stopPos_2935_; lean_object* v_token_2936_; uint8_t v_decide_2937_; 
lean_dec(v_expected_2926_);
v_tokenCache_2933_ = lean_ctor_get(v_cache_2930_, 0);
v_startPos_2934_ = lean_ctor_get(v_tokenCache_2933_, 0);
v_stopPos_2935_ = lean_ctor_get(v_tokenCache_2933_, 1);
v_token_2936_ = lean_ctor_get(v_tokenCache_2933_, 2);
v_decide_2937_ = lean_nat_dec_eq(v_startPos_2934_, v_pos_2929_);
if (v_decide_2937_ == 0)
{
lean_object* v_s_2938_; lean_object* v___x_2939_; 
lean_inc(v_pos_2929_);
v_s_2938_ = l___private_Lean_Parser_Basic_0__Lean_Parser_tokenFnAux(v_c_2927_, v_s_2928_);
v___x_2939_ = l___private_Lean_Parser_Basic_0__Lean_Parser_updateTokenCache(v_pos_2929_, v_s_2938_);
return v___x_2939_;
}
else
{
lean_object* v_s_2940_; lean_object* v___x_2941_; 
lean_inc(v_token_2936_);
lean_inc(v_stopPos_2935_);
lean_dec_ref(v_c_2927_);
v_s_2940_ = l_Lean_Parser_ParserState_pushSyntax(v_s_2928_, v_token_2936_);
v___x_2941_ = l_Lean_Parser_ParserState_setPos(v_s_2940_, v_stopPos_2935_);
return v___x_2941_;
}
}
else
{
lean_object* v___x_2942_; 
lean_dec_ref(v_c_2927_);
v___x_2942_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2928_, v_expected_2926_);
return v___x_2942_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_peekTokenAux(lean_object* v_c_2943_, lean_object* v_s_2944_){
_start:
{
lean_object* v_pos_2945_; lean_object* v_iniSz_2946_; lean_object* v___x_2947_; lean_object* v_s_2948_; lean_object* v_errorMsg_2949_; 
v_pos_2945_ = lean_ctor_get(v_s_2944_, 2);
lean_inc(v_pos_2945_);
v_iniSz_2946_ = l_Lean_Parser_ParserState_stackSize(v_s_2944_);
v___x_2947_ = lean_box(0);
v_s_2948_ = l_Lean_Parser_tokenFn(v___x_2947_, v_c_2943_, v_s_2944_);
v_errorMsg_2949_ = lean_ctor_get(v_s_2948_, 4);
lean_inc(v_errorMsg_2949_);
if (lean_obj_tag(v_errorMsg_2949_) == 1)
{
lean_object* v___x_2951_; uint8_t v_isShared_2952_; uint8_t v_isSharedCheck_2958_; 
v_isSharedCheck_2958_ = !lean_is_exclusive(v_errorMsg_2949_);
if (v_isSharedCheck_2958_ == 0)
{
lean_object* v_unused_2959_; 
v_unused_2959_ = lean_ctor_get(v_errorMsg_2949_, 0);
lean_dec(v_unused_2959_);
v___x_2951_ = v_errorMsg_2949_;
v_isShared_2952_ = v_isSharedCheck_2958_;
goto v_resetjp_2950_;
}
else
{
lean_dec(v_errorMsg_2949_);
v___x_2951_ = lean_box(0);
v_isShared_2952_ = v_isSharedCheck_2958_;
goto v_resetjp_2950_;
}
v_resetjp_2950_:
{
lean_object* v___x_2953_; lean_object* v___x_2955_; 
lean_inc_ref(v_s_2948_);
v___x_2953_ = l_Lean_Parser_ParserState_restore(v_s_2948_, v_iniSz_2946_, v_pos_2945_);
lean_dec(v_iniSz_2946_);
if (v_isShared_2952_ == 0)
{
lean_ctor_set_tag(v___x_2951_, 0);
lean_ctor_set(v___x_2951_, 0, v_s_2948_);
v___x_2955_ = v___x_2951_;
goto v_reusejp_2954_;
}
else
{
lean_object* v_reuseFailAlloc_2957_; 
v_reuseFailAlloc_2957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2957_, 0, v_s_2948_);
v___x_2955_ = v_reuseFailAlloc_2957_;
goto v_reusejp_2954_;
}
v_reusejp_2954_:
{
lean_object* v___x_2956_; 
v___x_2956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2956_, 0, v___x_2953_);
lean_ctor_set(v___x_2956_, 1, v___x_2955_);
return v___x_2956_;
}
}
}
else
{
lean_object* v_stxStack_2960_; lean_object* v_stx_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; 
lean_dec(v_errorMsg_2949_);
v_stxStack_2960_ = lean_ctor_get(v_s_2948_, 0);
v_stx_2961_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_2960_);
v___x_2962_ = l_Lean_Parser_ParserState_restore(v_s_2948_, v_iniSz_2946_, v_pos_2945_);
lean_dec(v_iniSz_2946_);
v___x_2963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2963_, 0, v_stx_2961_);
v___x_2964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2964_, 0, v___x_2962_);
lean_ctor_set(v___x_2964_, 1, v___x_2963_);
return v___x_2964_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_peekToken(lean_object* v_c_2965_, lean_object* v_s_2966_){
_start:
{
lean_object* v_cache_2967_; lean_object* v_tokenCache_2968_; lean_object* v___x_2970_; uint8_t v_isShared_2971_; uint8_t v_isSharedCheck_2981_; 
v_cache_2967_ = lean_ctor_get(v_s_2966_, 3);
lean_inc_ref(v_cache_2967_);
v_tokenCache_2968_ = lean_ctor_get(v_cache_2967_, 0);
v_isSharedCheck_2981_ = !lean_is_exclusive(v_cache_2967_);
if (v_isSharedCheck_2981_ == 0)
{
lean_object* v_unused_2982_; 
v_unused_2982_ = lean_ctor_get(v_cache_2967_, 1);
lean_dec(v_unused_2982_);
v___x_2970_ = v_cache_2967_;
v_isShared_2971_ = v_isSharedCheck_2981_;
goto v_resetjp_2969_;
}
else
{
lean_inc(v_tokenCache_2968_);
lean_dec(v_cache_2967_);
v___x_2970_ = lean_box(0);
v_isShared_2971_ = v_isSharedCheck_2981_;
goto v_resetjp_2969_;
}
v_resetjp_2969_:
{
lean_object* v_pos_2972_; lean_object* v_startPos_2973_; lean_object* v_token_2974_; uint8_t v_decide_2975_; 
v_pos_2972_ = lean_ctor_get(v_s_2966_, 2);
v_startPos_2973_ = lean_ctor_get(v_tokenCache_2968_, 0);
lean_inc(v_startPos_2973_);
v_token_2974_ = lean_ctor_get(v_tokenCache_2968_, 2);
lean_inc(v_token_2974_);
lean_dec_ref(v_tokenCache_2968_);
v_decide_2975_ = lean_nat_dec_eq(v_startPos_2973_, v_pos_2972_);
lean_dec(v_startPos_2973_);
if (v_decide_2975_ == 0)
{
lean_object* v___x_2976_; 
lean_dec(v_token_2974_);
lean_del_object(v___x_2970_);
v___x_2976_ = l_Lean_Parser_peekTokenAux(v_c_2965_, v_s_2966_);
return v___x_2976_;
}
else
{
lean_object* v___x_2977_; lean_object* v___x_2979_; 
lean_dec_ref(v_c_2965_);
v___x_2977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2977_, 0, v_token_2974_);
if (v_isShared_2971_ == 0)
{
lean_ctor_set(v___x_2970_, 1, v___x_2977_);
lean_ctor_set(v___x_2970_, 0, v_s_2966_);
v___x_2979_ = v___x_2970_;
goto v_reusejp_2978_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v_s_2966_);
lean_ctor_set(v_reuseFailAlloc_2980_, 1, v___x_2977_);
v___x_2979_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2978_;
}
v_reusejp_2978_:
{
return v___x_2979_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawIdentFn(uint8_t v_includeWhitespace_2983_, lean_object* v_c_2984_, lean_object* v_s_2985_){
_start:
{
lean_object* v_pos_2986_; lean_object* v_toInputContext_2987_; uint8_t v___x_2988_; 
v_pos_2986_ = lean_ctor_get(v_s_2985_, 2);
v_toInputContext_2987_ = lean_ctor_get(v_c_2984_, 0);
v___x_2988_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_2987_, v_pos_2986_);
if (v___x_2988_ == 0)
{
lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; 
lean_inc(v_pos_2986_);
v___x_2989_ = lean_box(0);
v___x_2990_ = lean_box(0);
v___x_2991_ = l___private_Lean_Parser_Basic_0__Lean_Parser_identFnAux_parse(v_pos_2986_, v___x_2989_, v_includeWhitespace_2983_, v___x_2990_, v_c_2984_, v_s_2985_);
return v___x_2991_;
}
else
{
lean_object* v___x_2992_; lean_object* v___x_2993_; 
lean_dec_ref(v_c_2984_);
v___x_2992_ = lean_box(0);
v___x_2993_ = l_Lean_Parser_ParserState_mkEOIError(v_s_2985_, v___x_2992_);
return v___x_2993_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_rawIdentFn___boxed(lean_object* v_includeWhitespace_2994_, lean_object* v_c_2995_, lean_object* v_s_2996_){
_start:
{
uint8_t v_includeWhitespace_boxed_2997_; lean_object* v_res_2998_; 
v_includeWhitespace_boxed_2997_ = lean_unbox(v_includeWhitespace_2994_);
v_res_2998_ = l_Lean_Parser_rawIdentFn(v_includeWhitespace_boxed_2997_, v_c_2995_, v_s_2996_);
return v_res_2998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_satisfySymbolFn(lean_object* v_p_2999_, lean_object* v_expected_3000_, lean_object* v_c_3001_, lean_object* v_s_3002_){
_start:
{
lean_object* v_pos_3003_; lean_object* v_s_3004_; lean_object* v_stxStack_3005_; lean_object* v_errorMsg_3006_; lean_object* v___x_3007_; uint8_t v___x_3008_; 
v_pos_3003_ = lean_ctor_get(v_s_3002_, 2);
lean_inc(v_pos_3003_);
lean_inc(v_expected_3000_);
v_s_3004_ = l_Lean_Parser_tokenFn(v_expected_3000_, v_c_3001_, v_s_3002_);
v_stxStack_3005_ = lean_ctor_get(v_s_3004_, 0);
v_errorMsg_3006_ = lean_ctor_get(v_s_3004_, 4);
v___x_3007_ = lean_box(0);
v___x_3008_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3006_, v___x_3007_);
if (v___x_3008_ == 0)
{
lean_dec(v_pos_3003_);
lean_dec(v_expected_3000_);
lean_dec_ref(v_p_2999_);
return v_s_3004_;
}
else
{
lean_object* v___x_3009_; 
v___x_3009_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3005_);
if (lean_obj_tag(v___x_3009_) == 2)
{
lean_object* v_val_3010_; lean_object* v___x_3011_; uint8_t v___x_3012_; 
v_val_3010_ = lean_ctor_get(v___x_3009_, 1);
lean_inc_ref(v_val_3010_);
lean_dec_ref_known(v___x_3009_, 2);
v___x_3011_ = lean_apply_1(v_p_2999_, v_val_3010_);
v___x_3012_ = lean_unbox(v___x_3011_);
if (v___x_3012_ == 0)
{
lean_object* v___x_3013_; 
v___x_3013_ = l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(v_s_3004_, v_expected_3000_, v_pos_3003_);
return v___x_3013_;
}
else
{
lean_dec(v_pos_3003_);
lean_dec(v_expected_3000_);
return v_s_3004_;
}
}
else
{
lean_object* v___x_3014_; 
lean_dec(v___x_3009_);
lean_dec_ref(v_p_2999_);
v___x_3014_ = l_Lean_Parser_ParserState_mkUnexpectedTokenErrors(v_s_3004_, v_expected_3000_, v_pos_3003_);
return v___x_3014_;
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_symbolFnAux___lam__0(lean_object* v_sym_3015_, lean_object* v_s_3016_){
_start:
{
uint8_t v___x_3017_; 
v___x_3017_ = lean_string_dec_eq(v_s_3016_, v_sym_3015_);
return v___x_3017_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFnAux___lam__0___boxed(lean_object* v_sym_3018_, lean_object* v_s_3019_){
_start:
{
uint8_t v_res_3020_; lean_object* v_r_3021_; 
v_res_3020_ = l_Lean_Parser_symbolFnAux___lam__0(v_sym_3018_, v_s_3019_);
lean_dec_ref(v_s_3019_);
lean_dec_ref(v_sym_3018_);
v_r_3021_ = lean_box(v_res_3020_);
return v_r_3021_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFnAux(lean_object* v_sym_3022_, lean_object* v_errorMsg_3023_, lean_object* v_a_3024_, lean_object* v_a_3025_){
_start:
{
lean_object* v___f_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; lean_object* v___x_3029_; 
v___f_3026_ = lean_alloc_closure((void*)(l_Lean_Parser_symbolFnAux___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3026_, 0, v_sym_3022_);
v___x_3027_ = lean_box(0);
v___x_3028_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3028_, 0, v_errorMsg_3023_);
lean_ctor_set(v___x_3028_, 1, v___x_3027_);
v___x_3029_ = l_Lean_Parser_satisfySymbolFn(v___f_3026_, v___x_3028_, v_a_3024_, v_a_3025_);
return v___x_3029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolInfo___lam__0(lean_object* v_sym_3030_, lean_object* v_tks_3031_){
_start:
{
lean_object* v___x_3032_; 
v___x_3032_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3032_, 0, v_sym_3030_);
lean_ctor_set(v___x_3032_, 1, v_tks_3031_);
return v___x_3032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolInfo(lean_object* v_sym_3033_){
_start:
{
lean_object* v___f_3034_; lean_object* v___f_3035_; lean_object* v___x_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; 
lean_inc_ref(v_sym_3033_);
v___f_3034_ = lean_alloc_closure((void*)(l_Lean_Parser_symbolInfo___lam__0), 2, 1);
lean_closure_set(v___f_3034_, 0, v_sym_3033_);
v___f_3035_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
v___x_3036_ = lean_box(0);
v___x_3037_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3037_, 0, v_sym_3033_);
lean_ctor_set(v___x_3037_, 1, v___x_3036_);
v___x_3038_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3038_, 0, v___x_3037_);
v___x_3039_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3039_, 0, v___f_3034_);
lean_ctor_set(v___x_3039_, 1, v___f_3035_);
lean_ctor_set(v___x_3039_, 2, v___x_3038_);
return v___x_3039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolFn(lean_object* v_sym_3040_, lean_object* v_a_3041_, lean_object* v_a_3042_){
_start:
{
lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; 
v___x_3043_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3044_ = lean_string_append(v___x_3043_, v_sym_3040_);
v___x_3045_ = lean_string_append(v___x_3044_, v___x_3043_);
v___x_3046_ = l_Lean_Parser_symbolFnAux(v_sym_3040_, v___x_3045_, v_a_3041_, v_a_3042_);
return v___x_3046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbolNoAntiquot(lean_object* v_sym_3047_){
_start:
{
lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v_str_3052_; lean_object* v_startInclusive_3053_; lean_object* v_endExclusive_3054_; lean_object* v_sym_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3048_ = lean_unsigned_to_nat(0u);
v___x_3049_ = lean_string_utf8_byte_size(v_sym_3047_);
v___x_3050_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3050_, 0, v_sym_3047_);
lean_ctor_set(v___x_3050_, 1, v___x_3048_);
lean_ctor_set(v___x_3050_, 2, v___x_3049_);
v___x_3051_ = l_String_Slice_trimAscii(v___x_3050_);
v_str_3052_ = lean_ctor_get(v___x_3051_, 0);
lean_inc_ref(v_str_3052_);
v_startInclusive_3053_ = lean_ctor_get(v___x_3051_, 1);
lean_inc(v_startInclusive_3053_);
v_endExclusive_3054_ = lean_ctor_get(v___x_3051_, 2);
lean_inc(v_endExclusive_3054_);
lean_dec_ref(v___x_3051_);
v_sym_3055_ = lean_string_utf8_extract_fast(v_str_3052_, v_startInclusive_3053_, v_endExclusive_3054_);
lean_dec(v_endExclusive_3054_);
lean_dec(v_startInclusive_3053_);
lean_dec_ref(v_str_3052_);
lean_inc_ref(v_sym_3055_);
v___x_3056_ = l_Lean_Parser_symbolInfo(v_sym_3055_);
v___x_3057_ = lean_alloc_closure((void*)(l_Lean_Parser_symbolFn), 3, 1);
lean_closure_set(v___x_3057_, 0, v_sym_3055_);
v___x_3058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3058_, 0, v___x_3056_);
lean_ctor_set(v___x_3058_, 1, v___x_3057_);
return v___x_3058_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolFnAux(lean_object* v_sym_3059_, lean_object* v_errorMsg_3060_, lean_object* v_c_3061_, lean_object* v_s_3062_){
_start:
{
lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v_s_3065_; lean_object* v_stxStack_3069_; lean_object* v_errorMsg_3070_; lean_object* v___x_3071_; uint8_t v___x_3072_; 
v___x_3063_ = lean_box(0);
lean_inc_ref(v_errorMsg_3060_);
v___x_3064_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3064_, 0, v_errorMsg_3060_);
lean_ctor_set(v___x_3064_, 1, v___x_3063_);
v_s_3065_ = l_Lean_Parser_tokenFn(v___x_3064_, v_c_3061_, v_s_3062_);
v_stxStack_3069_ = lean_ctor_get(v_s_3065_, 0);
v_errorMsg_3070_ = lean_ctor_get(v_s_3065_, 4);
v___x_3071_ = lean_box(0);
v___x_3072_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3070_, v___x_3071_);
if (v___x_3072_ == 0)
{
lean_dec_ref(v_errorMsg_3060_);
lean_dec_ref(v_sym_3059_);
return v_s_3065_;
}
else
{
lean_object* v___x_3073_; 
v___x_3073_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3069_);
switch(lean_obj_tag(v___x_3073_))
{
case 2:
{
lean_object* v_val_3074_; uint8_t v___x_3075_; 
v_val_3074_ = lean_ctor_get(v___x_3073_, 1);
lean_inc_ref(v_val_3074_);
lean_dec_ref_known(v___x_3073_, 2);
v___x_3075_ = lean_string_dec_eq(v_sym_3059_, v_val_3074_);
lean_dec_ref(v_val_3074_);
lean_dec_ref(v_sym_3059_);
if (v___x_3075_ == 0)
{
goto v___jp_3066_;
}
else
{
lean_dec_ref(v_errorMsg_3060_);
return v_s_3065_;
}
}
case 3:
{
lean_object* v_rawVal_3076_; lean_object* v_info_3077_; lean_object* v_str_3078_; lean_object* v_startPos_3079_; lean_object* v_stopPos_3080_; lean_object* v___x_3081_; uint8_t v___x_3082_; 
v_rawVal_3076_ = lean_ctor_get(v___x_3073_, 1);
lean_inc_ref(v_rawVal_3076_);
v_info_3077_ = lean_ctor_get(v___x_3073_, 0);
lean_inc(v_info_3077_);
lean_dec_ref_known(v___x_3073_, 4);
v_str_3078_ = lean_ctor_get(v_rawVal_3076_, 0);
lean_inc_ref(v_str_3078_);
v_startPos_3079_ = lean_ctor_get(v_rawVal_3076_, 1);
lean_inc(v_startPos_3079_);
v_stopPos_3080_ = lean_ctor_get(v_rawVal_3076_, 2);
lean_inc(v_stopPos_3080_);
lean_dec_ref(v_rawVal_3076_);
v___x_3081_ = lean_string_utf8_extract(v_str_3078_, v_startPos_3079_, v_stopPos_3080_);
lean_dec(v_stopPos_3080_);
lean_dec(v_startPos_3079_);
lean_dec_ref(v_str_3078_);
v___x_3082_ = lean_string_dec_eq(v_sym_3059_, v___x_3081_);
lean_dec_ref(v___x_3081_);
if (v___x_3082_ == 0)
{
lean_dec(v_info_3077_);
lean_dec_ref(v_sym_3059_);
goto v___jp_3066_;
}
else
{
lean_object* v_s_3083_; lean_object* v___x_3084_; lean_object* v___x_3085_; 
lean_dec_ref(v_errorMsg_3060_);
v_s_3083_ = l_Lean_Parser_ParserState_popSyntax(v_s_3065_);
v___x_3084_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3084_, 0, v_info_3077_);
lean_ctor_set(v___x_3084_, 1, v_sym_3059_);
v___x_3085_ = l_Lean_Parser_ParserState_pushSyntax(v_s_3083_, v___x_3084_);
return v___x_3085_;
}
}
default: 
{
lean_dec(v___x_3073_);
lean_dec_ref(v_sym_3059_);
goto v___jp_3066_;
}
}
}
v___jp_3066_:
{
lean_object* v___x_3067_; lean_object* v___x_3068_; 
v___x_3067_ = lean_unsigned_to_nat(0u);
v___x_3068_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3065_, v_errorMsg_3060_, v___x_3067_);
return v___x_3068_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolFn(lean_object* v_sym_3086_, lean_object* v_a_3087_, lean_object* v_a_3088_){
_start:
{
lean_object* v___x_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; 
v___x_3089_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3090_ = lean_string_append(v___x_3089_, v_sym_3086_);
v___x_3091_ = lean_string_append(v___x_3090_, v___x_3089_);
v___x_3092_ = l_Lean_Parser_nonReservedSymbolFnAux(v_sym_3086_, v___x_3091_, v_a_3087_, v_a_3088_);
return v___x_3092_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolInfo(lean_object* v_sym_3097_, uint8_t v_includeIdent_3098_){
_start:
{
lean_object* v___f_3099_; lean_object* v___f_3100_; 
v___f_3099_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__0));
v___f_3100_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
if (v_includeIdent_3098_ == 0)
{
lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3101_ = lean_box(0);
v___x_3102_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3102_, 0, v_sym_3097_);
lean_ctor_set(v___x_3102_, 1, v___x_3101_);
v___x_3103_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3103_, 0, v___x_3102_);
v___x_3104_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3104_, 0, v___f_3099_);
lean_ctor_set(v___x_3104_, 1, v___f_3100_);
lean_ctor_set(v___x_3104_, 2, v___x_3103_);
return v___x_3104_;
}
else
{
lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; 
v___x_3105_ = ((lean_object*)(l_Lean_Parser_nonReservedSymbolInfo___closed__1));
v___x_3106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3106_, 0, v_sym_3097_);
lean_ctor_set(v___x_3106_, 1, v___x_3105_);
v___x_3107_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3107_, 0, v___x_3106_);
v___x_3108_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3108_, 0, v___f_3099_);
lean_ctor_set(v___x_3108_, 1, v___f_3100_);
lean_ctor_set(v___x_3108_, 2, v___x_3107_);
return v___x_3108_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolInfo___boxed(lean_object* v_sym_3109_, lean_object* v_includeIdent_3110_){
_start:
{
uint8_t v_includeIdent_boxed_3111_; lean_object* v_res_3112_; 
v_includeIdent_boxed_3111_ = lean_unbox(v_includeIdent_3110_);
v_res_3112_ = l_Lean_Parser_nonReservedSymbolInfo(v_sym_3109_, v_includeIdent_boxed_3111_);
return v_res_3112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolNoAntiquot(lean_object* v_sym_3113_, uint8_t v_includeIdent_3114_){
_start:
{
lean_object* v___x_3115_; lean_object* v___x_3116_; lean_object* v___x_3117_; lean_object* v___x_3118_; lean_object* v_str_3119_; lean_object* v_startInclusive_3120_; lean_object* v_endExclusive_3121_; lean_object* v_sym_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; 
v___x_3115_ = lean_unsigned_to_nat(0u);
v___x_3116_ = lean_string_utf8_byte_size(v_sym_3113_);
v___x_3117_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3117_, 0, v_sym_3113_);
lean_ctor_set(v___x_3117_, 1, v___x_3115_);
lean_ctor_set(v___x_3117_, 2, v___x_3116_);
v___x_3118_ = l_String_Slice_trimAscii(v___x_3117_);
v_str_3119_ = lean_ctor_get(v___x_3118_, 0);
lean_inc_ref(v_str_3119_);
v_startInclusive_3120_ = lean_ctor_get(v___x_3118_, 1);
lean_inc(v_startInclusive_3120_);
v_endExclusive_3121_ = lean_ctor_get(v___x_3118_, 2);
lean_inc(v_endExclusive_3121_);
lean_dec_ref(v___x_3118_);
v_sym_3122_ = lean_string_utf8_extract_fast(v_str_3119_, v_startInclusive_3120_, v_endExclusive_3121_);
lean_dec(v_endExclusive_3121_);
lean_dec(v_startInclusive_3120_);
lean_dec_ref(v_str_3119_);
lean_inc_ref(v_sym_3122_);
v___x_3123_ = l_Lean_Parser_nonReservedSymbolInfo(v_sym_3122_, v_includeIdent_3114_);
v___x_3124_ = lean_alloc_closure((void*)(l_Lean_Parser_nonReservedSymbolFn), 3, 1);
lean_closure_set(v___x_3124_, 0, v_sym_3122_);
v___x_3125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3125_, 0, v___x_3123_);
lean_ctor_set(v___x_3125_, 1, v___x_3124_);
return v___x_3125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbolNoAntiquot___boxed(lean_object* v_sym_3126_, lean_object* v_includeIdent_3127_){
_start:
{
uint8_t v_includeIdent_boxed_3128_; lean_object* v_res_3129_; 
v_includeIdent_boxed_3128_ = lean_unbox(v_includeIdent_3127_);
v_res_3129_ = l_Lean_Parser_nonReservedSymbolNoAntiquot(v_sym_3126_, v_includeIdent_boxed_3128_);
return v_res_3129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse(lean_object* v_sym_3130_, lean_object* v_errorMsg_3131_, lean_object* v_j_3132_, lean_object* v_c_3133_, lean_object* v_s_3134_){
_start:
{
uint8_t v___x_3135_; 
v___x_3135_ = lean_string_utf8_at_end(v_sym_3130_, v_j_3132_);
if (v___x_3135_ == 0)
{
lean_object* v_pos_3136_; lean_object* v_toInputContext_3137_; uint8_t v___x_3138_; 
v_pos_3136_ = lean_ctor_get(v_s_3134_, 2);
v_toInputContext_3137_ = lean_ctor_get(v_c_3133_, 0);
v___x_3138_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_3137_, v_pos_3136_);
if (v___x_3138_ == 0)
{
lean_object* v_inputString_3139_; uint32_t v___x_3140_; uint32_t v___x_3141_; uint8_t v___x_3142_; 
v_inputString_3139_ = lean_ctor_get(v_toInputContext_3137_, 0);
v___x_3140_ = lean_string_utf8_get_fast(v_sym_3130_, v_j_3132_);
v___x_3141_ = lean_string_utf8_get_fast(v_inputString_3139_, v_pos_3136_);
v___x_3142_ = lean_uint32_dec_eq(v___x_3140_, v___x_3141_);
if (v___x_3142_ == 0)
{
lean_object* v___x_3143_; 
lean_dec(v_j_3132_);
v___x_3143_ = l_Lean_Parser_ParserState_mkError(v_s_3134_, v_errorMsg_3131_);
return v___x_3143_;
}
else
{
lean_object* v___x_3144_; lean_object* v___x_3145_; 
lean_inc(v_pos_3136_);
v___x_3144_ = lean_string_utf8_next_fast(v_sym_3130_, v_j_3132_);
lean_dec(v_j_3132_);
v___x_3145_ = l_Lean_Parser_ParserState_next_x27___redArg(v_s_3134_, v_c_3133_, v_pos_3136_);
lean_dec(v_pos_3136_);
v_j_3132_ = v___x_3144_;
v_s_3134_ = v___x_3145_;
goto _start;
}
}
else
{
lean_object* v___x_3147_; 
lean_dec(v_j_3132_);
v___x_3147_ = l_Lean_Parser_ParserState_mkError(v_s_3134_, v_errorMsg_3131_);
return v___x_3147_;
}
}
else
{
lean_dec(v_j_3132_);
lean_dec_ref(v_errorMsg_3131_);
return v_s_3134_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse___boxed(lean_object* v_sym_3148_, lean_object* v_errorMsg_3149_, lean_object* v_j_3150_, lean_object* v_c_3151_, lean_object* v_s_3152_){
_start:
{
lean_object* v_res_3153_; 
v_res_3153_ = l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse(v_sym_3148_, v_errorMsg_3149_, v_j_3150_, v_c_3151_, v_s_3152_);
lean_dec_ref(v_c_3151_);
lean_dec_ref(v_sym_3148_);
return v_res_3153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strAux(lean_object* v_sym_3154_, lean_object* v_errorMsg_3155_, lean_object* v_j_3156_, lean_object* v_c_3157_, lean_object* v_s_3158_){
_start:
{
lean_object* v___x_3159_; 
v___x_3159_ = l___private_Lean_Parser_Basic_0__Lean_Parser_strAux_parse(v_sym_3154_, v_errorMsg_3155_, v_j_3156_, v_c_3157_, v_s_3158_);
return v___x_3159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strAux___boxed(lean_object* v_sym_3160_, lean_object* v_errorMsg_3161_, lean_object* v_j_3162_, lean_object* v_c_3163_, lean_object* v_s_3164_){
_start:
{
lean_object* v_res_3165_; 
v_res_3165_ = l_Lean_Parser_strAux(v_sym_3160_, v_errorMsg_3161_, v_j_3162_, v_c_3163_, v_s_3164_);
lean_dec_ref(v_c_3163_);
lean_dec_ref(v_sym_3160_);
return v_res_3165_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(lean_object* v_as_3166_, lean_object* v_i_3167_){
_start:
{
lean_object* v_zero_3168_; uint8_t v_isZero_3169_; 
v_zero_3168_ = lean_unsigned_to_nat(0u);
v_isZero_3169_ = lean_nat_dec_eq(v_i_3167_, v_zero_3168_);
if (v_isZero_3169_ == 1)
{
lean_object* v___x_3170_; 
lean_dec(v_i_3167_);
v___x_3170_ = lean_box(0);
return v___x_3170_;
}
else
{
lean_object* v_one_3171_; lean_object* v_n_3172_; lean_object* v___x_3173_; uint8_t v___x_3174_; 
v_one_3171_ = lean_unsigned_to_nat(1u);
v_n_3172_ = lean_nat_sub(v_i_3167_, v_one_3171_);
lean_dec(v_i_3167_);
v___x_3173_ = l_Subarray_get___redArg(v_as_3166_, v_n_3172_);
v___x_3174_ = l_Lean_Syntax_isNone(v___x_3173_);
if (v___x_3174_ == 0)
{
lean_object* v___x_3175_; 
lean_dec(v_n_3172_);
v___x_3175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3175_, 0, v___x_3173_);
return v___x_3175_;
}
else
{
lean_dec(v___x_3173_);
v_i_3167_ = v_n_3172_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg___boxed(lean_object* v_as_3177_, lean_object* v_i_3178_){
_start:
{
lean_object* v_res_3179_; 
v_res_3179_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(v_as_3177_, v_i_3178_);
lean_dec_ref(v_as_3177_);
return v_res_3179_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone(lean_object* v_stack_3180_){
_start:
{
lean_object* v___x_3181_; lean_object* v_start_3182_; lean_object* v_stop_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; 
v___x_3181_ = l_Lean_Parser_SyntaxStack_toSubarray(v_stack_3180_);
v_start_3182_ = lean_ctor_get(v___x_3181_, 1);
v_stop_3183_ = lean_ctor_get(v___x_3181_, 2);
v___x_3184_ = lean_nat_sub(v_stop_3183_, v_start_3182_);
v___x_3185_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(v___x_3181_, v___x_3184_);
lean_dec_ref(v___x_3181_);
if (lean_obj_tag(v___x_3185_) == 0)
{
lean_object* v___x_3186_; 
v___x_3186_ = lean_box(0);
return v___x_3186_;
}
else
{
lean_object* v_val_3187_; 
v_val_3187_ = lean_ctor_get(v___x_3185_, 0);
lean_inc(v_val_3187_);
lean_dec_ref_known(v___x_3185_, 1);
return v_val_3187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0(lean_object* v_as_3188_, lean_object* v_i_3189_, lean_object* v_a_3190_){
_start:
{
lean_object* v___x_3191_; 
v___x_3191_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___redArg(v_as_3188_, v_i_3189_);
return v___x_3191_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0___boxed(lean_object* v_as_3192_, lean_object* v_i_3193_, lean_object* v_a_3194_){
_start:
{
lean_object* v_res_3195_; 
v_res_3195_ = l___private_Init_Data_Array_Subarray_0__Subarray_findSomeRevM_x3f_find___at___00__private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone_spec__0(v_as_3192_, v_i_3193_, v_a_3194_);
lean_dec_ref(v_as_3192_);
return v_res_3195_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailWs(lean_object* v_prev_3196_){
_start:
{
lean_object* v___x_3197_; 
v___x_3197_ = l_Lean_Syntax_getTailInfo(v_prev_3196_);
if (lean_obj_tag(v___x_3197_) == 0)
{
lean_object* v_trailing_3198_; lean_object* v_startPos_3199_; lean_object* v_stopPos_3200_; lean_object* v___x_3201_; lean_object* v___x_3202_; uint8_t v___x_3203_; 
v_trailing_3198_ = lean_ctor_get(v___x_3197_, 2);
lean_inc_ref(v_trailing_3198_);
lean_dec_ref_known(v___x_3197_, 4);
v_startPos_3199_ = lean_ctor_get(v_trailing_3198_, 1);
lean_inc(v_startPos_3199_);
v_stopPos_3200_ = lean_ctor_get(v_trailing_3198_, 2);
lean_inc(v_stopPos_3200_);
lean_dec_ref(v_trailing_3198_);
v___x_3201_ = lean_unsigned_to_nat(1u);
v___x_3202_ = lean_nat_add(v_startPos_3199_, v___x_3201_);
lean_dec(v_startPos_3199_);
v___x_3203_ = lean_nat_dec_le(v___x_3202_, v_stopPos_3200_);
lean_dec(v_stopPos_3200_);
lean_dec(v___x_3202_);
return v___x_3203_;
}
else
{
uint8_t v___x_3204_; 
lean_dec(v___x_3197_);
v___x_3204_ = 0;
return v___x_3204_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailWs___boxed(lean_object* v_prev_3205_){
_start:
{
uint8_t v_res_3206_; lean_object* v_r_3207_; 
v_res_3206_ = l_Lean_Parser_checkTailWs(v_prev_3205_);
lean_dec(v_prev_3205_);
v_r_3207_ = lean_box(v_res_3206_);
return v_r_3207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn___redArg(lean_object* v_errorMsg_3208_, lean_object* v_s_3209_){
_start:
{
lean_object* v_stxStack_3210_; lean_object* v_prev_3211_; uint8_t v___x_3212_; 
v_stxStack_3210_ = lean_ctor_get(v_s_3209_, 0);
lean_inc_ref(v_stxStack_3210_);
v_prev_3211_ = l___private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone(v_stxStack_3210_);
v___x_3212_ = l_Lean_Parser_checkTailWs(v_prev_3211_);
lean_dec(v_prev_3211_);
if (v___x_3212_ == 0)
{
lean_object* v___x_3213_; 
v___x_3213_ = l_Lean_Parser_ParserState_mkError(v_s_3209_, v_errorMsg_3208_);
return v___x_3213_;
}
else
{
lean_dec_ref(v_errorMsg_3208_);
return v_s_3209_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn(lean_object* v_errorMsg_3214_, lean_object* v_x_3215_, lean_object* v_s_3216_){
_start:
{
lean_object* v___x_3217_; 
v___x_3217_ = l_Lean_Parser_checkWsBeforeFn___redArg(v_errorMsg_3214_, v_s_3216_);
return v___x_3217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBeforeFn___boxed(lean_object* v_errorMsg_3218_, lean_object* v_x_3219_, lean_object* v_s_3220_){
_start:
{
lean_object* v_res_3221_; 
v_res_3221_ = l_Lean_Parser_checkWsBeforeFn(v_errorMsg_3218_, v_x_3219_, v_s_3220_);
lean_dec_ref(v_x_3219_);
return v_res_3221_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkWsBefore(lean_object* v_errorMsg_3222_){
_start:
{
lean_object* v___x_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; 
v___x_3223_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3224_ = lean_alloc_closure((void*)(l_Lean_Parser_checkWsBeforeFn___boxed), 3, 1);
lean_closure_set(v___x_3224_, 0, v_errorMsg_3222_);
v___x_3225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3225_, 0, v___x_3223_);
lean_ctor_set(v___x_3225_, 1, v___x_3224_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1(){
_start:
{
lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; 
v___x_3233_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__1));
v___x_3234_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___closed__2));
v___x_3235_ = l_Lean_addBuiltinDocString(v___x_3233_, v___x_3234_);
return v___x_3235_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1___boxed(lean_object* v_a_3236_){
_start:
{
lean_object* v_res_3237_; 
v_res_3237_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1();
return v_res_3237_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Parser_checkTailLinebreak_spec__0(lean_object* v_msg_3238_){
_start:
{
lean_object* v___x_3239_; lean_object* v___x_3240_; 
v___x_3239_ = l_String_instInhabitedSlice;
v___x_3240_ = lean_panic_fn_borrowed(v___x_3239_, v_msg_3238_);
return v___x_3240_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(lean_object* v_s_3241_, lean_object* v_a_3242_, uint8_t v_b_3243_){
_start:
{
lean_object* v_str_3244_; lean_object* v_startInclusive_3245_; lean_object* v_endExclusive_3246_; lean_object* v___x_3247_; uint8_t v_decide_3248_; 
v_str_3244_ = lean_ctor_get(v_s_3241_, 0);
v_startInclusive_3245_ = lean_ctor_get(v_s_3241_, 1);
v_endExclusive_3246_ = lean_ctor_get(v_s_3241_, 2);
v___x_3247_ = lean_nat_sub(v_endExclusive_3246_, v_startInclusive_3245_);
v_decide_3248_ = lean_nat_dec_eq(v_a_3242_, v___x_3247_);
lean_dec(v___x_3247_);
if (v_decide_3248_ == 0)
{
uint32_t v___x_3249_; lean_object* v___x_3250_; uint32_t v___x_3251_; uint8_t v___x_3252_; 
v___x_3249_ = 10;
v___x_3250_ = lean_nat_add(v_startInclusive_3245_, v_a_3242_);
lean_dec(v_a_3242_);
v___x_3251_ = lean_string_utf8_get_fast(v_str_3244_, v___x_3250_);
v___x_3252_ = lean_uint32_dec_eq(v___x_3251_, v___x_3249_);
if (v___x_3252_ == 0)
{
lean_object* v___x_3253_; lean_object* v___x_3254_; 
v___x_3253_ = lean_string_utf8_next_fast(v_str_3244_, v___x_3250_);
lean_dec(v___x_3250_);
v___x_3254_ = lean_nat_sub(v___x_3253_, v_startInclusive_3245_);
v_a_3242_ = v___x_3254_;
v_b_3243_ = v___x_3252_;
goto _start;
}
else
{
lean_dec(v___x_3250_);
return v___x_3252_;
}
}
else
{
lean_dec(v_a_3242_);
return v_b_3243_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg___boxed(lean_object* v_s_3256_, lean_object* v_a_3257_, lean_object* v_b_3258_){
_start:
{
uint8_t v_b_boxed_3259_; uint8_t v_res_3260_; lean_object* v_r_3261_; 
v_b_boxed_3259_ = lean_unbox(v_b_3258_);
v_res_3260_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(v_s_3256_, v_a_3257_, v_b_boxed_3259_);
lean_dec_ref(v_s_3256_);
v_r_3261_ = lean_box(v_res_3260_);
return v_r_3261_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(lean_object* v_s_3262_){
_start:
{
lean_object* v_searcher_3263_; uint8_t v___x_3264_; uint8_t v___x_3265_; 
v_searcher_3263_ = lean_unsigned_to_nat(0u);
v___x_3264_ = 0;
v___x_3265_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(v_s_3262_, v_searcher_3263_, v___x_3264_);
return v___x_3265_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1___boxed(lean_object* v_s_3266_){
_start:
{
uint8_t v_res_3267_; lean_object* v_r_3268_; 
v_res_3267_ = l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(v_s_3266_);
lean_dec_ref(v_s_3266_);
v_r_3268_ = lean_box(v_res_3267_);
return v_r_3268_;
}
}
static lean_object* _init_l_Lean_Parser_checkTailLinebreak___closed__3(void){
_start:
{
lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; 
v___x_3272_ = ((lean_object*)(l_Lean_Parser_checkTailLinebreak___closed__2));
v___x_3273_ = lean_unsigned_to_nat(14u);
v___x_3274_ = lean_unsigned_to_nat(22u);
v___x_3275_ = ((lean_object*)(l_Lean_Parser_checkTailLinebreak___closed__1));
v___x_3276_ = ((lean_object*)(l_Lean_Parser_checkTailLinebreak___closed__0));
v___x_3277_ = l_mkPanicMessageWithDecl(v___x_3276_, v___x_3275_, v___x_3274_, v___x_3273_, v___x_3272_);
return v___x_3277_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailLinebreak(lean_object* v_prev_3278_){
_start:
{
lean_object* v___x_3283_; 
v___x_3283_ = l_Lean_Syntax_getTailInfo(v_prev_3278_);
if (lean_obj_tag(v___x_3283_) == 0)
{
lean_object* v_trailing_3284_; lean_object* v_str_3285_; lean_object* v_startPos_3286_; lean_object* v_stopPos_3287_; lean_object* v___x_3289_; uint8_t v_isShared_3290_; uint8_t v_isSharedCheck_3298_; 
v_trailing_3284_ = lean_ctor_get(v___x_3283_, 2);
lean_inc_ref(v_trailing_3284_);
lean_dec_ref_known(v___x_3283_, 4);
v_str_3285_ = lean_ctor_get(v_trailing_3284_, 0);
v_startPos_3286_ = lean_ctor_get(v_trailing_3284_, 1);
v_stopPos_3287_ = lean_ctor_get(v_trailing_3284_, 2);
v_isSharedCheck_3298_ = !lean_is_exclusive(v_trailing_3284_);
if (v_isSharedCheck_3298_ == 0)
{
v___x_3289_ = v_trailing_3284_;
v_isShared_3290_ = v_isSharedCheck_3298_;
goto v_resetjp_3288_;
}
else
{
lean_inc(v_stopPos_3287_);
lean_inc(v_startPos_3286_);
lean_inc(v_str_3285_);
lean_dec(v_trailing_3284_);
v___x_3289_ = lean_box(0);
v_isShared_3290_ = v_isSharedCheck_3298_;
goto v_resetjp_3288_;
}
v_resetjp_3288_:
{
uint8_t v___x_3291_; 
v___x_3291_ = lean_string_is_valid_pos(v_str_3285_, v_startPos_3286_);
if (v___x_3291_ == 0)
{
lean_del_object(v___x_3289_);
lean_dec(v_stopPos_3287_);
lean_dec(v_startPos_3286_);
lean_dec_ref(v_str_3285_);
goto v___jp_3279_;
}
else
{
uint8_t v___x_3292_; 
v___x_3292_ = lean_string_is_valid_pos(v_str_3285_, v_stopPos_3287_);
if (v___x_3292_ == 0)
{
lean_del_object(v___x_3289_);
lean_dec(v_stopPos_3287_);
lean_dec(v_startPos_3286_);
lean_dec_ref(v_str_3285_);
goto v___jp_3279_;
}
else
{
uint8_t v___x_3293_; 
v___x_3293_ = lean_nat_dec_le(v_startPos_3286_, v_stopPos_3287_);
if (v___x_3293_ == 0)
{
lean_del_object(v___x_3289_);
lean_dec(v_stopPos_3287_);
lean_dec(v_startPos_3286_);
lean_dec_ref(v_str_3285_);
goto v___jp_3279_;
}
else
{
lean_object* v___x_3295_; 
if (v_isShared_3290_ == 0)
{
v___x_3295_ = v___x_3289_;
goto v_reusejp_3294_;
}
else
{
lean_object* v_reuseFailAlloc_3297_; 
v_reuseFailAlloc_3297_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3297_, 0, v_str_3285_);
lean_ctor_set(v_reuseFailAlloc_3297_, 1, v_startPos_3286_);
lean_ctor_set(v_reuseFailAlloc_3297_, 2, v_stopPos_3287_);
v___x_3295_ = v_reuseFailAlloc_3297_;
goto v_reusejp_3294_;
}
v_reusejp_3294_:
{
uint8_t v___x_3296_; 
v___x_3296_ = l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(v___x_3295_);
lean_dec_ref(v___x_3295_);
return v___x_3296_;
}
}
}
}
}
}
else
{
uint8_t v___x_3299_; 
lean_dec(v___x_3283_);
v___x_3299_ = 0;
return v___x_3299_;
}
v___jp_3279_:
{
lean_object* v___x_3280_; lean_object* v___x_3281_; uint8_t v___x_3282_; 
v___x_3280_ = lean_obj_once(&l_Lean_Parser_checkTailLinebreak___closed__3, &l_Lean_Parser_checkTailLinebreak___closed__3_once, _init_l_Lean_Parser_checkTailLinebreak___closed__3);
v___x_3281_ = l_panic___at___00Lean_Parser_checkTailLinebreak_spec__0(v___x_3280_);
v___x_3282_ = l_String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1(v___x_3281_);
lean_dec_ref(v___x_3281_);
return v___x_3282_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailLinebreak___boxed(lean_object* v_prev_3300_){
_start:
{
uint8_t v_res_3301_; lean_object* v_r_3302_; 
v_res_3301_ = l_Lean_Parser_checkTailLinebreak(v_prev_3300_);
lean_dec(v_prev_3300_);
v_r_3302_ = lean_box(v_res_3301_);
return v_r_3302_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1(lean_object* v_s_3303_, lean_object* v_inst_3304_, lean_object* v_R_3305_, lean_object* v_a_3306_, uint8_t v_b_3307_, lean_object* v_c_3308_){
_start:
{
uint8_t v___x_3309_; 
v___x_3309_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___redArg(v_s_3303_, v_a_3306_, v_b_3307_);
return v___x_3309_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1___boxed(lean_object* v_s_3310_, lean_object* v_inst_3311_, lean_object* v_R_3312_, lean_object* v_a_3313_, lean_object* v_b_3314_, lean_object* v_c_3315_){
_start:
{
uint8_t v_b_boxed_3316_; uint8_t v_res_3317_; lean_object* v_r_3318_; 
v_b_boxed_3316_ = lean_unbox(v_b_3314_);
v_res_3317_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Parser_checkTailLinebreak_spec__1_spec__1(v_s_3310_, v_inst_3311_, v_R_3312_, v_a_3313_, v_b_boxed_3316_, v_c_3315_);
lean_dec_ref(v_s_3310_);
v_r_3318_ = lean_box(v_res_3317_);
return v_r_3318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn___redArg(lean_object* v_errorMsg_3319_, lean_object* v_s_3320_){
_start:
{
lean_object* v_stxStack_3321_; lean_object* v_prev_3322_; uint8_t v___x_3323_; 
v_stxStack_3321_ = lean_ctor_get(v_s_3320_, 0);
v_prev_3322_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3321_);
v___x_3323_ = l_Lean_Parser_checkTailLinebreak(v_prev_3322_);
lean_dec(v_prev_3322_);
if (v___x_3323_ == 0)
{
lean_object* v___x_3324_; 
v___x_3324_ = l_Lean_Parser_ParserState_mkError(v_s_3320_, v_errorMsg_3319_);
return v___x_3324_;
}
else
{
lean_dec_ref(v_errorMsg_3319_);
return v_s_3320_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn(lean_object* v_errorMsg_3325_, lean_object* v_x_3326_, lean_object* v_s_3327_){
_start:
{
lean_object* v___x_3328_; 
v___x_3328_ = l_Lean_Parser_checkLinebreakBeforeFn___redArg(v_errorMsg_3325_, v_s_3327_);
return v___x_3328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBeforeFn___boxed(lean_object* v_errorMsg_3329_, lean_object* v_x_3330_, lean_object* v_s_3331_){
_start:
{
lean_object* v_res_3332_; 
v_res_3332_ = l_Lean_Parser_checkLinebreakBeforeFn(v_errorMsg_3329_, v_x_3330_, v_s_3331_);
lean_dec_ref(v_x_3330_);
return v_res_3332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLinebreakBefore(lean_object* v_errorMsg_3333_){
_start:
{
lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; 
v___x_3334_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3335_ = lean_alloc_closure((void*)(l_Lean_Parser_checkLinebreakBeforeFn___boxed), 3, 1);
lean_closure_set(v___x_3335_, 0, v_errorMsg_3333_);
v___x_3336_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3336_, 0, v___x_3334_);
lean_ctor_set(v___x_3336_, 1, v___x_3335_);
return v___x_3336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1(){
_start:
{
lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; 
v___x_3344_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__1));
v___x_3345_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___closed__2));
v___x_3346_ = l_Lean_addBuiltinDocString(v___x_3344_, v___x_3345_);
return v___x_3346_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1___boxed(lean_object* v_a_3347_){
_start:
{
lean_object* v_res_3348_; 
v_res_3348_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1();
return v_res_3348_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_checkTailNoWs(lean_object* v_prev_3349_){
_start:
{
lean_object* v___x_3350_; 
v___x_3350_ = l_Lean_Syntax_getTailInfo(v_prev_3349_);
if (lean_obj_tag(v___x_3350_) == 0)
{
lean_object* v_trailing_3351_; lean_object* v_startPos_3352_; lean_object* v_stopPos_3353_; uint8_t v_decide_3354_; 
v_trailing_3351_ = lean_ctor_get(v___x_3350_, 2);
lean_inc_ref(v_trailing_3351_);
lean_dec_ref_known(v___x_3350_, 4);
v_startPos_3352_ = lean_ctor_get(v_trailing_3351_, 1);
lean_inc(v_startPos_3352_);
v_stopPos_3353_ = lean_ctor_get(v_trailing_3351_, 2);
lean_inc(v_stopPos_3353_);
lean_dec_ref(v_trailing_3351_);
v_decide_3354_ = lean_nat_dec_eq(v_stopPos_3353_, v_startPos_3352_);
lean_dec(v_startPos_3352_);
lean_dec(v_stopPos_3353_);
return v_decide_3354_;
}
else
{
uint8_t v___x_3355_; 
lean_dec(v___x_3350_);
v___x_3355_ = 0;
return v___x_3355_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkTailNoWs___boxed(lean_object* v_prev_3356_){
_start:
{
uint8_t v_res_3357_; lean_object* v_r_3358_; 
v_res_3357_ = l_Lean_Parser_checkTailNoWs(v_prev_3356_);
lean_dec(v_prev_3356_);
v_r_3358_ = lean_box(v_res_3357_);
return v_r_3358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn___redArg(lean_object* v_errorMsg_3359_, lean_object* v_s_3360_){
_start:
{
lean_object* v_stxStack_3361_; lean_object* v_prev_3362_; uint8_t v___x_3363_; 
v_stxStack_3361_ = lean_ctor_get(v_s_3360_, 0);
lean_inc_ref(v_stxStack_3361_);
v_prev_3362_ = l___private_Lean_Parser_Basic_0__Lean_Parser_pickNonNone(v_stxStack_3361_);
v___x_3363_ = l_Lean_Parser_checkTailNoWs(v_prev_3362_);
lean_dec(v_prev_3362_);
if (v___x_3363_ == 0)
{
lean_object* v___x_3364_; 
v___x_3364_ = l_Lean_Parser_ParserState_mkError(v_s_3360_, v_errorMsg_3359_);
return v___x_3364_;
}
else
{
lean_dec_ref(v_errorMsg_3359_);
return v_s_3360_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn(lean_object* v_errorMsg_3365_, lean_object* v_x_3366_, lean_object* v_s_3367_){
_start:
{
lean_object* v___x_3368_; 
v___x_3368_ = l_Lean_Parser_checkNoWsBeforeFn___redArg(v_errorMsg_3365_, v_s_3367_);
return v___x_3368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBeforeFn___boxed(lean_object* v_errorMsg_3369_, lean_object* v_x_3370_, lean_object* v_s_3371_){
_start:
{
lean_object* v_res_3372_; 
v_res_3372_ = l_Lean_Parser_checkNoWsBeforeFn(v_errorMsg_3369_, v_x_3370_, v_s_3371_);
lean_dec_ref(v_x_3370_);
return v_res_3372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoWsBefore(lean_object* v_errorMsg_3373_){
_start:
{
lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; 
v___x_3374_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3375_ = lean_alloc_closure((void*)(l_Lean_Parser_checkNoWsBeforeFn___boxed), 3, 1);
lean_closure_set(v___x_3375_, 0, v_errorMsg_3373_);
v___x_3376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3376_, 0, v___x_3374_);
lean_ctor_set(v___x_3376_, 1, v___x_3375_);
return v___x_3376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1(){
_start:
{
lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; 
v___x_3384_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__1));
v___x_3385_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___closed__2));
v___x_3386_ = l_Lean_addBuiltinDocString(v___x_3384_, v___x_3385_);
return v___x_3386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1___boxed(lean_object* v_a_3387_){
_start:
{
lean_object* v_res_3388_; 
v_res_3388_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1();
return v_res_3388_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_unicodeSymbolFnAux___lam__0(lean_object* v_sym_3389_, lean_object* v_asciiSym_3390_, lean_object* v_s_3391_){
_start:
{
uint8_t v___x_3392_; 
v___x_3392_ = lean_string_dec_eq(v_s_3391_, v_sym_3389_);
if (v___x_3392_ == 0)
{
uint8_t v___x_3393_; 
v___x_3393_ = lean_string_dec_eq(v_s_3391_, v_asciiSym_3390_);
return v___x_3393_;
}
else
{
return v___x_3392_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFnAux___lam__0___boxed(lean_object* v_sym_3394_, lean_object* v_asciiSym_3395_, lean_object* v_s_3396_){
_start:
{
uint8_t v_res_3397_; lean_object* v_r_3398_; 
v_res_3397_ = l_Lean_Parser_unicodeSymbolFnAux___lam__0(v_sym_3394_, v_asciiSym_3395_, v_s_3396_);
lean_dec_ref(v_s_3396_);
lean_dec_ref(v_asciiSym_3395_);
lean_dec_ref(v_sym_3394_);
v_r_3398_ = lean_box(v_res_3397_);
return v_r_3398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFnAux(lean_object* v_sym_3399_, lean_object* v_asciiSym_3400_, lean_object* v_expected_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_){
_start:
{
lean_object* v___f_3404_; lean_object* v___x_3405_; 
v___f_3404_ = lean_alloc_closure((void*)(l_Lean_Parser_unicodeSymbolFnAux___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3404_, 0, v_sym_3399_);
lean_closure_set(v___f_3404_, 1, v_asciiSym_3400_);
v___x_3405_ = l_Lean_Parser_satisfySymbolFn(v___f_3404_, v_expected_3401_, v_a_3402_, v_a_3403_);
return v___x_3405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolInfo___lam__0(lean_object* v_asciiSym_3406_, lean_object* v_sym_3407_, lean_object* v_tks_3408_){
_start:
{
lean_object* v___x_3409_; lean_object* v___x_3410_; 
v___x_3409_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3409_, 0, v_asciiSym_3406_);
lean_ctor_set(v___x_3409_, 1, v_tks_3408_);
v___x_3410_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3410_, 0, v_sym_3407_);
lean_ctor_set(v___x_3410_, 1, v___x_3409_);
return v___x_3410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolInfo(lean_object* v_sym_3411_, lean_object* v_asciiSym_3412_){
_start:
{
lean_object* v___f_3413_; lean_object* v___f_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; 
lean_inc_ref(v_sym_3411_);
lean_inc_ref(v_asciiSym_3412_);
v___f_3413_ = lean_alloc_closure((void*)(l_Lean_Parser_unicodeSymbolInfo___lam__0), 3, 2);
lean_closure_set(v___f_3413_, 0, v_asciiSym_3412_);
lean_closure_set(v___f_3413_, 1, v_sym_3411_);
v___f_3414_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
v___x_3415_ = lean_box(0);
v___x_3416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3416_, 0, v_asciiSym_3412_);
lean_ctor_set(v___x_3416_, 1, v___x_3415_);
v___x_3417_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3417_, 0, v_sym_3411_);
lean_ctor_set(v___x_3417_, 1, v___x_3416_);
v___x_3418_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3418_, 0, v___x_3417_);
v___x_3419_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3419_, 0, v___f_3413_);
lean_ctor_set(v___x_3419_, 1, v___f_3414_);
lean_ctor_set(v___x_3419_, 2, v___x_3418_);
return v___x_3419_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolFn(lean_object* v_sym_3421_, lean_object* v_asciiSym_3422_, lean_object* v_a_3423_, lean_object* v_a_3424_){
_start:
{
lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; 
v___x_3425_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3426_ = lean_string_append(v___x_3425_, v_sym_3421_);
v___x_3427_ = ((lean_object*)(l_Lean_Parser_unicodeSymbolFn___closed__0));
v___x_3428_ = lean_string_append(v___x_3426_, v___x_3427_);
v___x_3429_ = lean_string_append(v___x_3428_, v_asciiSym_3422_);
v___x_3430_ = lean_string_append(v___x_3429_, v___x_3425_);
v___x_3431_ = lean_box(0);
v___x_3432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3432_, 0, v___x_3430_);
lean_ctor_set(v___x_3432_, 1, v___x_3431_);
v___x_3433_ = l_Lean_Parser_unicodeSymbolFnAux(v_sym_3421_, v_asciiSym_3422_, v___x_3432_, v_a_3423_, v_a_3424_);
return v___x_3433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(lean_object* v_sym_3434_, lean_object* v_asciiSym_3435_){
_start:
{
lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v_str_3440_; lean_object* v_startInclusive_3441_; lean_object* v_endExclusive_3442_; lean_object* v___x_3444_; uint8_t v_isShared_3445_; uint8_t v_isSharedCheck_3459_; 
v___x_3436_ = lean_unsigned_to_nat(0u);
v___x_3437_ = lean_string_utf8_byte_size(v_sym_3434_);
v___x_3438_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3438_, 0, v_sym_3434_);
lean_ctor_set(v___x_3438_, 1, v___x_3436_);
lean_ctor_set(v___x_3438_, 2, v___x_3437_);
v___x_3439_ = l_String_Slice_trimAscii(v___x_3438_);
v_str_3440_ = lean_ctor_get(v___x_3439_, 0);
v_startInclusive_3441_ = lean_ctor_get(v___x_3439_, 1);
v_endExclusive_3442_ = lean_ctor_get(v___x_3439_, 2);
v_isSharedCheck_3459_ = !lean_is_exclusive(v___x_3439_);
if (v_isSharedCheck_3459_ == 0)
{
v___x_3444_ = v___x_3439_;
v_isShared_3445_ = v_isSharedCheck_3459_;
goto v_resetjp_3443_;
}
else
{
lean_inc(v_endExclusive_3442_);
lean_inc(v_startInclusive_3441_);
lean_inc(v_str_3440_);
lean_dec(v___x_3439_);
v___x_3444_ = lean_box(0);
v_isShared_3445_ = v_isSharedCheck_3459_;
goto v_resetjp_3443_;
}
v_resetjp_3443_:
{
lean_object* v___x_3446_; lean_object* v___x_3448_; 
v___x_3446_ = lean_string_utf8_byte_size(v_asciiSym_3435_);
if (v_isShared_3445_ == 0)
{
lean_ctor_set(v___x_3444_, 2, v___x_3446_);
lean_ctor_set(v___x_3444_, 1, v___x_3436_);
lean_ctor_set(v___x_3444_, 0, v_asciiSym_3435_);
v___x_3448_ = v___x_3444_;
goto v_reusejp_3447_;
}
else
{
lean_object* v_reuseFailAlloc_3458_; 
v_reuseFailAlloc_3458_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3458_, 0, v_asciiSym_3435_);
lean_ctor_set(v_reuseFailAlloc_3458_, 1, v___x_3436_);
lean_ctor_set(v_reuseFailAlloc_3458_, 2, v___x_3446_);
v___x_3448_ = v_reuseFailAlloc_3458_;
goto v_reusejp_3447_;
}
v_reusejp_3447_:
{
lean_object* v___x_3449_; lean_object* v_str_3450_; lean_object* v_startInclusive_3451_; lean_object* v_endExclusive_3452_; lean_object* v_sym_3453_; lean_object* v_asciiSym_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; 
v___x_3449_ = l_String_Slice_trimAscii(v___x_3448_);
v_str_3450_ = lean_ctor_get(v___x_3449_, 0);
lean_inc_ref(v_str_3450_);
v_startInclusive_3451_ = lean_ctor_get(v___x_3449_, 1);
lean_inc(v_startInclusive_3451_);
v_endExclusive_3452_ = lean_ctor_get(v___x_3449_, 2);
lean_inc(v_endExclusive_3452_);
lean_dec_ref(v___x_3449_);
v_sym_3453_ = lean_string_utf8_extract_fast(v_str_3440_, v_startInclusive_3441_, v_endExclusive_3442_);
lean_dec(v_endExclusive_3442_);
lean_dec(v_startInclusive_3441_);
lean_dec_ref(v_str_3440_);
v_asciiSym_3454_ = lean_string_utf8_extract_fast(v_str_3450_, v_startInclusive_3451_, v_endExclusive_3452_);
lean_dec(v_endExclusive_3452_);
lean_dec(v_startInclusive_3451_);
lean_dec_ref(v_str_3450_);
lean_inc_ref(v_asciiSym_3454_);
lean_inc_ref(v_sym_3453_);
v___x_3455_ = l_Lean_Parser_unicodeSymbolInfo(v_sym_3453_, v_asciiSym_3454_);
v___x_3456_ = lean_alloc_closure((void*)(l_Lean_Parser_unicodeSymbolFn), 4, 2);
lean_closure_set(v___x_3456_, 0, v_sym_3453_);
lean_closure_set(v___x_3456_, 1, v_asciiSym_3454_);
v___x_3457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3457_, 0, v___x_3455_);
lean_ctor_set(v___x_3457_, 1, v___x_3456_);
return v___x_3457_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot(lean_object* v_sym_3460_, lean_object* v_asciiSym_3461_, uint8_t v_preserveForPP_3462_){
_start:
{
lean_object* v___x_3463_; 
v___x_3463_ = l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(v_sym_3460_, v_asciiSym_3461_);
return v___x_3463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbolNoAntiquot___boxed(lean_object* v_sym_3464_, lean_object* v_asciiSym_3465_, lean_object* v_preserveForPP_3466_){
_start:
{
uint8_t v_preserveForPP_boxed_3467_; lean_object* v_res_3468_; 
v_preserveForPP_boxed_3467_ = lean_unbox(v_preserveForPP_3466_);
v_res_3468_ = l_Lean_Parser_unicodeSymbolNoAntiquot(v_sym_3464_, v_asciiSym_3465_, v_preserveForPP_boxed_3467_);
return v_res_3468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAtomicInfo(lean_object* v_k_3469_){
_start:
{
lean_object* v___f_3470_; lean_object* v___f_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; 
v___f_3470_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__0));
v___f_3471_ = ((lean_object*)(l_Lean_Parser_epsilonInfo___closed__1));
v___x_3472_ = lean_box(0);
v___x_3473_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3473_, 0, v_k_3469_);
lean_ctor_set(v___x_3473_, 1, v___x_3472_);
v___x_3474_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3474_, 0, v___x_3473_);
v___x_3475_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3475_, 0, v___f_3470_);
lean_ctor_set(v___x_3475_, 1, v___f_3471_);
lean_ctor_set(v___x_3475_, 2, v___x_3474_);
return v___x_3475_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_expectTokenFn(lean_object* v_k_3476_, lean_object* v_desc_3477_, lean_object* v_c_3478_, lean_object* v_s_3479_){
_start:
{
lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v_s_3482_; lean_object* v_stxStack_3483_; lean_object* v_errorMsg_3484_; lean_object* v___x_3485_; uint8_t v___x_3486_; 
v___x_3480_ = lean_box(0);
lean_inc_ref(v_desc_3477_);
v___x_3481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3481_, 0, v_desc_3477_);
lean_ctor_set(v___x_3481_, 1, v___x_3480_);
v_s_3482_ = l_Lean_Parser_tokenFn(v___x_3481_, v_c_3478_, v_s_3479_);
v_stxStack_3483_ = lean_ctor_get(v_s_3482_, 0);
v_errorMsg_3484_ = lean_ctor_get(v_s_3482_, 4);
v___x_3485_ = lean_box(0);
v___x_3486_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3484_, v___x_3485_);
if (v___x_3486_ == 0)
{
lean_dec_ref(v_desc_3477_);
return v_s_3482_;
}
else
{
lean_object* v___x_3487_; uint8_t v___x_3488_; 
v___x_3487_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3483_);
v___x_3488_ = l_Lean_Syntax_isOfKind(v___x_3487_, v_k_3476_);
if (v___x_3488_ == 0)
{
lean_object* v___x_3489_; lean_object* v___x_3490_; 
v___x_3489_ = lean_unsigned_to_nat(0u);
v___x_3490_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3482_, v_desc_3477_, v___x_3489_);
return v___x_3490_;
}
else
{
lean_dec_ref(v_desc_3477_);
return v_s_3482_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_expectTokenFn___boxed(lean_object* v_k_3491_, lean_object* v_desc_3492_, lean_object* v_c_3493_, lean_object* v_s_3494_){
_start:
{
lean_object* v_res_3495_; 
v_res_3495_ = l_Lean_Parser_expectTokenFn(v_k_3491_, v_desc_3492_, v_c_3493_, v_s_3494_);
lean_dec(v_k_3491_);
return v_res_3495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_numLitFn(lean_object* v_a_3496_, lean_object* v_a_3497_){
_start:
{
lean_object* v___x_3498_; lean_object* v___x_3499_; lean_object* v___x_3500_; 
v___x_3498_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__1));
v___x_3499_ = ((lean_object*)(l_Lean_Parser_numberFnAux___closed__0));
v___x_3500_ = l_Lean_Parser_expectTokenFn(v___x_3498_, v___x_3499_, v_a_3496_, v_a_3497_);
return v___x_3500_;
}
}
static lean_object* _init_l_Lean_Parser_numLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3501_; lean_object* v___x_3502_; 
v___x_3501_ = ((lean_object*)(l_Lean_Parser_decimalNumberFn___closed__0));
v___x_3502_ = l_Lean_Parser_mkAtomicInfo(v___x_3501_);
return v___x_3502_;
}
}
static lean_object* _init_l_Lean_Parser_numLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; 
v___x_3503_ = lean_alloc_closure((void*)(l_Lean_Parser_numLitFn), 2, 0);
v___x_3504_ = lean_obj_once(&l_Lean_Parser_numLitNoAntiquot___closed__0, &l_Lean_Parser_numLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_numLitNoAntiquot___closed__0);
v___x_3505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3505_, 0, v___x_3504_);
lean_ctor_set(v___x_3505_, 1, v___x_3503_);
return v___x_3505_;
}
}
static lean_object* _init_l_Lean_Parser_numLitNoAntiquot(void){
_start:
{
lean_object* v___x_3506_; 
v___x_3506_ = lean_obj_once(&l_Lean_Parser_numLitNoAntiquot___closed__1, &l_Lean_Parser_numLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_numLitNoAntiquot___closed__1);
return v___x_3506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hexnumFn(lean_object* v_ctx_3510_, lean_object* v_s_3511_){
_start:
{
lean_object* v_pos_3512_; uint8_t v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; 
v_pos_3512_ = lean_ctor_get(v_s_3511_, 2);
lean_inc(v_pos_3512_);
v___x_3513_ = 1;
v___x_3514_ = ((lean_object*)(l_Lean_Parser_hexnumFn___closed__1));
v___x_3515_ = l_Lean_Parser_hexNumberFn(v_pos_3512_, v___x_3513_, v___x_3514_, v_ctx_3510_, v_s_3511_);
return v___x_3515_;
}
}
static lean_object* _init_l_Lean_Parser_hexnumNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3516_; lean_object* v___x_3517_; 
v___x_3516_ = ((lean_object*)(l_Lean_Parser_hexnumFn___closed__0));
v___x_3517_ = l_Lean_Parser_mkAtomicInfo(v___x_3516_);
return v___x_3517_;
}
}
static lean_object* _init_l_Lean_Parser_hexnumNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; 
v___x_3518_ = lean_alloc_closure((void*)(l_Lean_Parser_hexnumFn), 2, 0);
v___x_3519_ = lean_obj_once(&l_Lean_Parser_hexnumNoAntiquot___closed__0, &l_Lean_Parser_hexnumNoAntiquot___closed__0_once, _init_l_Lean_Parser_hexnumNoAntiquot___closed__0);
v___x_3520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3520_, 0, v___x_3519_);
lean_ctor_set(v___x_3520_, 1, v___x_3518_);
return v___x_3520_;
}
}
static lean_object* _init_l_Lean_Parser_hexnumNoAntiquot(void){
_start:
{
lean_object* v___x_3521_; 
v___x_3521_ = lean_obj_once(&l_Lean_Parser_hexnumNoAntiquot___closed__1, &l_Lean_Parser_hexnumNoAntiquot___closed__1_once, _init_l_Lean_Parser_hexnumNoAntiquot___closed__1);
return v___x_3521_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_scientificLitFn(lean_object* v_a_3523_, lean_object* v_a_3524_){
_start:
{
lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; 
v___x_3525_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__1));
v___x_3526_ = ((lean_object*)(l_Lean_Parser_scientificLitFn___closed__0));
v___x_3527_ = l_Lean_Parser_expectTokenFn(v___x_3525_, v___x_3526_, v_a_3523_, v_a_3524_);
return v___x_3527_;
}
}
static lean_object* _init_l_Lean_Parser_scientificLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3528_; lean_object* v___x_3529_; 
v___x_3528_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseScientific___closed__0));
v___x_3529_ = l_Lean_Parser_mkAtomicInfo(v___x_3528_);
return v___x_3529_;
}
}
static lean_object* _init_l_Lean_Parser_scientificLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; 
v___x_3530_ = lean_alloc_closure((void*)(l_Lean_Parser_scientificLitFn), 2, 0);
v___x_3531_ = lean_obj_once(&l_Lean_Parser_scientificLitNoAntiquot___closed__0, &l_Lean_Parser_scientificLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_scientificLitNoAntiquot___closed__0);
v___x_3532_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3532_, 0, v___x_3531_);
lean_ctor_set(v___x_3532_, 1, v___x_3530_);
return v___x_3532_;
}
}
static lean_object* _init_l_Lean_Parser_scientificLitNoAntiquot(void){
_start:
{
lean_object* v___x_3533_; 
v___x_3533_ = lean_obj_once(&l_Lean_Parser_scientificLitNoAntiquot___closed__1, &l_Lean_Parser_scientificLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_scientificLitNoAntiquot___closed__1);
return v___x_3533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_strLitFn(lean_object* v_a_3535_, lean_object* v_a_3536_){
_start:
{
lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; 
v___x_3537_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__1));
v___x_3538_ = ((lean_object*)(l_Lean_Parser_strLitFn___closed__0));
v___x_3539_ = l_Lean_Parser_expectTokenFn(v___x_3537_, v___x_3538_, v_a_3535_, v_a_3536_);
return v___x_3539_;
}
}
static lean_object* _init_l_Lean_Parser_strLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3540_; lean_object* v___x_3541_; 
v___x_3540_ = ((lean_object*)(l_Lean_Parser_strLitFnAux___closed__0));
v___x_3541_ = l_Lean_Parser_mkAtomicInfo(v___x_3540_);
return v___x_3541_;
}
}
static lean_object* _init_l_Lean_Parser_strLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; 
v___x_3542_ = lean_alloc_closure((void*)(l_Lean_Parser_strLitFn), 2, 0);
v___x_3543_ = lean_obj_once(&l_Lean_Parser_strLitNoAntiquot___closed__0, &l_Lean_Parser_strLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_strLitNoAntiquot___closed__0);
v___x_3544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3544_, 0, v___x_3543_);
lean_ctor_set(v___x_3544_, 1, v___x_3542_);
return v___x_3544_;
}
}
static lean_object* _init_l_Lean_Parser_strLitNoAntiquot(void){
_start:
{
lean_object* v___x_3545_; 
v___x_3545_ = lean_obj_once(&l_Lean_Parser_strLitNoAntiquot___closed__1, &l_Lean_Parser_strLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_strLitNoAntiquot___closed__1);
return v___x_3545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_charLitFn(lean_object* v_a_3547_, lean_object* v_a_3548_){
_start:
{
lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; 
v___x_3549_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__2));
v___x_3550_ = ((lean_object*)(l_Lean_Parser_charLitFn___closed__0));
v___x_3551_ = l_Lean_Parser_expectTokenFn(v___x_3549_, v___x_3550_, v_a_3547_, v_a_3548_);
return v___x_3551_;
}
}
static lean_object* _init_l_Lean_Parser_charLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3552_; lean_object* v___x_3553_; 
v___x_3552_ = ((lean_object*)(l_Lean_Parser_charLitFnAux___closed__1));
v___x_3553_ = l_Lean_Parser_mkAtomicInfo(v___x_3552_);
return v___x_3553_;
}
}
static lean_object* _init_l_Lean_Parser_charLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; 
v___x_3554_ = lean_alloc_closure((void*)(l_Lean_Parser_charLitFn), 2, 0);
v___x_3555_ = lean_obj_once(&l_Lean_Parser_charLitNoAntiquot___closed__0, &l_Lean_Parser_charLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_charLitNoAntiquot___closed__0);
v___x_3556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3556_, 0, v___x_3555_);
lean_ctor_set(v___x_3556_, 1, v___x_3554_);
return v___x_3556_;
}
}
static lean_object* _init_l_Lean_Parser_charLitNoAntiquot(void){
_start:
{
lean_object* v___x_3557_; 
v___x_3557_ = lean_obj_once(&l_Lean_Parser_charLitNoAntiquot___closed__1, &l_Lean_Parser_charLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_charLitNoAntiquot___closed__1);
return v___x_3557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_byteStrLitFn(lean_object* v_a_3559_, lean_object* v_a_3560_){
_start:
{
lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; 
v___x_3561_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__3));
v___x_3562_ = ((lean_object*)(l_Lean_Parser_byteStrLitFn___closed__0));
v___x_3563_ = l_Lean_Parser_expectTokenFn(v___x_3561_, v___x_3562_, v_a_3559_, v_a_3560_);
return v___x_3563_;
}
}
static lean_object* _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3564_; lean_object* v___x_3565_; 
v___x_3564_ = ((lean_object*)(l_Lean_Parser_byteStrLitFnAux___closed__2));
v___x_3565_ = l_Lean_Parser_mkAtomicInfo(v___x_3564_);
return v___x_3565_;
}
}
static lean_object* _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
v___x_3566_ = lean_alloc_closure((void*)(l_Lean_Parser_byteStrLitFn), 2, 0);
v___x_3567_ = lean_obj_once(&l_Lean_Parser_byteStrLitNoAntiquot___closed__0, &l_Lean_Parser_byteStrLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__0);
v___x_3568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3568_, 0, v___x_3567_);
lean_ctor_set(v___x_3568_, 1, v___x_3566_);
return v___x_3568_;
}
}
static lean_object* _init_l_Lean_Parser_byteStrLitNoAntiquot(void){
_start:
{
lean_object* v___x_3569_; 
v___x_3569_ = lean_obj_once(&l_Lean_Parser_byteStrLitNoAntiquot___closed__1, &l_Lean_Parser_byteStrLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_byteStrLitNoAntiquot___closed__1);
return v___x_3569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nameLitFn(lean_object* v_a_3574_, lean_object* v_a_3575_){
_start:
{
lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; 
v___x_3576_ = ((lean_object*)(l_Lean_Parser_nameLitFn___closed__1));
v___x_3577_ = ((lean_object*)(l_Lean_Parser_nameLitFn___closed__2));
v___x_3578_ = l_Lean_Parser_expectTokenFn(v___x_3576_, v___x_3577_, v_a_3574_, v_a_3575_);
return v___x_3578_;
}
}
static lean_object* _init_l_Lean_Parser_nameLitNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3579_; lean_object* v___x_3580_; 
v___x_3579_ = ((lean_object*)(l_Lean_Parser_nameLitFn___closed__0));
v___x_3580_ = l_Lean_Parser_mkAtomicInfo(v___x_3579_);
return v___x_3580_;
}
}
static lean_object* _init_l_Lean_Parser_nameLitNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; 
v___x_3581_ = lean_alloc_closure((void*)(l_Lean_Parser_nameLitFn), 2, 0);
v___x_3582_ = lean_obj_once(&l_Lean_Parser_nameLitNoAntiquot___closed__0, &l_Lean_Parser_nameLitNoAntiquot___closed__0_once, _init_l_Lean_Parser_nameLitNoAntiquot___closed__0);
v___x_3583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3583_, 0, v___x_3582_);
lean_ctor_set(v___x_3583_, 1, v___x_3581_);
return v___x_3583_;
}
}
static lean_object* _init_l_Lean_Parser_nameLitNoAntiquot(void){
_start:
{
lean_object* v___x_3584_; 
v___x_3584_ = lean_obj_once(&l_Lean_Parser_nameLitNoAntiquot___closed__1, &l_Lean_Parser_nameLitNoAntiquot___closed__1_once, _init_l_Lean_Parser_nameLitNoAntiquot___closed__1);
return v___x_3584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identFn(lean_object* v_c_3588_, lean_object* v_s_3589_){
_start:
{
lean_object* v_toCacheableParserContext_3590_; lean_object* v_forbiddenTks_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; uint8_t v___x_3594_; 
v_toCacheableParserContext_3590_ = lean_ctor_get(v_c_3588_, 2);
v_forbiddenTks_3591_ = lean_ctor_get(v_toCacheableParserContext_3590_, 3);
v___x_3592_ = lean_array_get_size(v_forbiddenTks_3591_);
v___x_3593_ = lean_unsigned_to_nat(0u);
v___x_3594_ = lean_nat_dec_eq(v___x_3592_, v___x_3593_);
if (v___x_3594_ == 0)
{
lean_object* v_pos_3595_; lean_object* v_iniSz_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v_s_3599_; lean_object* v_stxStack_3600_; lean_object* v_errorMsg_3601_; lean_object* v___x_3602_; uint8_t v___x_3603_; 
lean_inc_ref(v_forbiddenTks_3591_);
v_pos_3595_ = lean_ctor_get(v_s_3589_, 2);
lean_inc(v_pos_3595_);
v_iniSz_3596_ = l_Lean_Parser_ParserState_stackSize(v_s_3589_);
v___x_3597_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v___x_3598_ = ((lean_object*)(l_Lean_Parser_identFn___closed__1));
v_s_3599_ = l_Lean_Parser_expectTokenFn(v___x_3597_, v___x_3598_, v_c_3588_, v_s_3589_);
v_stxStack_3600_ = lean_ctor_get(v_s_3599_, 0);
v_errorMsg_3601_ = lean_ctor_get(v_s_3599_, 4);
v___x_3602_ = lean_box(0);
v___x_3603_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3601_, v___x_3602_);
if (v___x_3603_ == 0)
{
lean_dec(v_iniSz_3596_);
lean_dec(v_pos_3595_);
lean_dec_ref(v_forbiddenTks_3591_);
return v_s_3599_;
}
else
{
lean_object* v___x_3604_; 
v___x_3604_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3600_);
if (lean_obj_tag(v___x_3604_) == 3)
{
lean_object* v_rawVal_3605_; lean_object* v_str_3606_; lean_object* v_startPos_3607_; lean_object* v_stopPos_3608_; lean_object* v___x_3609_; uint8_t v___x_3610_; 
v_rawVal_3605_ = lean_ctor_get(v___x_3604_, 1);
lean_inc_ref(v_rawVal_3605_);
lean_dec_ref_known(v___x_3604_, 4);
v_str_3606_ = lean_ctor_get(v_rawVal_3605_, 0);
lean_inc_ref(v_str_3606_);
v_startPos_3607_ = lean_ctor_get(v_rawVal_3605_, 1);
lean_inc(v_startPos_3607_);
v_stopPos_3608_ = lean_ctor_get(v_rawVal_3605_, 2);
lean_inc(v_stopPos_3608_);
lean_dec_ref(v_rawVal_3605_);
v___x_3609_ = lean_string_utf8_extract(v_str_3606_, v_startPos_3607_, v_stopPos_3608_);
lean_dec(v_stopPos_3608_);
lean_dec(v_startPos_3607_);
lean_dec_ref(v_str_3606_);
v___x_3610_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_forbiddenTks_3591_, v___x_3609_);
lean_dec_ref(v___x_3609_);
lean_dec_ref(v_forbiddenTks_3591_);
if (v___x_3610_ == 0)
{
lean_dec(v_iniSz_3596_);
lean_dec(v_pos_3595_);
return v_s_3599_;
}
else
{
lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; 
v___x_3611_ = ((lean_object*)(l_Lean_Parser_mkTokenAndFixPos___closed__1));
v___x_3612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3612_, 0, v_iniSz_3596_);
v___x_3613_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_3599_, v___x_3611_, v_pos_3595_, v___x_3612_);
lean_dec_ref_known(v___x_3612_, 1);
return v___x_3613_;
}
}
else
{
lean_dec(v___x_3604_);
lean_dec(v_iniSz_3596_);
lean_dec(v_pos_3595_);
lean_dec_ref(v_forbiddenTks_3591_);
return v_s_3599_;
}
}
}
else
{
lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; 
v___x_3614_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v___x_3615_ = ((lean_object*)(l_Lean_Parser_identFn___closed__1));
v___x_3616_ = l_Lean_Parser_expectTokenFn(v___x_3614_, v___x_3615_, v_c_3588_, v_s_3589_);
return v___x_3616_;
}
}
}
static lean_object* _init_l_Lean_Parser_identNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3617_; lean_object* v___x_3618_; 
v___x_3617_ = ((lean_object*)(l_Lean_Parser_nonReservedSymbolInfo___closed__0));
v___x_3618_ = l_Lean_Parser_mkAtomicInfo(v___x_3617_);
return v___x_3618_;
}
}
static lean_object* _init_l_Lean_Parser_identNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3619_; lean_object* v___x_3620_; lean_object* v___x_3621_; 
v___x_3619_ = lean_alloc_closure((void*)(l_Lean_Parser_identFn), 2, 0);
v___x_3620_ = lean_obj_once(&l_Lean_Parser_identNoAntiquot___closed__0, &l_Lean_Parser_identNoAntiquot___closed__0_once, _init_l_Lean_Parser_identNoAntiquot___closed__0);
v___x_3621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3621_, 0, v___x_3620_);
lean_ctor_set(v___x_3621_, 1, v___x_3619_);
return v___x_3621_;
}
}
static lean_object* _init_l_Lean_Parser_identNoAntiquot(void){
_start:
{
lean_object* v___x_3622_; 
v___x_3622_ = lean_obj_once(&l_Lean_Parser_identNoAntiquot___closed__1, &l_Lean_Parser_identNoAntiquot___closed__1_once, _init_l_Lean_Parser_identNoAntiquot___closed__1);
return v___x_3622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identEqFn(lean_object* v_id_3634_, lean_object* v_c_3635_, lean_object* v_s_3636_){
_start:
{
lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v_s_3639_; lean_object* v_stxStack_3640_; lean_object* v_errorMsg_3641_; lean_object* v___x_3642_; uint8_t v___x_3643_; 
v___x_3637_ = ((lean_object*)(l_Lean_Parser_identFn___closed__1));
v___x_3638_ = ((lean_object*)(l_Lean_Parser_identEqFn___closed__0));
v_s_3639_ = l_Lean_Parser_tokenFn(v___x_3638_, v_c_3635_, v_s_3636_);
v_stxStack_3640_ = lean_ctor_get(v_s_3639_, 0);
v_errorMsg_3641_ = lean_ctor_get(v_s_3639_, 4);
v___x_3642_ = lean_box(0);
v___x_3643_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3641_, v___x_3642_);
if (v___x_3643_ == 0)
{
lean_dec(v_id_3634_);
return v_s_3639_;
}
else
{
lean_object* v___x_3644_; 
v___x_3644_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3640_);
if (lean_obj_tag(v___x_3644_) == 3)
{
lean_object* v_val_3645_; uint8_t v___x_3646_; 
v_val_3645_ = lean_ctor_get(v___x_3644_, 2);
lean_inc(v_val_3645_);
lean_dec_ref_known(v___x_3644_, 4);
v___x_3646_ = lean_name_eq(v_val_3645_, v_id_3634_);
lean_dec(v_val_3645_);
if (v___x_3646_ == 0)
{
lean_object* v___x_3647_; lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; 
v___x_3647_ = ((lean_object*)(l_Lean_Parser_identEqFn___closed__1));
v___x_3648_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_id_3634_, v___x_3643_);
v___x_3649_ = lean_string_append(v___x_3647_, v___x_3648_);
lean_dec_ref(v___x_3648_);
v___x_3650_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_3651_ = lean_string_append(v___x_3649_, v___x_3650_);
v___x_3652_ = lean_unsigned_to_nat(0u);
v___x_3653_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3639_, v___x_3651_, v___x_3652_);
return v___x_3653_;
}
else
{
lean_dec(v_id_3634_);
return v_s_3639_;
}
}
else
{
lean_object* v___x_3654_; lean_object* v___x_3655_; 
lean_dec(v___x_3644_);
lean_dec(v_id_3634_);
v___x_3654_ = lean_unsigned_to_nat(0u);
v___x_3655_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_3639_, v___x_3637_, v___x_3654_);
return v___x_3655_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_identEq(lean_object* v_id_3656_){
_start:
{
lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; 
v___x_3657_ = lean_obj_once(&l_Lean_Parser_identNoAntiquot___closed__0, &l_Lean_Parser_identNoAntiquot___closed__0_once, _init_l_Lean_Parser_identNoAntiquot___closed__0);
v___x_3658_ = lean_alloc_closure((void*)(l_Lean_Parser_identEqFn), 3, 1);
lean_closure_set(v___x_3658_, 0, v_id_3656_);
v___x_3659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3659_, 0, v___x_3657_);
lean_ctor_set(v___x_3659_, 1, v___x_3658_);
return v___x_3659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hygieneInfoFn(lean_object* v_c_3663_, lean_object* v_s_3664_){
_start:
{
lean_object* v_pos_3666_; lean_object* v_str_3667_; lean_object* v_trailing_3668_; lean_object* v_s_3669_; lean_object* v_stxStack_3681_; lean_object* v_pos_3682_; uint8_t v___x_3685_; 
v_stxStack_3681_ = lean_ctor_get(v_s_3664_, 0);
v_pos_3682_ = lean_ctor_get(v_s_3664_, 2);
v___x_3685_ = l_Lean_Parser_SyntaxStack_isEmpty(v_stxStack_3681_);
if (v___x_3685_ == 0)
{
lean_object* v_prev_3686_; lean_object* v___x_3687_; 
v_prev_3686_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_3681_);
v___x_3687_ = l_Lean_Syntax_getTailInfo(v_prev_3686_);
if (lean_obj_tag(v___x_3687_) == 0)
{
lean_object* v_leading_3688_; lean_object* v_pos_3689_; lean_object* v_trailing_3690_; lean_object* v_endPos_3691_; lean_object* v___x_3693_; uint8_t v_isShared_3694_; uint8_t v_isSharedCheck_3702_; 
v_leading_3688_ = lean_ctor_get(v___x_3687_, 0);
v_pos_3689_ = lean_ctor_get(v___x_3687_, 1);
v_trailing_3690_ = lean_ctor_get(v___x_3687_, 2);
v_endPos_3691_ = lean_ctor_get(v___x_3687_, 3);
v_isSharedCheck_3702_ = !lean_is_exclusive(v___x_3687_);
if (v_isSharedCheck_3702_ == 0)
{
v___x_3693_ = v___x_3687_;
v_isShared_3694_ = v_isSharedCheck_3702_;
goto v_resetjp_3692_;
}
else
{
lean_inc(v_endPos_3691_);
lean_inc(v_trailing_3690_);
lean_inc(v_pos_3689_);
lean_inc(v_leading_3688_);
lean_dec(v___x_3687_);
v___x_3693_ = lean_box(0);
v_isShared_3694_ = v_isSharedCheck_3702_;
goto v_resetjp_3692_;
}
v_resetjp_3692_:
{
lean_object* v_str_3695_; lean_object* v___x_3696_; lean_object* v___x_3698_; 
lean_inc_n(v_endPos_3691_, 2);
v_str_3695_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_3663_, v_endPos_3691_);
v___x_3696_ = l_Lean_Parser_ParserState_popSyntax(v_s_3664_);
lean_inc_ref(v_str_3695_);
if (v_isShared_3694_ == 0)
{
lean_ctor_set(v___x_3693_, 2, v_str_3695_);
v___x_3698_ = v___x_3693_;
goto v_reusejp_3697_;
}
else
{
lean_object* v_reuseFailAlloc_3701_; 
v_reuseFailAlloc_3701_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3701_, 0, v_leading_3688_);
lean_ctor_set(v_reuseFailAlloc_3701_, 1, v_pos_3689_);
lean_ctor_set(v_reuseFailAlloc_3701_, 2, v_str_3695_);
lean_ctor_set(v_reuseFailAlloc_3701_, 3, v_endPos_3691_);
v___x_3698_ = v_reuseFailAlloc_3701_;
goto v_reusejp_3697_;
}
v_reusejp_3697_:
{
lean_object* v___x_3699_; lean_object* v_s_3700_; 
v___x_3699_ = l_Lean_Syntax_setTailInfo(v_prev_3686_, v___x_3698_);
v_s_3700_ = l_Lean_Parser_ParserState_pushSyntax(v___x_3696_, v___x_3699_);
v_pos_3666_ = v_endPos_3691_;
v_str_3667_ = v_str_3695_;
v_trailing_3668_ = v_trailing_3690_;
v_s_3669_ = v_s_3700_;
goto v___jp_3665_;
}
}
}
else
{
lean_inc(v_pos_3682_);
lean_dec(v___x_3687_);
lean_dec(v_prev_3686_);
goto v___jp_3683_;
}
}
else
{
lean_inc(v_pos_3682_);
goto v___jp_3683_;
}
v___jp_3665_:
{
lean_object* v_info_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; lean_object* v_ident_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; 
lean_inc(v_pos_3666_);
lean_inc_ref(v_str_3667_);
v_info_3670_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_info_3670_, 0, v_str_3667_);
lean_ctor_set(v_info_3670_, 1, v_pos_3666_);
lean_ctor_set(v_info_3670_, 2, v_trailing_3668_);
lean_ctor_set(v_info_3670_, 3, v_pos_3666_);
v___x_3671_ = lean_box(0);
v___x_3672_ = lean_box(0);
v_ident_3673_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v_ident_3673_, 0, v_info_3670_);
lean_ctor_set(v_ident_3673_, 1, v_str_3667_);
lean_ctor_set(v_ident_3673_, 2, v___x_3671_);
lean_ctor_set(v_ident_3673_, 3, v___x_3672_);
v___x_3674_ = ((lean_object*)(l_Lean_Parser_hygieneInfoFn___closed__1));
v___x_3675_ = lean_unsigned_to_nat(1u);
v___x_3676_ = lean_mk_empty_array_with_capacity(v___x_3675_);
v___x_3677_ = lean_array_push(v___x_3676_, v_ident_3673_);
v___x_3678_ = lean_box(2);
v___x_3679_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3679_, 0, v___x_3678_);
lean_ctor_set(v___x_3679_, 1, v___x_3674_);
lean_ctor_set(v___x_3679_, 2, v___x_3677_);
v___x_3680_ = l_Lean_Parser_ParserState_pushSyntax(v_s_3669_, v___x_3679_);
return v___x_3680_;
}
v___jp_3683_:
{
lean_object* v_str_3684_; 
lean_inc(v_pos_3682_);
v_str_3684_ = l_Lean_Parser_ParserContext_mkEmptySubstringAt(v_c_3663_, v_pos_3682_);
lean_inc_ref(v_str_3684_);
v_pos_3666_ = v_pos_3682_;
v_str_3667_ = v_str_3684_;
v_trailing_3668_ = v_str_3684_;
v_s_3669_ = v_s_3664_;
goto v___jp_3665_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_hygieneInfoFn___boxed(lean_object* v_c_3703_, lean_object* v_s_3704_){
_start:
{
lean_object* v_res_3705_; 
v_res_3705_ = l_Lean_Parser_hygieneInfoFn(v_c_3703_, v_s_3704_);
lean_dec_ref(v_c_3703_);
return v_res_3705_;
}
}
static lean_object* _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__0(void){
_start:
{
lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; 
v___x_3706_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_3707_ = ((lean_object*)(l_Lean_Parser_hygieneInfoFn___closed__1));
v___x_3708_ = l_Lean_Parser_nodeInfo(v___x_3707_, v___x_3706_);
return v___x_3708_;
}
}
static lean_object* _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__1(void){
_start:
{
lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; 
v___x_3709_ = lean_alloc_closure((void*)(l_Lean_Parser_hygieneInfoFn___boxed), 2, 0);
v___x_3710_ = lean_obj_once(&l_Lean_Parser_hygieneInfoNoAntiquot___closed__0, &l_Lean_Parser_hygieneInfoNoAntiquot___closed__0_once, _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__0);
v___x_3711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3711_, 0, v___x_3710_);
lean_ctor_set(v___x_3711_, 1, v___x_3709_);
return v___x_3711_;
}
}
static lean_object* _init_l_Lean_Parser_hygieneInfoNoAntiquot(void){
_start:
{
lean_object* v___x_3712_; 
v___x_3712_ = lean_obj_once(&l_Lean_Parser_hygieneInfoNoAntiquot___closed__1, &l_Lean_Parser_hygieneInfoNoAntiquot___closed__1_once, _init_l_Lean_Parser_hygieneInfoNoAntiquot___closed__1);
return v___x_3712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepTop(lean_object* v_s_3713_, lean_object* v_startStackSize_3714_){
_start:
{
lean_object* v_node_3715_; lean_object* v___x_3716_; lean_object* v___x_3717_; 
v_node_3715_ = l_Lean_Parser_SyntaxStack_back(v_s_3713_);
v___x_3716_ = l_Lean_Parser_SyntaxStack_shrink(v_s_3713_, v_startStackSize_3714_);
v___x_3717_ = l_Lean_Parser_SyntaxStack_push(v___x_3716_, v_node_3715_);
return v___x_3717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepTop___boxed(lean_object* v_s_3718_, lean_object* v_startStackSize_3719_){
_start:
{
lean_object* v_res_3720_; 
v_res_3720_ = l_Lean_Parser_ParserState_keepTop(v_s_3718_, v_startStackSize_3719_);
lean_dec(v_startStackSize_3719_);
return v_res_3720_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepNewError(lean_object* v_s_3721_, lean_object* v_oldStackSize_3722_){
_start:
{
lean_object* v_stxStack_3723_; lean_object* v_lhsPrec_3724_; lean_object* v_pos_3725_; lean_object* v_cache_3726_; lean_object* v_errorMsg_3727_; lean_object* v_recoveredErrors_3728_; lean_object* v___x_3730_; uint8_t v_isShared_3731_; uint8_t v_isSharedCheck_3736_; 
v_stxStack_3723_ = lean_ctor_get(v_s_3721_, 0);
v_lhsPrec_3724_ = lean_ctor_get(v_s_3721_, 1);
v_pos_3725_ = lean_ctor_get(v_s_3721_, 2);
v_cache_3726_ = lean_ctor_get(v_s_3721_, 3);
v_errorMsg_3727_ = lean_ctor_get(v_s_3721_, 4);
v_recoveredErrors_3728_ = lean_ctor_get(v_s_3721_, 5);
v_isSharedCheck_3736_ = !lean_is_exclusive(v_s_3721_);
if (v_isSharedCheck_3736_ == 0)
{
v___x_3730_ = v_s_3721_;
v_isShared_3731_ = v_isSharedCheck_3736_;
goto v_resetjp_3729_;
}
else
{
lean_inc(v_recoveredErrors_3728_);
lean_inc(v_errorMsg_3727_);
lean_inc(v_cache_3726_);
lean_inc(v_pos_3725_);
lean_inc(v_lhsPrec_3724_);
lean_inc(v_stxStack_3723_);
lean_dec(v_s_3721_);
v___x_3730_ = lean_box(0);
v_isShared_3731_ = v_isSharedCheck_3736_;
goto v_resetjp_3729_;
}
v_resetjp_3729_:
{
lean_object* v___x_3732_; lean_object* v___x_3734_; 
v___x_3732_ = l_Lean_Parser_ParserState_keepTop(v_stxStack_3723_, v_oldStackSize_3722_);
if (v_isShared_3731_ == 0)
{
lean_ctor_set(v___x_3730_, 0, v___x_3732_);
v___x_3734_ = v___x_3730_;
goto v_reusejp_3733_;
}
else
{
lean_object* v_reuseFailAlloc_3735_; 
v_reuseFailAlloc_3735_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3735_, 0, v___x_3732_);
lean_ctor_set(v_reuseFailAlloc_3735_, 1, v_lhsPrec_3724_);
lean_ctor_set(v_reuseFailAlloc_3735_, 2, v_pos_3725_);
lean_ctor_set(v_reuseFailAlloc_3735_, 3, v_cache_3726_);
lean_ctor_set(v_reuseFailAlloc_3735_, 4, v_errorMsg_3727_);
lean_ctor_set(v_reuseFailAlloc_3735_, 5, v_recoveredErrors_3728_);
v___x_3734_ = v_reuseFailAlloc_3735_;
goto v_reusejp_3733_;
}
v_reusejp_3733_:
{
return v___x_3734_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepNewError___boxed(lean_object* v_s_3737_, lean_object* v_oldStackSize_3738_){
_start:
{
lean_object* v_res_3739_; 
v_res_3739_ = l_Lean_Parser_ParserState_keepNewError(v_s_3737_, v_oldStackSize_3738_);
lean_dec(v_oldStackSize_3738_);
return v_res_3739_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepPrevError(lean_object* v_s_3740_, lean_object* v_oldStackSize_3741_, lean_object* v_oldStopPos_3742_, lean_object* v_oldError_3743_, lean_object* v_oldLhsPrec_3744_){
_start:
{
lean_object* v_stxStack_3745_; lean_object* v_cache_3746_; lean_object* v_recoveredErrors_3747_; lean_object* v___x_3749_; uint8_t v_isShared_3750_; uint8_t v_isSharedCheck_3755_; 
v_stxStack_3745_ = lean_ctor_get(v_s_3740_, 0);
v_cache_3746_ = lean_ctor_get(v_s_3740_, 3);
v_recoveredErrors_3747_ = lean_ctor_get(v_s_3740_, 5);
v_isSharedCheck_3755_ = !lean_is_exclusive(v_s_3740_);
if (v_isSharedCheck_3755_ == 0)
{
lean_object* v_unused_3756_; lean_object* v_unused_3757_; lean_object* v_unused_3758_; 
v_unused_3756_ = lean_ctor_get(v_s_3740_, 4);
lean_dec(v_unused_3756_);
v_unused_3757_ = lean_ctor_get(v_s_3740_, 2);
lean_dec(v_unused_3757_);
v_unused_3758_ = lean_ctor_get(v_s_3740_, 1);
lean_dec(v_unused_3758_);
v___x_3749_ = v_s_3740_;
v_isShared_3750_ = v_isSharedCheck_3755_;
goto v_resetjp_3748_;
}
else
{
lean_inc(v_recoveredErrors_3747_);
lean_inc(v_cache_3746_);
lean_inc(v_stxStack_3745_);
lean_dec(v_s_3740_);
v___x_3749_ = lean_box(0);
v_isShared_3750_ = v_isSharedCheck_3755_;
goto v_resetjp_3748_;
}
v_resetjp_3748_:
{
lean_object* v___x_3751_; lean_object* v___x_3753_; 
v___x_3751_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_3745_, v_oldStackSize_3741_);
if (v_isShared_3750_ == 0)
{
lean_ctor_set(v___x_3749_, 4, v_oldError_3743_);
lean_ctor_set(v___x_3749_, 2, v_oldStopPos_3742_);
lean_ctor_set(v___x_3749_, 1, v_oldLhsPrec_3744_);
lean_ctor_set(v___x_3749_, 0, v___x_3751_);
v___x_3753_ = v___x_3749_;
goto v_reusejp_3752_;
}
else
{
lean_object* v_reuseFailAlloc_3754_; 
v_reuseFailAlloc_3754_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3754_, 0, v___x_3751_);
lean_ctor_set(v_reuseFailAlloc_3754_, 1, v_oldLhsPrec_3744_);
lean_ctor_set(v_reuseFailAlloc_3754_, 2, v_oldStopPos_3742_);
lean_ctor_set(v_reuseFailAlloc_3754_, 3, v_cache_3746_);
lean_ctor_set(v_reuseFailAlloc_3754_, 4, v_oldError_3743_);
lean_ctor_set(v_reuseFailAlloc_3754_, 5, v_recoveredErrors_3747_);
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
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepPrevError___boxed(lean_object* v_s_3759_, lean_object* v_oldStackSize_3760_, lean_object* v_oldStopPos_3761_, lean_object* v_oldError_3762_, lean_object* v_oldLhsPrec_3763_){
_start:
{
lean_object* v_res_3764_; 
v_res_3764_ = l_Lean_Parser_ParserState_keepPrevError(v_s_3759_, v_oldStackSize_3760_, v_oldStopPos_3761_, v_oldError_3762_, v_oldLhsPrec_3763_);
lean_dec(v_oldStackSize_3760_);
return v_res_3764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mergeErrors(lean_object* v_s_3765_, lean_object* v_oldStackSize_3766_, lean_object* v_oldError_3767_){
_start:
{
lean_object* v_stxStack_3768_; lean_object* v_lhsPrec_3769_; lean_object* v_pos_3770_; lean_object* v_cache_3771_; lean_object* v_errorMsg_3772_; lean_object* v_recoveredErrors_3773_; lean_object* v___y_3775_; 
v_stxStack_3768_ = lean_ctor_get(v_s_3765_, 0);
v_lhsPrec_3769_ = lean_ctor_get(v_s_3765_, 1);
v_pos_3770_ = lean_ctor_get(v_s_3765_, 2);
v_cache_3771_ = lean_ctor_get(v_s_3765_, 3);
v_errorMsg_3772_ = lean_ctor_get(v_s_3765_, 4);
v_recoveredErrors_3773_ = lean_ctor_get(v_s_3765_, 5);
if (lean_obj_tag(v_errorMsg_3772_) == 1)
{
lean_object* v_val_3779_; uint8_t v___x_3780_; 
lean_inc_ref(v_errorMsg_3772_);
lean_inc_ref(v_recoveredErrors_3773_);
lean_inc_ref(v_cache_3771_);
lean_inc(v_pos_3770_);
lean_inc(v_lhsPrec_3769_);
lean_inc_ref(v_stxStack_3768_);
lean_dec_ref(v_s_3765_);
v_val_3779_ = lean_ctor_get(v_errorMsg_3772_, 0);
lean_inc(v_val_3779_);
lean_dec_ref_known(v_errorMsg_3772_, 1);
v___x_3780_ = l_Lean_Parser_instBEqError_beq(v_oldError_3767_, v_val_3779_);
if (v___x_3780_ == 0)
{
lean_object* v___x_3781_; 
v___x_3781_ = l_Lean_Parser_Error_merge(v_oldError_3767_, v_val_3779_);
v___y_3775_ = v___x_3781_;
goto v___jp_3774_;
}
else
{
lean_dec_ref(v_oldError_3767_);
v___y_3775_ = v_val_3779_;
goto v___jp_3774_;
}
}
else
{
lean_dec_ref(v_oldError_3767_);
return v_s_3765_;
}
v___jp_3774_:
{
lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; 
v___x_3776_ = l_Lean_Parser_SyntaxStack_shrink(v_stxStack_3768_, v_oldStackSize_3766_);
v___x_3777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3777_, 0, v___y_3775_);
v___x_3778_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_3778_, 0, v___x_3776_);
lean_ctor_set(v___x_3778_, 1, v_lhsPrec_3769_);
lean_ctor_set(v___x_3778_, 2, v_pos_3770_);
lean_ctor_set(v___x_3778_, 3, v_cache_3771_);
lean_ctor_set(v___x_3778_, 4, v___x_3777_);
lean_ctor_set(v___x_3778_, 5, v_recoveredErrors_3773_);
return v___x_3778_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_mergeErrors___boxed(lean_object* v_s_3782_, lean_object* v_oldStackSize_3783_, lean_object* v_oldError_3784_){
_start:
{
lean_object* v_res_3785_; 
v_res_3785_ = l_Lean_Parser_ParserState_mergeErrors(v_s_3782_, v_oldStackSize_3783_, v_oldError_3784_);
lean_dec(v_oldStackSize_3783_);
return v_res_3785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepLatest(lean_object* v_s_3786_, lean_object* v_startStackSize_3787_){
_start:
{
lean_object* v_stxStack_3788_; lean_object* v_lhsPrec_3789_; lean_object* v_pos_3790_; lean_object* v_cache_3791_; lean_object* v_recoveredErrors_3792_; lean_object* v___x_3794_; uint8_t v_isShared_3795_; uint8_t v_isSharedCheck_3801_; 
v_stxStack_3788_ = lean_ctor_get(v_s_3786_, 0);
v_lhsPrec_3789_ = lean_ctor_get(v_s_3786_, 1);
v_pos_3790_ = lean_ctor_get(v_s_3786_, 2);
v_cache_3791_ = lean_ctor_get(v_s_3786_, 3);
v_recoveredErrors_3792_ = lean_ctor_get(v_s_3786_, 5);
v_isSharedCheck_3801_ = !lean_is_exclusive(v_s_3786_);
if (v_isSharedCheck_3801_ == 0)
{
lean_object* v_unused_3802_; 
v_unused_3802_ = lean_ctor_get(v_s_3786_, 4);
lean_dec(v_unused_3802_);
v___x_3794_ = v_s_3786_;
v_isShared_3795_ = v_isSharedCheck_3801_;
goto v_resetjp_3793_;
}
else
{
lean_inc(v_recoveredErrors_3792_);
lean_inc(v_cache_3791_);
lean_inc(v_pos_3790_);
lean_inc(v_lhsPrec_3789_);
lean_inc(v_stxStack_3788_);
lean_dec(v_s_3786_);
v___x_3794_ = lean_box(0);
v_isShared_3795_ = v_isSharedCheck_3801_;
goto v_resetjp_3793_;
}
v_resetjp_3793_:
{
lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3799_; 
v___x_3796_ = l_Lean_Parser_ParserState_keepTop(v_stxStack_3788_, v_startStackSize_3787_);
v___x_3797_ = lean_box(0);
if (v_isShared_3795_ == 0)
{
lean_ctor_set(v___x_3794_, 4, v___x_3797_);
lean_ctor_set(v___x_3794_, 0, v___x_3796_);
v___x_3799_ = v___x_3794_;
goto v_reusejp_3798_;
}
else
{
lean_object* v_reuseFailAlloc_3800_; 
v_reuseFailAlloc_3800_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3800_, 0, v___x_3796_);
lean_ctor_set(v_reuseFailAlloc_3800_, 1, v_lhsPrec_3789_);
lean_ctor_set(v_reuseFailAlloc_3800_, 2, v_pos_3790_);
lean_ctor_set(v_reuseFailAlloc_3800_, 3, v_cache_3791_);
lean_ctor_set(v_reuseFailAlloc_3800_, 4, v___x_3797_);
lean_ctor_set(v_reuseFailAlloc_3800_, 5, v_recoveredErrors_3792_);
v___x_3799_ = v_reuseFailAlloc_3800_;
goto v_reusejp_3798_;
}
v_reusejp_3798_:
{
return v___x_3799_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_keepLatest___boxed(lean_object* v_s_3803_, lean_object* v_startStackSize_3804_){
_start:
{
lean_object* v_res_3805_; 
v_res_3805_ = l_Lean_Parser_ParserState_keepLatest(v_s_3803_, v_startStackSize_3804_);
lean_dec(v_startStackSize_3804_);
return v_res_3805_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_replaceLongest(lean_object* v_s_3806_, lean_object* v_startStackSize_3807_){
_start:
{
lean_object* v___x_3808_; 
v___x_3808_ = l_Lean_Parser_ParserState_keepLatest(v_s_3806_, v_startStackSize_3807_);
return v___x_3808_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_ParserState_replaceLongest___boxed(lean_object* v_s_3809_, lean_object* v_startStackSize_3810_){
_start:
{
lean_object* v_res_3811_; 
v_res_3811_ = l_Lean_Parser_ParserState_replaceLongest(v_s_3809_, v_startStackSize_3810_);
lean_dec(v_startStackSize_3810_);
return v_res_3811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_invalidLongestMatchParser(lean_object* v_s_3813_){
_start:
{
lean_object* v___x_3814_; lean_object* v___x_3815_; 
v___x_3814_ = ((lean_object*)(l_Lean_Parser_invalidLongestMatchParser___closed__0));
v___x_3815_ = l_Lean_Parser_ParserState_mkError(v_s_3813_, v___x_3814_);
return v___x_3815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_runLongestMatchParser(lean_object* v_left_x3f_3816_, lean_object* v_startLhsPrec_3817_, lean_object* v_p_3818_, lean_object* v_c_3819_, lean_object* v_s_3820_){
_start:
{
lean_object* v___y_3822_; lean_object* v_s_3823_; lean_object* v_stxStack_3836_; lean_object* v_pos_3837_; lean_object* v_cache_3838_; lean_object* v_errorMsg_3839_; lean_object* v_recoveredErrors_3840_; lean_object* v___x_3842_; uint8_t v_isShared_3843_; uint8_t v_isSharedCheck_3853_; 
v_stxStack_3836_ = lean_ctor_get(v_s_3820_, 0);
v_pos_3837_ = lean_ctor_get(v_s_3820_, 2);
v_cache_3838_ = lean_ctor_get(v_s_3820_, 3);
v_errorMsg_3839_ = lean_ctor_get(v_s_3820_, 4);
v_recoveredErrors_3840_ = lean_ctor_get(v_s_3820_, 5);
v_isSharedCheck_3853_ = !lean_is_exclusive(v_s_3820_);
if (v_isSharedCheck_3853_ == 0)
{
lean_object* v_unused_3854_; 
v_unused_3854_ = lean_ctor_get(v_s_3820_, 1);
lean_dec(v_unused_3854_);
v___x_3842_ = v_s_3820_;
v_isShared_3843_ = v_isSharedCheck_3853_;
goto v_resetjp_3841_;
}
else
{
lean_inc(v_recoveredErrors_3840_);
lean_inc(v_errorMsg_3839_);
lean_inc(v_cache_3838_);
lean_inc(v_pos_3837_);
lean_inc(v_stxStack_3836_);
lean_dec(v_s_3820_);
v___x_3842_ = lean_box(0);
v_isShared_3843_ = v_isSharedCheck_3853_;
goto v_resetjp_3841_;
}
v___jp_3821_:
{
lean_object* v_s_3824_; lean_object* v___x_3825_; lean_object* v___x_3826_; lean_object* v___x_3827_; uint8_t v___x_3828_; 
v_s_3824_ = lean_apply_2(v_p_3818_, v_c_3819_, v_s_3823_);
v___x_3825_ = l_Lean_Parser_ParserState_stackSize(v_s_3824_);
v___x_3826_ = lean_unsigned_to_nat(1u);
v___x_3827_ = lean_nat_add(v___y_3822_, v___x_3826_);
v___x_3828_ = lean_nat_dec_eq(v___x_3825_, v___x_3827_);
lean_dec(v___x_3827_);
lean_dec(v___x_3825_);
if (v___x_3828_ == 0)
{
lean_object* v_errorMsg_3829_; lean_object* v___x_3830_; uint8_t v___x_3831_; 
v_errorMsg_3829_ = lean_ctor_get(v_s_3824_, 4);
lean_inc(v_errorMsg_3829_);
v___x_3830_ = lean_box(0);
v___x_3831_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_3829_, v___x_3830_);
lean_dec(v_errorMsg_3829_);
if (v___x_3831_ == 0)
{
lean_object* v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; 
v___x_3832_ = l_Lean_Parser_ParserState_shrinkStack(v_s_3824_, v___y_3822_);
lean_dec(v___y_3822_);
v___x_3833_ = lean_box(0);
v___x_3834_ = l_Lean_Parser_ParserState_pushSyntax(v___x_3832_, v___x_3833_);
return v___x_3834_;
}
else
{
lean_object* v___x_3835_; 
lean_dec(v___y_3822_);
v___x_3835_ = l_Lean_Parser_invalidLongestMatchParser(v_s_3824_);
return v___x_3835_;
}
}
else
{
lean_dec(v___y_3822_);
return v_s_3824_;
}
}
v_resetjp_3841_:
{
lean_object* v___y_3845_; 
if (lean_obj_tag(v_left_x3f_3816_) == 0)
{
lean_object* v___x_3852_; 
lean_dec(v_startLhsPrec_3817_);
v___x_3852_ = l_Lean_Parser_maxPrec;
v___y_3845_ = v___x_3852_;
goto v___jp_3844_;
}
else
{
v___y_3845_ = v_startLhsPrec_3817_;
goto v___jp_3844_;
}
v___jp_3844_:
{
lean_object* v_s_3847_; 
if (v_isShared_3843_ == 0)
{
lean_ctor_set(v___x_3842_, 1, v___y_3845_);
v_s_3847_ = v___x_3842_;
goto v_reusejp_3846_;
}
else
{
lean_object* v_reuseFailAlloc_3851_; 
v_reuseFailAlloc_3851_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3851_, 0, v_stxStack_3836_);
lean_ctor_set(v_reuseFailAlloc_3851_, 1, v___y_3845_);
lean_ctor_set(v_reuseFailAlloc_3851_, 2, v_pos_3837_);
lean_ctor_set(v_reuseFailAlloc_3851_, 3, v_cache_3838_);
lean_ctor_set(v_reuseFailAlloc_3851_, 4, v_errorMsg_3839_);
lean_ctor_set(v_reuseFailAlloc_3851_, 5, v_recoveredErrors_3840_);
v_s_3847_ = v_reuseFailAlloc_3851_;
goto v_reusejp_3846_;
}
v_reusejp_3846_:
{
lean_object* v_startSize_3848_; 
v_startSize_3848_ = l_Lean_Parser_ParserState_stackSize(v_s_3847_);
if (lean_obj_tag(v_left_x3f_3816_) == 1)
{
lean_object* v_val_3849_; lean_object* v_s_3850_; 
v_val_3849_ = lean_ctor_get(v_left_x3f_3816_, 0);
lean_inc(v_val_3849_);
lean_dec_ref_known(v_left_x3f_3816_, 1);
v_s_3850_ = l_Lean_Parser_ParserState_pushSyntax(v_s_3847_, v_val_3849_);
v___y_3822_ = v_startSize_3848_;
v_s_3823_ = v_s_3850_;
goto v___jp_3821_;
}
else
{
lean_dec(v_left_x3f_3816_);
v___y_3822_ = v_startSize_3848_;
v_s_3823_ = v_s_3847_;
goto v___jp_3821_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___lam__0(lean_object* v_s_3855_, lean_object* v_prio_3856_){
_start:
{
lean_object* v_pos_3857_; lean_object* v_errorMsg_3858_; lean_object* v___y_3860_; 
v_pos_3857_ = lean_ctor_get(v_s_3855_, 2);
v_errorMsg_3858_ = lean_ctor_get(v_s_3855_, 4);
if (lean_obj_tag(v_errorMsg_3858_) == 0)
{
lean_object* v___x_3863_; 
v___x_3863_ = lean_unsigned_to_nat(1u);
v___y_3860_ = v___x_3863_;
goto v___jp_3859_;
}
else
{
lean_object* v___x_3864_; 
v___x_3864_ = lean_unsigned_to_nat(0u);
v___y_3860_ = v___x_3864_;
goto v___jp_3859_;
}
v___jp_3859_:
{
lean_object* v___x_3861_; lean_object* v___x_3862_; 
v___x_3861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3861_, 0, v___y_3860_);
lean_ctor_set(v___x_3861_, 1, v_prio_3856_);
lean_inc(v_pos_3857_);
v___x_3862_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3862_, 0, v_pos_3857_);
lean_ctor_set(v___x_3862_, 1, v___x_3861_);
return v___x_3862_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___lam__0___boxed(lean_object* v_s_3865_, lean_object* v_prio_3866_){
_start:
{
lean_object* v_res_3867_; 
v_res_3867_ = l_Lean_Parser_longestMatchStep___lam__0(v_s_3865_, v_prio_3866_);
lean_dec_ref(v_s_3865_);
return v_res_3867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep(lean_object* v_left_x3f_3868_, lean_object* v_startSize_3869_, lean_object* v_startLhsPrec_3870_, lean_object* v_startPos_3871_, lean_object* v_prevPrio_3872_, lean_object* v_prio_3873_, lean_object* v_p_3874_, lean_object* v_c_3875_, lean_object* v_s_3876_){
_start:
{
lean_object* v_lhsPrec_3877_; lean_object* v_pos_3878_; lean_object* v_errorMsg_3879_; lean_object* v_previousScore_3880_; lean_object* v_fst_3881_; lean_object* v_snd_3882_; lean_object* v___x_3884_; uint8_t v_isShared_3885_; uint8_t v_isSharedCheck_3938_; 
v_lhsPrec_3877_ = lean_ctor_get(v_s_3876_, 1);
lean_inc(v_lhsPrec_3877_);
v_pos_3878_ = lean_ctor_get(v_s_3876_, 2);
lean_inc(v_pos_3878_);
v_errorMsg_3879_ = lean_ctor_get(v_s_3876_, 4);
lean_inc(v_errorMsg_3879_);
lean_inc(v_prevPrio_3872_);
v_previousScore_3880_ = l_Lean_Parser_longestMatchStep___lam__0(v_s_3876_, v_prevPrio_3872_);
v_fst_3881_ = lean_ctor_get(v_previousScore_3880_, 0);
v_snd_3882_ = lean_ctor_get(v_previousScore_3880_, 1);
v_isSharedCheck_3938_ = !lean_is_exclusive(v_previousScore_3880_);
if (v_isSharedCheck_3938_ == 0)
{
v___x_3884_ = v_previousScore_3880_;
v_isShared_3885_ = v_isSharedCheck_3938_;
goto v_resetjp_3883_;
}
else
{
lean_inc(v_snd_3882_);
lean_inc(v_fst_3881_);
lean_dec(v_previousScore_3880_);
v___x_3884_ = lean_box(0);
v_isShared_3885_ = v_isSharedCheck_3938_;
goto v_resetjp_3883_;
}
v_resetjp_3883_:
{
lean_object* v_prevSize_3886_; lean_object* v_s_3887_; lean_object* v_s_3888_; lean_object* v___x_3897_; lean_object* v_fst_3898_; lean_object* v_snd_3899_; uint8_t v___x_3900_; 
v_prevSize_3886_ = l_Lean_Parser_ParserState_stackSize(v_s_3876_);
v_s_3887_ = l_Lean_Parser_ParserState_restore(v_s_3876_, v_prevSize_3886_, v_startPos_3871_);
v_s_3888_ = l_Lean_Parser_runLongestMatchParser(v_left_x3f_3868_, v_startLhsPrec_3870_, v_p_3874_, v_c_3875_, v_s_3887_);
lean_inc(v_prio_3873_);
v___x_3897_ = l_Lean_Parser_longestMatchStep___lam__0(v_s_3888_, v_prio_3873_);
v_fst_3898_ = lean_ctor_get(v___x_3897_, 0);
lean_inc(v_fst_3898_);
v_snd_3899_ = lean_ctor_get(v___x_3897_, 1);
lean_inc(v_snd_3899_);
lean_dec_ref(v___x_3897_);
v___x_3900_ = lean_nat_dec_lt(v_fst_3881_, v_fst_3898_);
if (v___x_3900_ == 0)
{
uint8_t v___x_3901_; 
v___x_3901_ = lean_nat_dec_eq(v_fst_3881_, v_fst_3898_);
lean_dec(v_fst_3898_);
lean_dec(v_fst_3881_);
if (v___x_3901_ == 0)
{
lean_dec(v_snd_3899_);
lean_del_object(v___x_3884_);
lean_dec(v_snd_3882_);
lean_dec(v_prio_3873_);
goto v___jp_3894_;
}
else
{
lean_object* v_fst_3902_; lean_object* v_snd_3903_; lean_object* v_fst_3904_; lean_object* v_snd_3905_; lean_object* v___x_3907_; uint8_t v_isShared_3908_; uint8_t v_isSharedCheck_3937_; 
v_fst_3902_ = lean_ctor_get(v_snd_3882_, 0);
lean_inc(v_fst_3902_);
v_snd_3903_ = lean_ctor_get(v_snd_3882_, 1);
lean_inc(v_snd_3903_);
lean_dec(v_snd_3882_);
v_fst_3904_ = lean_ctor_get(v_snd_3899_, 0);
v_snd_3905_ = lean_ctor_get(v_snd_3899_, 1);
v_isSharedCheck_3937_ = !lean_is_exclusive(v_snd_3899_);
if (v_isSharedCheck_3937_ == 0)
{
v___x_3907_ = v_snd_3899_;
v_isShared_3908_ = v_isSharedCheck_3937_;
goto v_resetjp_3906_;
}
else
{
lean_inc(v_snd_3905_);
lean_inc(v_fst_3904_);
lean_dec(v_snd_3899_);
v___x_3907_ = lean_box(0);
v_isShared_3908_ = v_isSharedCheck_3937_;
goto v_resetjp_3906_;
}
v_resetjp_3906_:
{
uint8_t v___x_3909_; 
v___x_3909_ = lean_nat_dec_lt(v_fst_3902_, v_fst_3904_);
if (v___x_3909_ == 0)
{
uint8_t v___x_3910_; 
v___x_3910_ = lean_nat_dec_eq(v_fst_3902_, v_fst_3904_);
lean_dec(v_fst_3904_);
lean_dec(v_fst_3902_);
if (v___x_3910_ == 0)
{
lean_del_object(v___x_3907_);
lean_dec(v_snd_3905_);
lean_dec(v_snd_3903_);
lean_del_object(v___x_3884_);
lean_dec(v_prio_3873_);
goto v___jp_3894_;
}
else
{
uint8_t v___x_3911_; 
v___x_3911_ = lean_nat_dec_lt(v_snd_3903_, v_snd_3905_);
if (v___x_3911_ == 0)
{
uint8_t v___x_3912_; 
lean_del_object(v___x_3884_);
v___x_3912_ = lean_nat_dec_eq(v_snd_3903_, v_snd_3905_);
lean_dec(v_snd_3905_);
lean_dec(v_snd_3903_);
if (v___x_3912_ == 0)
{
lean_del_object(v___x_3907_);
lean_dec(v_prio_3873_);
goto v___jp_3894_;
}
else
{
lean_dec(v_pos_3878_);
lean_dec(v_prevPrio_3872_);
if (lean_obj_tag(v_errorMsg_3879_) == 0)
{
lean_object* v_stxStack_3913_; lean_object* v_lhsPrec_3914_; lean_object* v_pos_3915_; lean_object* v_cache_3916_; lean_object* v_errorMsg_3917_; lean_object* v_recoveredErrors_3918_; lean_object* v___x_3920_; uint8_t v_isShared_3921_; uint8_t v_isSharedCheck_3931_; 
lean_dec(v_prevSize_3886_);
v_stxStack_3913_ = lean_ctor_get(v_s_3888_, 0);
v_lhsPrec_3914_ = lean_ctor_get(v_s_3888_, 1);
v_pos_3915_ = lean_ctor_get(v_s_3888_, 2);
v_cache_3916_ = lean_ctor_get(v_s_3888_, 3);
v_errorMsg_3917_ = lean_ctor_get(v_s_3888_, 4);
v_recoveredErrors_3918_ = lean_ctor_get(v_s_3888_, 5);
v_isSharedCheck_3931_ = !lean_is_exclusive(v_s_3888_);
if (v_isSharedCheck_3931_ == 0)
{
v___x_3920_ = v_s_3888_;
v_isShared_3921_ = v_isSharedCheck_3931_;
goto v_resetjp_3919_;
}
else
{
lean_inc(v_recoveredErrors_3918_);
lean_inc(v_errorMsg_3917_);
lean_inc(v_cache_3916_);
lean_inc(v_pos_3915_);
lean_inc(v_lhsPrec_3914_);
lean_inc(v_stxStack_3913_);
lean_dec(v_s_3888_);
v___x_3920_ = lean_box(0);
v_isShared_3921_ = v_isSharedCheck_3931_;
goto v_resetjp_3919_;
}
v_resetjp_3919_:
{
lean_object* v___y_3923_; uint8_t v___x_3930_; 
v___x_3930_ = lean_nat_dec_le(v_lhsPrec_3914_, v_lhsPrec_3877_);
if (v___x_3930_ == 0)
{
lean_dec(v_lhsPrec_3914_);
v___y_3923_ = v_lhsPrec_3877_;
goto v___jp_3922_;
}
else
{
lean_dec(v_lhsPrec_3877_);
v___y_3923_ = v_lhsPrec_3914_;
goto v___jp_3922_;
}
v___jp_3922_:
{
lean_object* v___x_3925_; 
if (v_isShared_3921_ == 0)
{
lean_ctor_set(v___x_3920_, 1, v___y_3923_);
v___x_3925_ = v___x_3920_;
goto v_reusejp_3924_;
}
else
{
lean_object* v_reuseFailAlloc_3929_; 
v_reuseFailAlloc_3929_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_3929_, 0, v_stxStack_3913_);
lean_ctor_set(v_reuseFailAlloc_3929_, 1, v___y_3923_);
lean_ctor_set(v_reuseFailAlloc_3929_, 2, v_pos_3915_);
lean_ctor_set(v_reuseFailAlloc_3929_, 3, v_cache_3916_);
lean_ctor_set(v_reuseFailAlloc_3929_, 4, v_errorMsg_3917_);
lean_ctor_set(v_reuseFailAlloc_3929_, 5, v_recoveredErrors_3918_);
v___x_3925_ = v_reuseFailAlloc_3929_;
goto v_reusejp_3924_;
}
v_reusejp_3924_:
{
lean_object* v___x_3927_; 
if (v_isShared_3908_ == 0)
{
lean_ctor_set(v___x_3907_, 1, v_prio_3873_);
lean_ctor_set(v___x_3907_, 0, v___x_3925_);
v___x_3927_ = v___x_3907_;
goto v_reusejp_3926_;
}
else
{
lean_object* v_reuseFailAlloc_3928_; 
v_reuseFailAlloc_3928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3928_, 0, v___x_3925_);
lean_ctor_set(v_reuseFailAlloc_3928_, 1, v_prio_3873_);
v___x_3927_ = v_reuseFailAlloc_3928_;
goto v_reusejp_3926_;
}
v_reusejp_3926_:
{
return v___x_3927_;
}
}
}
}
}
else
{
lean_object* v_val_3932_; lean_object* v___x_3933_; lean_object* v___x_3935_; 
lean_dec(v_lhsPrec_3877_);
v_val_3932_ = lean_ctor_get(v_errorMsg_3879_, 0);
lean_inc(v_val_3932_);
lean_dec_ref_known(v_errorMsg_3879_, 1);
v___x_3933_ = l_Lean_Parser_ParserState_mergeErrors(v_s_3888_, v_prevSize_3886_, v_val_3932_);
lean_dec(v_prevSize_3886_);
if (v_isShared_3908_ == 0)
{
lean_ctor_set(v___x_3907_, 1, v_prio_3873_);
lean_ctor_set(v___x_3907_, 0, v___x_3933_);
v___x_3935_ = v___x_3907_;
goto v_reusejp_3934_;
}
else
{
lean_object* v_reuseFailAlloc_3936_; 
v_reuseFailAlloc_3936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3936_, 0, v___x_3933_);
lean_ctor_set(v_reuseFailAlloc_3936_, 1, v_prio_3873_);
v___x_3935_ = v_reuseFailAlloc_3936_;
goto v_reusejp_3934_;
}
v_reusejp_3934_:
{
return v___x_3935_;
}
}
}
}
else
{
lean_del_object(v___x_3907_);
lean_dec(v_snd_3905_);
lean_dec(v_snd_3903_);
lean_dec(v_prevSize_3886_);
lean_dec(v_errorMsg_3879_);
lean_dec(v_pos_3878_);
lean_dec(v_lhsPrec_3877_);
lean_dec(v_prevPrio_3872_);
goto v___jp_3889_;
}
}
}
else
{
lean_del_object(v___x_3907_);
lean_dec(v_snd_3905_);
lean_dec(v_fst_3904_);
lean_dec(v_snd_3903_);
lean_dec(v_fst_3902_);
lean_dec(v_prevSize_3886_);
lean_dec(v_errorMsg_3879_);
lean_dec(v_pos_3878_);
lean_dec(v_lhsPrec_3877_);
lean_dec(v_prevPrio_3872_);
goto v___jp_3889_;
}
}
}
}
else
{
lean_dec(v_snd_3899_);
lean_dec(v_fst_3898_);
lean_dec(v_prevSize_3886_);
lean_dec(v_snd_3882_);
lean_dec(v_fst_3881_);
lean_dec(v_errorMsg_3879_);
lean_dec(v_pos_3878_);
lean_dec(v_lhsPrec_3877_);
lean_dec(v_prevPrio_3872_);
goto v___jp_3889_;
}
v___jp_3889_:
{
lean_object* v___x_3890_; lean_object* v___x_3892_; 
v___x_3890_ = l_Lean_Parser_ParserState_keepNewError(v_s_3888_, v_startSize_3869_);
if (v_isShared_3885_ == 0)
{
lean_ctor_set(v___x_3884_, 1, v_prio_3873_);
lean_ctor_set(v___x_3884_, 0, v___x_3890_);
v___x_3892_ = v___x_3884_;
goto v_reusejp_3891_;
}
else
{
lean_object* v_reuseFailAlloc_3893_; 
v_reuseFailAlloc_3893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3893_, 0, v___x_3890_);
lean_ctor_set(v_reuseFailAlloc_3893_, 1, v_prio_3873_);
v___x_3892_ = v_reuseFailAlloc_3893_;
goto v_reusejp_3891_;
}
v_reusejp_3891_:
{
return v___x_3892_;
}
}
v___jp_3894_:
{
lean_object* v___x_3895_; lean_object* v___x_3896_; 
v___x_3895_ = l_Lean_Parser_ParserState_keepPrevError(v_s_3888_, v_prevSize_3886_, v_pos_3878_, v_errorMsg_3879_, v_lhsPrec_3877_);
lean_dec(v_prevSize_3886_);
v___x_3896_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3896_, 0, v___x_3895_);
lean_ctor_set(v___x_3896_, 1, v_prevPrio_3872_);
return v___x_3896_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchStep___boxed(lean_object* v_left_x3f_3939_, lean_object* v_startSize_3940_, lean_object* v_startLhsPrec_3941_, lean_object* v_startPos_3942_, lean_object* v_prevPrio_3943_, lean_object* v_prio_3944_, lean_object* v_p_3945_, lean_object* v_c_3946_, lean_object* v_s_3947_){
_start:
{
lean_object* v_res_3948_; 
v_res_3948_ = l_Lean_Parser_longestMatchStep(v_left_x3f_3939_, v_startSize_3940_, v_startLhsPrec_3941_, v_startPos_3942_, v_prevPrio_3943_, v_prio_3944_, v_p_3945_, v_c_3946_, v_s_3947_);
lean_dec(v_startSize_3940_);
return v_res_3948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchMkResult(lean_object* v_startSize_3949_, lean_object* v_s_3950_){
_start:
{
lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; uint8_t v___x_3954_; 
v___x_3951_ = lean_unsigned_to_nat(1u);
v___x_3952_ = lean_nat_add(v_startSize_3949_, v___x_3951_);
v___x_3953_ = l_Lean_Parser_ParserState_stackSize(v_s_3950_);
v___x_3954_ = lean_nat_dec_lt(v___x_3952_, v___x_3953_);
lean_dec(v___x_3953_);
lean_dec(v___x_3952_);
if (v___x_3954_ == 0)
{
return v_s_3950_;
}
else
{
lean_object* v___x_3955_; lean_object* v___x_3956_; 
v___x_3955_ = ((lean_object*)(l_Lean_Parser_orelseFnCore___lam__0___closed__1));
v___x_3956_ = l_Lean_Parser_ParserState_mkNode(v_s_3950_, v___x_3955_, v_startSize_3949_);
return v___x_3956_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchMkResult___boxed(lean_object* v_startSize_3957_, lean_object* v_s_3958_){
_start:
{
lean_object* v_res_3959_; 
v_res_3959_ = l_Lean_Parser_longestMatchMkResult(v_startSize_3957_, v_s_3958_);
lean_dec(v_startSize_3957_);
return v_res_3959_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(lean_object* v_left_x3f_3960_, lean_object* v_startSize_3961_, lean_object* v_startLhsPrec_3962_, lean_object* v_startPos_3963_, lean_object* v_prevPrio_3964_, lean_object* v_ps_3965_, lean_object* v_a_3966_, lean_object* v_a_3967_){
_start:
{
if (lean_obj_tag(v_ps_3965_) == 0)
{
lean_object* v___x_3968_; 
lean_dec_ref(v_a_3966_);
lean_dec(v_prevPrio_3964_);
lean_dec(v_startPos_3963_);
lean_dec(v_startLhsPrec_3962_);
lean_dec(v_left_x3f_3960_);
v___x_3968_ = l_Lean_Parser_longestMatchMkResult(v_startSize_3961_, v_a_3967_);
return v___x_3968_;
}
else
{
lean_object* v_head_3969_; lean_object* v_fst_3970_; lean_object* v_tail_3971_; lean_object* v_snd_3972_; lean_object* v_fn_3973_; lean_object* v___x_3974_; lean_object* v_fst_3975_; lean_object* v_snd_3976_; 
v_head_3969_ = lean_ctor_get(v_ps_3965_, 0);
lean_inc(v_head_3969_);
v_fst_3970_ = lean_ctor_get(v_head_3969_, 0);
lean_inc(v_fst_3970_);
v_tail_3971_ = lean_ctor_get(v_ps_3965_, 1);
lean_inc(v_tail_3971_);
lean_dec_ref_known(v_ps_3965_, 2);
v_snd_3972_ = lean_ctor_get(v_head_3969_, 1);
lean_inc(v_snd_3972_);
lean_dec(v_head_3969_);
v_fn_3973_ = lean_ctor_get(v_fst_3970_, 1);
lean_inc_ref(v_fn_3973_);
lean_dec(v_fst_3970_);
lean_inc_ref(v_a_3966_);
lean_inc(v_startPos_3963_);
lean_inc(v_startLhsPrec_3962_);
lean_inc(v_left_x3f_3960_);
v___x_3974_ = l_Lean_Parser_longestMatchStep(v_left_x3f_3960_, v_startSize_3961_, v_startLhsPrec_3962_, v_startPos_3963_, v_prevPrio_3964_, v_snd_3972_, v_fn_3973_, v_a_3966_, v_a_3967_);
v_fst_3975_ = lean_ctor_get(v___x_3974_, 0);
lean_inc(v_fst_3975_);
v_snd_3976_ = lean_ctor_get(v___x_3974_, 1);
lean_inc(v_snd_3976_);
lean_dec_ref(v___x_3974_);
v_prevPrio_3964_ = v_snd_3976_;
v_ps_3965_ = v_tail_3971_;
v_a_3967_ = v_fst_3975_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse___boxed(lean_object* v_left_x3f_3978_, lean_object* v_startSize_3979_, lean_object* v_startLhsPrec_3980_, lean_object* v_startPos_3981_, lean_object* v_prevPrio_3982_, lean_object* v_ps_3983_, lean_object* v_a_3984_, lean_object* v_a_3985_){
_start:
{
lean_object* v_res_3986_; 
v_res_3986_ = l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(v_left_x3f_3978_, v_startSize_3979_, v_startLhsPrec_3980_, v_startPos_3981_, v_prevPrio_3982_, v_ps_3983_, v_a_3984_, v_a_3985_);
lean_dec(v_startSize_3979_);
return v_res_3986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFnAux(lean_object* v_left_x3f_3987_, lean_object* v_startSize_3988_, lean_object* v_startLhsPrec_3989_, lean_object* v_startPos_3990_, lean_object* v_prevPrio_3991_, lean_object* v_ps_3992_, lean_object* v_a_3993_, lean_object* v_a_3994_){
_start:
{
lean_object* v___x_3995_; 
v___x_3995_ = l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(v_left_x3f_3987_, v_startSize_3988_, v_startLhsPrec_3989_, v_startPos_3990_, v_prevPrio_3991_, v_ps_3992_, v_a_3993_, v_a_3994_);
return v___x_3995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFnAux___boxed(lean_object* v_left_x3f_3996_, lean_object* v_startSize_3997_, lean_object* v_startLhsPrec_3998_, lean_object* v_startPos_3999_, lean_object* v_prevPrio_4000_, lean_object* v_ps_4001_, lean_object* v_a_4002_, lean_object* v_a_4003_){
_start:
{
lean_object* v_res_4004_; 
v_res_4004_ = l_Lean_Parser_longestMatchFnAux(v_left_x3f_3996_, v_startSize_3997_, v_startLhsPrec_3998_, v_startPos_3999_, v_prevPrio_4000_, v_ps_4001_, v_a_4002_, v_a_4003_);
lean_dec(v_startSize_3997_);
return v_res_4004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_longestMatchFn(lean_object* v_left_x3f_4006_, lean_object* v_x_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_){
_start:
{
if (lean_obj_tag(v_x_4007_) == 0)
{
lean_object* v___x_4010_; lean_object* v___x_4011_; 
lean_dec_ref(v_a_4008_);
lean_dec(v_left_x3f_4006_);
v___x_4010_ = ((lean_object*)(l_Lean_Parser_longestMatchFn___closed__0));
v___x_4011_ = l_Lean_Parser_ParserState_mkError(v_a_4009_, v___x_4010_);
return v___x_4011_;
}
else
{
lean_object* v_tail_4012_; 
v_tail_4012_ = lean_ctor_get(v_x_4007_, 1);
if (lean_obj_tag(v_tail_4012_) == 0)
{
lean_object* v_head_4013_; lean_object* v_fst_4014_; lean_object* v_lhsPrec_4015_; lean_object* v_fn_4016_; lean_object* v___x_4017_; 
v_head_4013_ = lean_ctor_get(v_x_4007_, 0);
lean_inc(v_head_4013_);
lean_dec_ref_known(v_x_4007_, 2);
v_fst_4014_ = lean_ctor_get(v_head_4013_, 0);
lean_inc(v_fst_4014_);
lean_dec(v_head_4013_);
v_lhsPrec_4015_ = lean_ctor_get(v_a_4009_, 1);
lean_inc(v_lhsPrec_4015_);
v_fn_4016_ = lean_ctor_get(v_fst_4014_, 1);
lean_inc_ref(v_fn_4016_);
lean_dec(v_fst_4014_);
v___x_4017_ = l_Lean_Parser_runLongestMatchParser(v_left_x3f_4006_, v_lhsPrec_4015_, v_fn_4016_, v_a_4008_, v_a_4009_);
return v___x_4017_;
}
else
{
lean_object* v_head_4018_; lean_object* v_fst_4019_; lean_object* v_lhsPrec_4020_; lean_object* v_pos_4021_; lean_object* v_snd_4022_; lean_object* v_fn_4023_; lean_object* v_startSize_4024_; lean_object* v_s_4025_; lean_object* v___x_4026_; 
lean_inc(v_tail_4012_);
v_head_4018_ = lean_ctor_get(v_x_4007_, 0);
lean_inc(v_head_4018_);
lean_dec_ref_known(v_x_4007_, 2);
v_fst_4019_ = lean_ctor_get(v_head_4018_, 0);
lean_inc(v_fst_4019_);
v_lhsPrec_4020_ = lean_ctor_get(v_a_4009_, 1);
lean_inc_n(v_lhsPrec_4020_, 2);
v_pos_4021_ = lean_ctor_get(v_a_4009_, 2);
lean_inc(v_pos_4021_);
v_snd_4022_ = lean_ctor_get(v_head_4018_, 1);
lean_inc(v_snd_4022_);
lean_dec(v_head_4018_);
v_fn_4023_ = lean_ctor_get(v_fst_4019_, 1);
lean_inc_ref(v_fn_4023_);
lean_dec(v_fst_4019_);
v_startSize_4024_ = l_Lean_Parser_ParserState_stackSize(v_a_4009_);
lean_inc_ref(v_a_4008_);
lean_inc(v_left_x3f_4006_);
v_s_4025_ = l_Lean_Parser_runLongestMatchParser(v_left_x3f_4006_, v_lhsPrec_4020_, v_fn_4023_, v_a_4008_, v_a_4009_);
v___x_4026_ = l___private_Lean_Parser_Basic_0__Lean_Parser_longestMatchFnAux_parse(v_left_x3f_4006_, v_startSize_4024_, v_lhsPrec_4020_, v_pos_4021_, v_snd_4022_, v_tail_4012_, v_a_4008_, v_s_4025_);
lean_dec(v_startSize_4024_);
return v___x_4026_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_anyOfFn(lean_object* v_x_4028_, lean_object* v_x_4029_, lean_object* v_x_4030_){
_start:
{
if (lean_obj_tag(v_x_4028_) == 0)
{
lean_object* v___x_4031_; lean_object* v___x_4032_; 
lean_dec_ref(v_x_4029_);
v___x_4031_ = ((lean_object*)(l_Lean_Parser_anyOfFn___closed__0));
v___x_4032_ = l_Lean_Parser_ParserState_mkError(v_x_4030_, v___x_4031_);
return v___x_4032_;
}
else
{
lean_object* v_tail_4033_; 
v_tail_4033_ = lean_ctor_get(v_x_4028_, 1);
if (lean_obj_tag(v_tail_4033_) == 0)
{
lean_object* v_head_4034_; lean_object* v_fn_4035_; lean_object* v___x_4036_; 
v_head_4034_ = lean_ctor_get(v_x_4028_, 0);
lean_inc(v_head_4034_);
lean_dec_ref_known(v_x_4028_, 2);
v_fn_4035_ = lean_ctor_get(v_head_4034_, 1);
lean_inc_ref(v_fn_4035_);
lean_dec(v_head_4034_);
v___x_4036_ = lean_apply_2(v_fn_4035_, v_x_4029_, v_x_4030_);
return v___x_4036_;
}
else
{
lean_object* v_head_4037_; lean_object* v_fn_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; 
lean_inc(v_tail_4033_);
v_head_4037_ = lean_ctor_get(v_x_4028_, 0);
lean_inc(v_head_4037_);
lean_dec_ref_known(v_x_4028_, 2);
v_fn_4038_ = lean_ctor_get(v_head_4037_, 1);
lean_inc_ref(v_fn_4038_);
lean_dec(v_head_4037_);
v___x_4039_ = lean_alloc_closure((void*)(l_Lean_Parser_anyOfFn), 3, 1);
lean_closure_set(v___x_4039_, 0, v_tail_4033_);
v___x_4040_ = l_Lean_Parser_orelseFn(v_fn_4038_, v___x_4039_, v_x_4029_, v_x_4030_);
return v___x_4040_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColEqFn(lean_object* v_errorMsg_4041_, lean_object* v_c_4042_, lean_object* v_s_4043_){
_start:
{
lean_object* v_toCacheableParserContext_4044_; lean_object* v_savedPos_x3f_4045_; 
v_toCacheableParserContext_4044_ = lean_ctor_get(v_c_4042_, 2);
v_savedPos_x3f_4045_ = lean_ctor_get(v_toCacheableParserContext_4044_, 2);
lean_inc(v_savedPos_x3f_4045_);
if (lean_obj_tag(v_savedPos_x3f_4045_) == 0)
{
lean_dec_ref(v_c_4042_);
lean_dec_ref(v_errorMsg_4041_);
return v_s_4043_;
}
else
{
lean_object* v_toInputContext_4046_; lean_object* v_val_4047_; lean_object* v_fileMap_4048_; lean_object* v_pos_4049_; lean_object* v_savedPos_4050_; lean_object* v_pos_4051_; lean_object* v_column_4052_; lean_object* v_column_4053_; uint8_t v___x_4054_; 
v_toInputContext_4046_ = lean_ctor_get(v_c_4042_, 0);
lean_inc_ref(v_toInputContext_4046_);
lean_dec_ref(v_c_4042_);
v_val_4047_ = lean_ctor_get(v_savedPos_x3f_4045_, 0);
lean_inc(v_val_4047_);
lean_dec_ref_known(v_savedPos_x3f_4045_, 1);
v_fileMap_4048_ = lean_ctor_get(v_toInputContext_4046_, 2);
lean_inc_ref_n(v_fileMap_4048_, 2);
lean_dec_ref(v_toInputContext_4046_);
v_pos_4049_ = lean_ctor_get(v_s_4043_, 2);
v_savedPos_4050_ = l_Lean_FileMap_toPosition(v_fileMap_4048_, v_val_4047_);
lean_dec(v_val_4047_);
v_pos_4051_ = l_Lean_FileMap_toPosition(v_fileMap_4048_, v_pos_4049_);
v_column_4052_ = lean_ctor_get(v_pos_4051_, 1);
lean_inc(v_column_4052_);
lean_dec_ref(v_pos_4051_);
v_column_4053_ = lean_ctor_get(v_savedPos_4050_, 1);
lean_inc(v_column_4053_);
lean_dec_ref(v_savedPos_4050_);
v___x_4054_ = lean_nat_dec_eq(v_column_4052_, v_column_4053_);
lean_dec(v_column_4053_);
lean_dec(v_column_4052_);
if (v___x_4054_ == 0)
{
lean_object* v___x_4055_; 
v___x_4055_ = l_Lean_Parser_ParserState_mkError(v_s_4043_, v_errorMsg_4041_);
return v___x_4055_;
}
else
{
lean_dec_ref(v_errorMsg_4041_);
return v_s_4043_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColEq(lean_object* v_errorMsg_4056_){
_start:
{
lean_object* v___x_4057_; lean_object* v___x_4058_; lean_object* v___x_4059_; 
v___x_4057_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4058_ = lean_alloc_closure((void*)(l_Lean_Parser_checkColEqFn), 3, 1);
lean_closure_set(v___x_4058_, 0, v_errorMsg_4056_);
v___x_4059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4059_, 0, v___x_4057_);
lean_ctor_set(v___x_4059_, 1, v___x_4058_);
return v___x_4059_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1(){
_start:
{
lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; 
v___x_4067_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__1));
v___x_4068_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___closed__2));
v___x_4069_ = l_Lean_addBuiltinDocString(v___x_4067_, v___x_4068_);
return v___x_4069_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1___boxed(lean_object* v_a_4070_){
_start:
{
lean_object* v_res_4071_; 
v_res_4071_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1();
return v_res_4071_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGeFn(lean_object* v_errorMsg_4072_, lean_object* v_c_4073_, lean_object* v_s_4074_){
_start:
{
lean_object* v_toCacheableParserContext_4075_; lean_object* v_savedPos_x3f_4076_; 
v_toCacheableParserContext_4075_ = lean_ctor_get(v_c_4073_, 2);
v_savedPos_x3f_4076_ = lean_ctor_get(v_toCacheableParserContext_4075_, 2);
lean_inc(v_savedPos_x3f_4076_);
if (lean_obj_tag(v_savedPos_x3f_4076_) == 0)
{
lean_dec_ref(v_c_4073_);
lean_dec_ref(v_errorMsg_4072_);
return v_s_4074_;
}
else
{
lean_object* v_toInputContext_4077_; lean_object* v_val_4078_; lean_object* v_fileMap_4079_; lean_object* v_pos_4080_; lean_object* v_savedPos_4081_; lean_object* v_column_4082_; lean_object* v_pos_4083_; lean_object* v_column_4084_; uint8_t v___x_4085_; 
v_toInputContext_4077_ = lean_ctor_get(v_c_4073_, 0);
lean_inc_ref(v_toInputContext_4077_);
lean_dec_ref(v_c_4073_);
v_val_4078_ = lean_ctor_get(v_savedPos_x3f_4076_, 0);
lean_inc(v_val_4078_);
lean_dec_ref_known(v_savedPos_x3f_4076_, 1);
v_fileMap_4079_ = lean_ctor_get(v_toInputContext_4077_, 2);
lean_inc_ref_n(v_fileMap_4079_, 2);
lean_dec_ref(v_toInputContext_4077_);
v_pos_4080_ = lean_ctor_get(v_s_4074_, 2);
v_savedPos_4081_ = l_Lean_FileMap_toPosition(v_fileMap_4079_, v_val_4078_);
lean_dec(v_val_4078_);
v_column_4082_ = lean_ctor_get(v_savedPos_4081_, 1);
lean_inc(v_column_4082_);
lean_dec_ref(v_savedPos_4081_);
v_pos_4083_ = l_Lean_FileMap_toPosition(v_fileMap_4079_, v_pos_4080_);
v_column_4084_ = lean_ctor_get(v_pos_4083_, 1);
lean_inc(v_column_4084_);
lean_dec_ref(v_pos_4083_);
v___x_4085_ = lean_nat_dec_le(v_column_4082_, v_column_4084_);
lean_dec(v_column_4084_);
lean_dec(v_column_4082_);
if (v___x_4085_ == 0)
{
lean_object* v___x_4086_; 
v___x_4086_ = l_Lean_Parser_ParserState_mkError(v_s_4074_, v_errorMsg_4072_);
return v___x_4086_;
}
else
{
lean_dec_ref(v_errorMsg_4072_);
return v_s_4074_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGe(lean_object* v_errorMsg_4087_){
_start:
{
lean_object* v___x_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; 
v___x_4088_ = ((lean_object*)(l_Lean_Parser_epsilonInfo));
v___x_4089_ = lean_alloc_closure((void*)(l_Lean_Parser_checkColGeFn), 3, 1);
lean_closure_set(v___x_4089_, 0, v_errorMsg_4087_);
v___x_4090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4090_, 0, v___x_4088_);
lean_ctor_set(v___x_4090_, 1, v___x_4089_);
return v___x_4090_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1(){
_start:
{
lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; 
v___x_4098_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__1));
v___x_4099_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___closed__2));
v___x_4100_ = l_Lean_addBuiltinDocString(v___x_4098_, v___x_4099_);
return v___x_4100_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1___boxed(lean_object* v_a_4101_){
_start:
{
lean_object* v_res_4102_; 
v_res_4102_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1();
return v_res_4102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGtFn(lean_object* v_errorMsg_4103_, lean_object* v_c_4104_, lean_object* v_s_4105_){
_start:
{
lean_object* v_toCacheableParserContext_4106_; lean_object* v_savedPos_x3f_4107_; 
v_toCacheableParserContext_4106_ = lean_ctor_get(v_c_4104_, 2);
v_savedPos_x3f_4107_ = lean_ctor_get(v_toCacheableParserContext_4106_, 2);
lean_inc(v_savedPos_x3f_4107_);
if (lean_obj_tag(v_savedPos_x3f_4107_) == 0)
{
lean_dec_ref(v_c_4104_);
lean_dec_ref(v_errorMsg_4103_);
return v_s_4105_;
}
else
{
lean_object* v_toInputContext_4108_; lean_object* v_val_4109_; lean_object* v_fileMap_4110_; lean_object* v_pos_4111_; lean_object* v_savedPos_4112_; lean_object* v_column_4113_; lean_object* v_pos_4114_; lean_object* v_column_4115_; uint8_t v___x_4116_; 
v_toInputContext_4108_ = lean_ctor_get(v_c_4104_, 0);
lean_inc_ref(v_toInputContext_4108_);
lean_dec_ref(v_c_4104_);
v_val_4109_ = lean_ctor_get(v_savedPos_x3f_4107_, 0);
lean_inc(v_val_4109_);
lean_dec_ref_known(v_savedPos_x3f_4107_, 1);
v_fileMap_4110_ = lean_ctor_get(v_toInputContext_4108_, 2);
lean_inc_ref_n(v_fileMap_4110_, 2);
lean_dec_ref(v_toInputContext_4108_);
v_pos_4111_ = lean_ctor_get(v_s_4105_, 2);
v_savedPos_4112_ = l_Lean_FileMap_toPosition(v_fileMap_4110_, v_val_4109_);
lean_dec(v_val_4109_);
v_column_4113_ = lean_ctor_get(v_savedPos_4112_, 1);
lean_inc(v_column_4113_);
lean_dec_ref(v_savedPos_4112_);
v_pos_4114_ = l_Lean_FileMap_toPosition(v_fileMap_4110_, v_pos_4111_);
v_column_4115_ = lean_ctor_get(v_pos_4114_, 1);
lean_inc(v_column_4115_);
lean_dec_ref(v_pos_4114_);
v___x_4116_ = lean_nat_dec_lt(v_column_4113_, v_column_4115_);
lean_dec(v_column_4115_);
lean_dec(v_column_4113_);
if (v___x_4116_ == 0)
{
lean_object* v___x_4117_; 
v___x_4117_ = l_Lean_Parser_ParserState_mkError(v_s_4105_, v_errorMsg_4103_);
return v___x_4117_;
}
else
{
lean_dec_ref(v_errorMsg_4103_);
return v_s_4105_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkColGt(lean_object* v_errorMsg_4118_){
_start:
{
lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; 
v___x_4119_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4120_ = lean_alloc_closure((void*)(l_Lean_Parser_checkColGtFn), 3, 1);
lean_closure_set(v___x_4120_, 0, v_errorMsg_4118_);
v___x_4121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4121_, 0, v___x_4119_);
lean_ctor_set(v___x_4121_, 1, v___x_4120_);
return v___x_4121_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1(){
_start:
{
lean_object* v___x_4129_; lean_object* v___x_4130_; lean_object* v___x_4131_; 
v___x_4129_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__1));
v___x_4130_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___closed__2));
v___x_4131_ = l_Lean_addBuiltinDocString(v___x_4129_, v___x_4130_);
return v___x_4131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1___boxed(lean_object* v_a_4132_){
_start:
{
lean_object* v_res_4133_; 
v_res_4133_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1();
return v_res_4133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLineEqFn(lean_object* v_errorMsg_4134_, lean_object* v_c_4135_, lean_object* v_s_4136_){
_start:
{
lean_object* v_toCacheableParserContext_4137_; lean_object* v_savedPos_x3f_4138_; 
v_toCacheableParserContext_4137_ = lean_ctor_get(v_c_4135_, 2);
v_savedPos_x3f_4138_ = lean_ctor_get(v_toCacheableParserContext_4137_, 2);
lean_inc(v_savedPos_x3f_4138_);
if (lean_obj_tag(v_savedPos_x3f_4138_) == 0)
{
lean_dec_ref(v_c_4135_);
lean_dec_ref(v_errorMsg_4134_);
return v_s_4136_;
}
else
{
lean_object* v_toInputContext_4139_; lean_object* v_val_4140_; lean_object* v_fileMap_4141_; lean_object* v_pos_4142_; lean_object* v_savedPos_4143_; lean_object* v_pos_4144_; lean_object* v_line_4145_; lean_object* v_line_4146_; uint8_t v___x_4147_; 
v_toInputContext_4139_ = lean_ctor_get(v_c_4135_, 0);
lean_inc_ref(v_toInputContext_4139_);
lean_dec_ref(v_c_4135_);
v_val_4140_ = lean_ctor_get(v_savedPos_x3f_4138_, 0);
lean_inc(v_val_4140_);
lean_dec_ref_known(v_savedPos_x3f_4138_, 1);
v_fileMap_4141_ = lean_ctor_get(v_toInputContext_4139_, 2);
lean_inc_ref_n(v_fileMap_4141_, 2);
lean_dec_ref(v_toInputContext_4139_);
v_pos_4142_ = lean_ctor_get(v_s_4136_, 2);
v_savedPos_4143_ = l_Lean_FileMap_toPosition(v_fileMap_4141_, v_val_4140_);
lean_dec(v_val_4140_);
v_pos_4144_ = l_Lean_FileMap_toPosition(v_fileMap_4141_, v_pos_4142_);
v_line_4145_ = lean_ctor_get(v_pos_4144_, 0);
lean_inc(v_line_4145_);
lean_dec_ref(v_pos_4144_);
v_line_4146_ = lean_ctor_get(v_savedPos_4143_, 0);
lean_inc(v_line_4146_);
lean_dec_ref(v_savedPos_4143_);
v___x_4147_ = lean_nat_dec_eq(v_line_4145_, v_line_4146_);
lean_dec(v_line_4146_);
lean_dec(v_line_4145_);
if (v___x_4147_ == 0)
{
lean_object* v___x_4148_; 
v___x_4148_ = l_Lean_Parser_ParserState_mkError(v_s_4136_, v_errorMsg_4134_);
return v___x_4148_;
}
else
{
lean_dec_ref(v_errorMsg_4134_);
return v_s_4136_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkLineEq(lean_object* v_errorMsg_4149_){
_start:
{
lean_object* v___x_4150_; lean_object* v___x_4151_; lean_object* v___x_4152_; 
v___x_4150_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4151_ = lean_alloc_closure((void*)(l_Lean_Parser_checkLineEqFn), 3, 1);
lean_closure_set(v___x_4151_, 0, v_errorMsg_4149_);
v___x_4152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4152_, 0, v___x_4150_);
lean_ctor_set(v___x_4152_, 1, v___x_4151_);
return v___x_4152_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1(){
_start:
{
lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; 
v___x_4160_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__1));
v___x_4161_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___closed__2));
v___x_4162_ = l_Lean_addBuiltinDocString(v___x_4160_, v___x_4161_);
return v___x_4162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1___boxed(lean_object* v_a_4163_){
_start:
{
lean_object* v_res_4164_; 
v_res_4164_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1();
return v_res_4164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__0(lean_object* v___y_4165_, lean_object* v_x_4166_){
_start:
{
lean_object* v_prec_4167_; lean_object* v_quotDepth_4168_; uint8_t v_suppressInsideQuot_4169_; lean_object* v_forbiddenTks_4170_; lean_object* v___x_4172_; uint8_t v_isShared_4173_; uint8_t v_isSharedCheck_4179_; 
v_prec_4167_ = lean_ctor_get(v_x_4166_, 0);
v_quotDepth_4168_ = lean_ctor_get(v_x_4166_, 1);
v_suppressInsideQuot_4169_ = lean_ctor_get_uint8(v_x_4166_, sizeof(void*)*4);
v_forbiddenTks_4170_ = lean_ctor_get(v_x_4166_, 3);
v_isSharedCheck_4179_ = !lean_is_exclusive(v_x_4166_);
if (v_isSharedCheck_4179_ == 0)
{
lean_object* v_unused_4180_; 
v_unused_4180_ = lean_ctor_get(v_x_4166_, 2);
lean_dec(v_unused_4180_);
v___x_4172_ = v_x_4166_;
v_isShared_4173_ = v_isSharedCheck_4179_;
goto v_resetjp_4171_;
}
else
{
lean_inc(v_forbiddenTks_4170_);
lean_inc(v_quotDepth_4168_);
lean_inc(v_prec_4167_);
lean_dec(v_x_4166_);
v___x_4172_ = lean_box(0);
v_isShared_4173_ = v_isSharedCheck_4179_;
goto v_resetjp_4171_;
}
v_resetjp_4171_:
{
lean_object* v_pos_4174_; lean_object* v___x_4175_; lean_object* v___x_4177_; 
v_pos_4174_ = lean_ctor_get(v___y_4165_, 2);
lean_inc(v_pos_4174_);
v___x_4175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4175_, 0, v_pos_4174_);
if (v_isShared_4173_ == 0)
{
lean_ctor_set(v___x_4172_, 2, v___x_4175_);
v___x_4177_ = v___x_4172_;
goto v_reusejp_4176_;
}
else
{
lean_object* v_reuseFailAlloc_4178_; 
v_reuseFailAlloc_4178_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4178_, 0, v_prec_4167_);
lean_ctor_set(v_reuseFailAlloc_4178_, 1, v_quotDepth_4168_);
lean_ctor_set(v_reuseFailAlloc_4178_, 2, v___x_4175_);
lean_ctor_set(v_reuseFailAlloc_4178_, 3, v_forbiddenTks_4170_);
lean_ctor_set_uint8(v_reuseFailAlloc_4178_, sizeof(void*)*4, v_suppressInsideQuot_4169_);
v___x_4177_ = v_reuseFailAlloc_4178_;
goto v_reusejp_4176_;
}
v_reusejp_4176_:
{
return v___x_4177_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__0___boxed(lean_object* v___y_4181_, lean_object* v_x_4182_){
_start:
{
lean_object* v_res_4183_; 
v_res_4183_ = l_Lean_Parser_withPosition___lam__0(v___y_4181_, v_x_4182_);
lean_dec_ref(v___y_4181_);
return v_res_4183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition___lam__1(lean_object* v_fn_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_){
_start:
{
lean_object* v___f_4187_; lean_object* v___x_4188_; 
lean_inc_ref(v___y_4186_);
v___f_4187_ = lean_alloc_closure((void*)(l_Lean_Parser_withPosition___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4187_, 0, v___y_4186_);
v___x_4188_ = l_Lean_Parser_adaptCacheableContextFn(v___f_4187_, v_fn_4184_, v___y_4185_, v___y_4186_);
return v___x_4188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPosition(lean_object* v_p_4189_){
_start:
{
lean_object* v_info_4190_; lean_object* v_fn_4191_; lean_object* v___x_4193_; uint8_t v_isShared_4194_; uint8_t v_isSharedCheck_4199_; 
v_info_4190_ = lean_ctor_get(v_p_4189_, 0);
v_fn_4191_ = lean_ctor_get(v_p_4189_, 1);
v_isSharedCheck_4199_ = !lean_is_exclusive(v_p_4189_);
if (v_isSharedCheck_4199_ == 0)
{
v___x_4193_ = v_p_4189_;
v_isShared_4194_ = v_isSharedCheck_4199_;
goto v_resetjp_4192_;
}
else
{
lean_inc(v_fn_4191_);
lean_inc(v_info_4190_);
lean_dec(v_p_4189_);
v___x_4193_ = lean_box(0);
v_isShared_4194_ = v_isSharedCheck_4199_;
goto v_resetjp_4192_;
}
v_resetjp_4192_:
{
lean_object* v___f_4195_; lean_object* v___x_4197_; 
v___f_4195_ = lean_alloc_closure((void*)(l_Lean_Parser_withPosition___lam__1), 3, 1);
lean_closure_set(v___f_4195_, 0, v_fn_4191_);
if (v_isShared_4194_ == 0)
{
lean_ctor_set(v___x_4193_, 1, v___f_4195_);
v___x_4197_ = v___x_4193_;
goto v_reusejp_4196_;
}
else
{
lean_object* v_reuseFailAlloc_4198_; 
v_reuseFailAlloc_4198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4198_, 0, v_info_4190_);
lean_ctor_set(v_reuseFailAlloc_4198_, 1, v___f_4195_);
v___x_4197_ = v_reuseFailAlloc_4198_;
goto v_reusejp_4196_;
}
v_reusejp_4196_:
{
return v___x_4197_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1(){
_start:
{
lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; 
v___x_4207_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__1));
v___x_4208_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___closed__2));
v___x_4209_ = l_Lean_addBuiltinDocString(v___x_4207_, v___x_4208_);
return v___x_4209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1___boxed(lean_object* v_a_4210_){
_start:
{
lean_object* v_res_4211_; 
v_res_4211_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1();
return v_res_4211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__0(lean_object* v_prev_4212_, lean_object* v_pos_4213_, lean_object* v_c_4214_){
_start:
{
uint8_t v___x_4215_; 
v___x_4215_ = l_Lean_Parser_checkTailLinebreak(v_prev_4212_);
if (v___x_4215_ == 0)
{
lean_dec(v_pos_4213_);
return v_c_4214_;
}
else
{
lean_object* v_prec_4216_; lean_object* v_quotDepth_4217_; uint8_t v_suppressInsideQuot_4218_; lean_object* v_forbiddenTks_4219_; lean_object* v___x_4221_; uint8_t v_isShared_4222_; uint8_t v_isSharedCheck_4227_; 
v_prec_4216_ = lean_ctor_get(v_c_4214_, 0);
v_quotDepth_4217_ = lean_ctor_get(v_c_4214_, 1);
v_suppressInsideQuot_4218_ = lean_ctor_get_uint8(v_c_4214_, sizeof(void*)*4);
v_forbiddenTks_4219_ = lean_ctor_get(v_c_4214_, 3);
v_isSharedCheck_4227_ = !lean_is_exclusive(v_c_4214_);
if (v_isSharedCheck_4227_ == 0)
{
lean_object* v_unused_4228_; 
v_unused_4228_ = lean_ctor_get(v_c_4214_, 2);
lean_dec(v_unused_4228_);
v___x_4221_ = v_c_4214_;
v_isShared_4222_ = v_isSharedCheck_4227_;
goto v_resetjp_4220_;
}
else
{
lean_inc(v_forbiddenTks_4219_);
lean_inc(v_quotDepth_4217_);
lean_inc(v_prec_4216_);
lean_dec(v_c_4214_);
v___x_4221_ = lean_box(0);
v_isShared_4222_ = v_isSharedCheck_4227_;
goto v_resetjp_4220_;
}
v_resetjp_4220_:
{
lean_object* v___x_4223_; lean_object* v___x_4225_; 
v___x_4223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4223_, 0, v_pos_4213_);
if (v_isShared_4222_ == 0)
{
lean_ctor_set(v___x_4221_, 2, v___x_4223_);
v___x_4225_ = v___x_4221_;
goto v_reusejp_4224_;
}
else
{
lean_object* v_reuseFailAlloc_4226_; 
v_reuseFailAlloc_4226_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4226_, 0, v_prec_4216_);
lean_ctor_set(v_reuseFailAlloc_4226_, 1, v_quotDepth_4217_);
lean_ctor_set(v_reuseFailAlloc_4226_, 2, v___x_4223_);
lean_ctor_set(v_reuseFailAlloc_4226_, 3, v_forbiddenTks_4219_);
lean_ctor_set_uint8(v_reuseFailAlloc_4226_, sizeof(void*)*4, v_suppressInsideQuot_4218_);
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
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__0___boxed(lean_object* v_prev_4229_, lean_object* v_pos_4230_, lean_object* v_c_4231_){
_start:
{
lean_object* v_res_4232_; 
v_res_4232_ = l_Lean_Parser_withPositionAfterLinebreak___lam__0(v_prev_4229_, v_pos_4230_, v_c_4231_);
lean_dec(v_prev_4229_);
return v_res_4232_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak___lam__1(lean_object* v_fn_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_){
_start:
{
lean_object* v_stxStack_4236_; lean_object* v_pos_4237_; lean_object* v_prev_4238_; lean_object* v___f_4239_; lean_object* v___x_4240_; 
v_stxStack_4236_ = lean_ctor_get(v___y_4235_, 0);
v_pos_4237_ = lean_ctor_get(v___y_4235_, 2);
v_prev_4238_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_4236_);
lean_inc(v_pos_4237_);
v___f_4239_ = lean_alloc_closure((void*)(l_Lean_Parser_withPositionAfterLinebreak___lam__0___boxed), 3, 2);
lean_closure_set(v___f_4239_, 0, v_prev_4238_);
lean_closure_set(v___f_4239_, 1, v_pos_4237_);
v___x_4240_ = l_Lean_Parser_adaptCacheableContextFn(v___f_4239_, v_fn_4233_, v___y_4234_, v___y_4235_);
return v___x_4240_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withPositionAfterLinebreak(lean_object* v_p_4241_){
_start:
{
lean_object* v_info_4242_; lean_object* v_fn_4243_; lean_object* v___x_4245_; uint8_t v_isShared_4246_; uint8_t v_isSharedCheck_4251_; 
v_info_4242_ = lean_ctor_get(v_p_4241_, 0);
v_fn_4243_ = lean_ctor_get(v_p_4241_, 1);
v_isSharedCheck_4251_ = !lean_is_exclusive(v_p_4241_);
if (v_isSharedCheck_4251_ == 0)
{
v___x_4245_ = v_p_4241_;
v_isShared_4246_ = v_isSharedCheck_4251_;
goto v_resetjp_4244_;
}
else
{
lean_inc(v_fn_4243_);
lean_inc(v_info_4242_);
lean_dec(v_p_4241_);
v___x_4245_ = lean_box(0);
v_isShared_4246_ = v_isSharedCheck_4251_;
goto v_resetjp_4244_;
}
v_resetjp_4244_:
{
lean_object* v___f_4247_; lean_object* v___x_4249_; 
v___f_4247_ = lean_alloc_closure((void*)(l_Lean_Parser_withPositionAfterLinebreak___lam__1), 3, 1);
lean_closure_set(v___f_4247_, 0, v_fn_4243_);
if (v_isShared_4246_ == 0)
{
lean_ctor_set(v___x_4245_, 1, v___f_4247_);
v___x_4249_ = v___x_4245_;
goto v_reusejp_4248_;
}
else
{
lean_object* v_reuseFailAlloc_4250_; 
v_reuseFailAlloc_4250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4250_, 0, v_info_4242_);
lean_ctor_set(v_reuseFailAlloc_4250_, 1, v___f_4247_);
v___x_4249_ = v_reuseFailAlloc_4250_;
goto v_reusejp_4248_;
}
v_reusejp_4248_:
{
return v___x_4249_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutPosition___lam__0(lean_object* v_x_4252_){
_start:
{
lean_object* v_prec_4253_; lean_object* v_quotDepth_4254_; uint8_t v_suppressInsideQuot_4255_; lean_object* v_forbiddenTks_4256_; lean_object* v___x_4258_; uint8_t v_isShared_4259_; uint8_t v_isSharedCheck_4264_; 
v_prec_4253_ = lean_ctor_get(v_x_4252_, 0);
v_quotDepth_4254_ = lean_ctor_get(v_x_4252_, 1);
v_suppressInsideQuot_4255_ = lean_ctor_get_uint8(v_x_4252_, sizeof(void*)*4);
v_forbiddenTks_4256_ = lean_ctor_get(v_x_4252_, 3);
v_isSharedCheck_4264_ = !lean_is_exclusive(v_x_4252_);
if (v_isSharedCheck_4264_ == 0)
{
lean_object* v_unused_4265_; 
v_unused_4265_ = lean_ctor_get(v_x_4252_, 2);
lean_dec(v_unused_4265_);
v___x_4258_ = v_x_4252_;
v_isShared_4259_ = v_isSharedCheck_4264_;
goto v_resetjp_4257_;
}
else
{
lean_inc(v_forbiddenTks_4256_);
lean_inc(v_quotDepth_4254_);
lean_inc(v_prec_4253_);
lean_dec(v_x_4252_);
v___x_4258_ = lean_box(0);
v_isShared_4259_ = v_isSharedCheck_4264_;
goto v_resetjp_4257_;
}
v_resetjp_4257_:
{
lean_object* v___x_4260_; lean_object* v___x_4262_; 
v___x_4260_ = lean_box(0);
if (v_isShared_4259_ == 0)
{
lean_ctor_set(v___x_4258_, 2, v___x_4260_);
v___x_4262_ = v___x_4258_;
goto v_reusejp_4261_;
}
else
{
lean_object* v_reuseFailAlloc_4263_; 
v_reuseFailAlloc_4263_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4263_, 0, v_prec_4253_);
lean_ctor_set(v_reuseFailAlloc_4263_, 1, v_quotDepth_4254_);
lean_ctor_set(v_reuseFailAlloc_4263_, 2, v___x_4260_);
lean_ctor_set(v_reuseFailAlloc_4263_, 3, v_forbiddenTks_4256_);
lean_ctor_set_uint8(v_reuseFailAlloc_4263_, sizeof(void*)*4, v_suppressInsideQuot_4255_);
v___x_4262_ = v_reuseFailAlloc_4263_;
goto v_reusejp_4261_;
}
v_reusejp_4261_:
{
return v___x_4262_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutPosition(lean_object* v_p_4267_){
_start:
{
lean_object* v___f_4268_; lean_object* v___x_4269_; 
v___f_4268_ = ((lean_object*)(l_Lean_Parser_withoutPosition___closed__0));
v___x_4269_ = l_Lean_Parser_adaptCacheableContext(v___f_4268_, v_p_4267_);
return v___x_4269_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1(){
_start:
{
lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; 
v___x_4277_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__1));
v___x_4278_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___closed__2));
v___x_4279_ = l_Lean_addBuiltinDocString(v___x_4277_, v___x_4278_);
return v___x_4279_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1___boxed(lean_object* v_a_4280_){
_start:
{
lean_object* v_res_4281_; 
v_res_4281_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1();
return v_res_4281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbidden___lam__0(lean_object* v_tk_4282_, lean_object* v_c_4283_){
_start:
{
lean_object* v_prec_4284_; lean_object* v_quotDepth_4285_; uint8_t v_suppressInsideQuot_4286_; lean_object* v_savedPos_x3f_4287_; lean_object* v_forbiddenTks_4288_; uint8_t v___x_4289_; 
v_prec_4284_ = lean_ctor_get(v_c_4283_, 0);
v_quotDepth_4285_ = lean_ctor_get(v_c_4283_, 1);
v_suppressInsideQuot_4286_ = lean_ctor_get_uint8(v_c_4283_, sizeof(void*)*4);
v_savedPos_x3f_4287_ = lean_ctor_get(v_c_4283_, 2);
v_forbiddenTks_4288_ = lean_ctor_get(v_c_4283_, 3);
v___x_4289_ = l_Array_contains___at___00Lean_Parser_mkTokenAndFixPos_spec__0(v_forbiddenTks_4288_, v_tk_4282_);
if (v___x_4289_ == 0)
{
lean_object* v___x_4291_; uint8_t v_isShared_4292_; uint8_t v_isSharedCheck_4297_; 
lean_inc_ref(v_forbiddenTks_4288_);
lean_inc(v_savedPos_x3f_4287_);
lean_inc(v_quotDepth_4285_);
lean_inc(v_prec_4284_);
v_isSharedCheck_4297_ = !lean_is_exclusive(v_c_4283_);
if (v_isSharedCheck_4297_ == 0)
{
lean_object* v_unused_4298_; lean_object* v_unused_4299_; lean_object* v_unused_4300_; lean_object* v_unused_4301_; 
v_unused_4298_ = lean_ctor_get(v_c_4283_, 3);
lean_dec(v_unused_4298_);
v_unused_4299_ = lean_ctor_get(v_c_4283_, 2);
lean_dec(v_unused_4299_);
v_unused_4300_ = lean_ctor_get(v_c_4283_, 1);
lean_dec(v_unused_4300_);
v_unused_4301_ = lean_ctor_get(v_c_4283_, 0);
lean_dec(v_unused_4301_);
v___x_4291_ = v_c_4283_;
v_isShared_4292_ = v_isSharedCheck_4297_;
goto v_resetjp_4290_;
}
else
{
lean_dec(v_c_4283_);
v___x_4291_ = lean_box(0);
v_isShared_4292_ = v_isSharedCheck_4297_;
goto v_resetjp_4290_;
}
v_resetjp_4290_:
{
lean_object* v___x_4293_; lean_object* v___x_4295_; 
v___x_4293_ = lean_array_push(v_forbiddenTks_4288_, v_tk_4282_);
if (v_isShared_4292_ == 0)
{
lean_ctor_set(v___x_4291_, 3, v___x_4293_);
v___x_4295_ = v___x_4291_;
goto v_reusejp_4294_;
}
else
{
lean_object* v_reuseFailAlloc_4296_; 
v_reuseFailAlloc_4296_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4296_, 0, v_prec_4284_);
lean_ctor_set(v_reuseFailAlloc_4296_, 1, v_quotDepth_4285_);
lean_ctor_set(v_reuseFailAlloc_4296_, 2, v_savedPos_x3f_4287_);
lean_ctor_set(v_reuseFailAlloc_4296_, 3, v___x_4293_);
lean_ctor_set_uint8(v_reuseFailAlloc_4296_, sizeof(void*)*4, v_suppressInsideQuot_4286_);
v___x_4295_ = v_reuseFailAlloc_4296_;
goto v_reusejp_4294_;
}
v_reusejp_4294_:
{
return v___x_4295_;
}
}
}
else
{
lean_dec_ref(v_tk_4282_);
return v_c_4283_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbidden(lean_object* v_tk_4302_, lean_object* v_p_4303_){
_start:
{
lean_object* v___f_4304_; lean_object* v___x_4305_; 
v___f_4304_ = lean_alloc_closure((void*)(l_Lean_Parser_withForbidden___lam__0), 2, 1);
lean_closure_set(v___f_4304_, 0, v_tk_4302_);
v___x_4305_ = l_Lean_Parser_adaptCacheableContext(v___f_4304_, v_p_4303_);
return v___x_4305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1(){
_start:
{
lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; 
v___x_4313_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__1));
v___x_4314_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___closed__2));
v___x_4315_ = l_Lean_addBuiltinDocString(v___x_4313_, v___x_4314_);
return v___x_4315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1___boxed(lean_object* v_a_4316_){
_start:
{
lean_object* v_res_4317_; 
v_res_4317_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1();
return v_res_4317_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0(lean_object* v_a_4318_, lean_object* v_as_4319_, size_t v_i_4320_, size_t v_stop_4321_){
_start:
{
uint8_t v___x_4322_; 
v___x_4322_ = lean_usize_dec_eq(v_i_4320_, v_stop_4321_);
if (v___x_4322_ == 0)
{
lean_object* v___x_4323_; uint8_t v___x_4324_; 
v___x_4323_ = lean_array_uget_borrowed(v_as_4319_, v_i_4320_);
v___x_4324_ = lean_string_dec_eq(v___x_4323_, v_a_4318_);
if (v___x_4324_ == 0)
{
size_t v___x_4325_; size_t v___x_4326_; 
v___x_4325_ = ((size_t)1ULL);
v___x_4326_ = lean_usize_add(v_i_4320_, v___x_4325_);
v_i_4320_ = v___x_4326_;
goto _start;
}
else
{
return v___x_4324_;
}
}
else
{
uint8_t v___x_4328_; 
v___x_4328_ = 0;
return v___x_4328_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0___boxed(lean_object* v_a_4329_, lean_object* v_as_4330_, lean_object* v_i_4331_, lean_object* v_stop_4332_){
_start:
{
size_t v_i_boxed_4333_; size_t v_stop_boxed_4334_; uint8_t v_res_4335_; lean_object* v_r_4336_; 
v_i_boxed_4333_ = lean_unbox_usize(v_i_4331_);
lean_dec(v_i_4331_);
v_stop_boxed_4334_ = lean_unbox_usize(v_stop_4332_);
lean_dec(v_stop_4332_);
v_res_4335_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0(v_a_4329_, v_as_4330_, v_i_boxed_4333_, v_stop_boxed_4334_);
lean_dec_ref(v_as_4330_);
lean_dec_ref(v_a_4329_);
v_r_4336_ = lean_box(v_res_4335_);
return v_r_4336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1(lean_object* v_size_4337_, lean_object* v_as_4338_, size_t v_sz_4339_, size_t v_i_4340_, lean_object* v_b_4341_){
_start:
{
lean_object* v_a_4343_; uint8_t v___x_4347_; 
v___x_4347_ = lean_usize_dec_lt(v_i_4340_, v_sz_4339_);
if (v___x_4347_ == 0)
{
lean_dec(v_size_4337_);
return v_b_4341_;
}
else
{
lean_object* v_a_4348_; lean_object* v___x_4351_; lean_object* v___y_4353_; uint8_t v___x_4358_; 
v_a_4348_ = lean_array_uget_borrowed(v_as_4338_, v_i_4340_);
v___x_4351_ = lean_unsigned_to_nat(0u);
v___x_4358_ = lean_nat_dec_lt(v___x_4351_, v_size_4337_);
if (v___x_4358_ == 0)
{
goto v___jp_4349_;
}
else
{
lean_object* v___x_4359_; uint8_t v___x_4360_; 
v___x_4359_ = lean_array_get_size(v_b_4341_);
v___x_4360_ = lean_nat_dec_le(v_size_4337_, v___x_4359_);
if (v___x_4360_ == 0)
{
v___y_4353_ = v___x_4359_;
goto v___jp_4352_;
}
else
{
lean_inc(v_size_4337_);
v___y_4353_ = v_size_4337_;
goto v___jp_4352_;
}
}
v___jp_4349_:
{
lean_object* v___x_4350_; 
lean_inc(v_a_4348_);
v___x_4350_ = lean_array_push(v_b_4341_, v_a_4348_);
v_a_4343_ = v___x_4350_;
goto v___jp_4342_;
}
v___jp_4352_:
{
uint8_t v___x_4354_; 
v___x_4354_ = lean_nat_dec_lt(v___x_4351_, v___y_4353_);
if (v___x_4354_ == 0)
{
lean_dec(v___y_4353_);
goto v___jp_4349_;
}
else
{
size_t v___x_4355_; size_t v___x_4356_; uint8_t v___x_4357_; 
v___x_4355_ = ((size_t)0ULL);
v___x_4356_ = lean_usize_of_nat(v___y_4353_);
lean_dec(v___y_4353_);
v___x_4357_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__0(v_a_4348_, v_b_4341_, v___x_4355_, v___x_4356_);
if (v___x_4357_ == 0)
{
goto v___jp_4349_;
}
else
{
v_a_4343_ = v_b_4341_;
goto v___jp_4342_;
}
}
}
}
v___jp_4342_:
{
size_t v___x_4344_; size_t v___x_4345_; 
v___x_4344_ = ((size_t)1ULL);
v___x_4345_ = lean_usize_add(v_i_4340_, v___x_4344_);
v_i_4340_ = v___x_4345_;
v_b_4341_ = v_a_4343_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1___boxed(lean_object* v_size_4361_, lean_object* v_as_4362_, lean_object* v_sz_4363_, lean_object* v_i_4364_, lean_object* v_b_4365_){
_start:
{
size_t v_sz_boxed_4366_; size_t v_i_boxed_4367_; lean_object* v_res_4368_; 
v_sz_boxed_4366_ = lean_unbox_usize(v_sz_4363_);
lean_dec(v_sz_4363_);
v_i_boxed_4367_ = lean_unbox_usize(v_i_4364_);
lean_dec(v_i_4364_);
v_res_4368_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1(v_size_4361_, v_as_4362_, v_sz_boxed_4366_, v_i_boxed_4367_, v_b_4365_);
lean_dec_ref(v_as_4362_);
return v_res_4368_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks(lean_object* v_init_4369_, lean_object* v_tks_4370_){
_start:
{
lean_object* v_size_4371_; size_t v_sz_4372_; size_t v___x_4373_; lean_object* v___x_4374_; 
v_size_4371_ = lean_array_get_size(v_init_4369_);
v_sz_4372_ = lean_array_size(v_tks_4370_);
v___x_4373_ = ((size_t)0ULL);
v___x_4374_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks_spec__1(v_size_4371_, v_tks_4370_, v_sz_4372_, v___x_4373_, v_init_4369_);
return v___x_4374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks___boxed(lean_object* v_init_4375_, lean_object* v_tks_4376_){
_start:
{
lean_object* v_res_4377_; 
v_res_4377_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks(v_init_4375_, v_tks_4376_);
lean_dec_ref(v_tks_4376_);
return v_res_4377_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__8(void){
_start:
{
lean_object* v___x_4399_; lean_object* v___x_4400_; 
v___x_4399_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__6));
v___x_4400_ = l_Lean_mkAtom(v___x_4399_);
return v___x_4400_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__9(void){
_start:
{
lean_object* v___x_4401_; lean_object* v___x_4402_; lean_object* v___x_4403_; 
v___x_4401_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__8, &l_Lean_Parser_withForbiddens___auto__1___closed__8_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__8);
v___x_4402_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4403_ = lean_array_push(v___x_4402_, v___x_4401_);
return v___x_4403_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__13(void){
_start:
{
lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; 
v___x_4414_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__12));
v___x_4415_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4416_ = lean_array_push(v___x_4415_, v___x_4414_);
return v___x_4416_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__14(void){
_start:
{
lean_object* v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; 
v___x_4417_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__13, &l_Lean_Parser_withForbiddens___auto__1___closed__13_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__13);
v___x_4418_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__11));
v___x_4419_ = lean_box(2);
v___x_4420_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4420_, 0, v___x_4419_);
lean_ctor_set(v___x_4420_, 1, v___x_4418_);
lean_ctor_set(v___x_4420_, 2, v___x_4417_);
return v___x_4420_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__15(void){
_start:
{
lean_object* v___x_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; 
v___x_4421_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__14, &l_Lean_Parser_withForbiddens___auto__1___closed__14_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__14);
v___x_4422_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__9, &l_Lean_Parser_withForbiddens___auto__1___closed__9_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__9);
v___x_4423_ = lean_array_push(v___x_4422_, v___x_4421_);
return v___x_4423_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__16(void){
_start:
{
lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; 
v___x_4424_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__15, &l_Lean_Parser_withForbiddens___auto__1___closed__15_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__15);
v___x_4425_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__7));
v___x_4426_ = lean_box(2);
v___x_4427_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4427_, 0, v___x_4426_);
lean_ctor_set(v___x_4427_, 1, v___x_4425_);
lean_ctor_set(v___x_4427_, 2, v___x_4424_);
return v___x_4427_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__17(void){
_start:
{
lean_object* v___x_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; 
v___x_4428_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__16, &l_Lean_Parser_withForbiddens___auto__1___closed__16_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__16);
v___x_4429_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4430_ = lean_array_push(v___x_4429_, v___x_4428_);
return v___x_4430_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__18(void){
_start:
{
lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; 
v___x_4431_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__17, &l_Lean_Parser_withForbiddens___auto__1___closed__17_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__17);
v___x_4432_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_4433_ = lean_box(2);
v___x_4434_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4434_, 0, v___x_4433_);
lean_ctor_set(v___x_4434_, 1, v___x_4432_);
lean_ctor_set(v___x_4434_, 2, v___x_4431_);
return v___x_4434_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__19(void){
_start:
{
lean_object* v___x_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; 
v___x_4435_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__18, &l_Lean_Parser_withForbiddens___auto__1___closed__18_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__18);
v___x_4436_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4437_ = lean_array_push(v___x_4436_, v___x_4435_);
return v___x_4437_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__20(void){
_start:
{
lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___x_4440_; lean_object* v___x_4441_; 
v___x_4438_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__19, &l_Lean_Parser_withForbiddens___auto__1___closed__19_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__19);
v___x_4439_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__5));
v___x_4440_ = lean_box(2);
v___x_4441_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4441_, 0, v___x_4440_);
lean_ctor_set(v___x_4441_, 1, v___x_4439_);
lean_ctor_set(v___x_4441_, 2, v___x_4438_);
return v___x_4441_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__21(void){
_start:
{
lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; 
v___x_4442_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__20, &l_Lean_Parser_withForbiddens___auto__1___closed__20_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__20);
v___x_4443_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__3));
v___x_4444_ = lean_array_push(v___x_4443_, v___x_4442_);
return v___x_4444_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1___closed__22(void){
_start:
{
lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; 
v___x_4445_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__21, &l_Lean_Parser_withForbiddens___auto__1___closed__21_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__21);
v___x_4446_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__2));
v___x_4447_ = lean_box(2);
v___x_4448_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_4448_, 0, v___x_4447_);
lean_ctor_set(v___x_4448_, 1, v___x_4446_);
lean_ctor_set(v___x_4448_, 2, v___x_4445_);
return v___x_4448_;
}
}
static lean_object* _init_l_Lean_Parser_withForbiddens___auto__1(void){
_start:
{
lean_object* v___x_4449_; 
v___x_4449_ = lean_obj_once(&l_Lean_Parser_withForbiddens___auto__1___closed__22, &l_Lean_Parser_withForbiddens___auto__1___closed__22_once, _init_l_Lean_Parser_withForbiddens___auto__1___closed__22);
return v___x_4449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens___redArg___lam__0(lean_object* v_tks_4450_, lean_object* v_c_4451_){
_start:
{
lean_object* v_prec_4452_; lean_object* v_quotDepth_4453_; uint8_t v_suppressInsideQuot_4454_; lean_object* v_savedPos_x3f_4455_; lean_object* v_forbiddenTks_4456_; lean_object* v___x_4458_; uint8_t v_isShared_4459_; uint8_t v_isSharedCheck_4470_; 
v_prec_4452_ = lean_ctor_get(v_c_4451_, 0);
v_quotDepth_4453_ = lean_ctor_get(v_c_4451_, 1);
v_suppressInsideQuot_4454_ = lean_ctor_get_uint8(v_c_4451_, sizeof(void*)*4);
v_savedPos_x3f_4455_ = lean_ctor_get(v_c_4451_, 2);
v_forbiddenTks_4456_ = lean_ctor_get(v_c_4451_, 3);
v_isSharedCheck_4470_ = !lean_is_exclusive(v_c_4451_);
if (v_isSharedCheck_4470_ == 0)
{
v___x_4458_ = v_c_4451_;
v_isShared_4459_ = v_isSharedCheck_4470_;
goto v_resetjp_4457_;
}
else
{
lean_inc(v_forbiddenTks_4456_);
lean_inc(v_savedPos_x3f_4455_);
lean_inc(v_quotDepth_4453_);
lean_inc(v_prec_4452_);
lean_dec(v_c_4451_);
v___x_4458_ = lean_box(0);
v_isShared_4459_ = v_isSharedCheck_4470_;
goto v_resetjp_4457_;
}
v_resetjp_4457_:
{
lean_object* v___x_4460_; lean_object* v___x_4461_; uint8_t v___x_4462_; 
v___x_4460_ = lean_array_get_size(v_forbiddenTks_4456_);
v___x_4461_ = lean_unsigned_to_nat(0u);
v___x_4462_ = lean_nat_dec_eq(v___x_4460_, v___x_4461_);
if (v___x_4462_ == 0)
{
lean_object* v___x_4463_; lean_object* v___x_4465_; 
v___x_4463_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mergeForbiddenTks(v_forbiddenTks_4456_, v_tks_4450_);
lean_dec_ref(v_tks_4450_);
if (v_isShared_4459_ == 0)
{
lean_ctor_set(v___x_4458_, 3, v___x_4463_);
v___x_4465_ = v___x_4458_;
goto v_reusejp_4464_;
}
else
{
lean_object* v_reuseFailAlloc_4466_; 
v_reuseFailAlloc_4466_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4466_, 0, v_prec_4452_);
lean_ctor_set(v_reuseFailAlloc_4466_, 1, v_quotDepth_4453_);
lean_ctor_set(v_reuseFailAlloc_4466_, 2, v_savedPos_x3f_4455_);
lean_ctor_set(v_reuseFailAlloc_4466_, 3, v___x_4463_);
lean_ctor_set_uint8(v_reuseFailAlloc_4466_, sizeof(void*)*4, v_suppressInsideQuot_4454_);
v___x_4465_ = v_reuseFailAlloc_4466_;
goto v_reusejp_4464_;
}
v_reusejp_4464_:
{
return v___x_4465_;
}
}
else
{
lean_object* v___x_4468_; 
lean_dec_ref(v_forbiddenTks_4456_);
if (v_isShared_4459_ == 0)
{
lean_ctor_set(v___x_4458_, 3, v_tks_4450_);
v___x_4468_ = v___x_4458_;
goto v_reusejp_4467_;
}
else
{
lean_object* v_reuseFailAlloc_4469_; 
v_reuseFailAlloc_4469_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4469_, 0, v_prec_4452_);
lean_ctor_set(v_reuseFailAlloc_4469_, 1, v_quotDepth_4453_);
lean_ctor_set(v_reuseFailAlloc_4469_, 2, v_savedPos_x3f_4455_);
lean_ctor_set(v_reuseFailAlloc_4469_, 3, v_tks_4450_);
lean_ctor_set_uint8(v_reuseFailAlloc_4469_, sizeof(void*)*4, v_suppressInsideQuot_4454_);
v___x_4468_ = v_reuseFailAlloc_4469_;
goto v_reusejp_4467_;
}
v_reusejp_4467_:
{
return v___x_4468_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens___redArg(lean_object* v_tks_4471_, lean_object* v_p_4472_){
_start:
{
lean_object* v___f_4473_; lean_object* v___x_4474_; 
v___f_4473_ = lean_alloc_closure((void*)(l_Lean_Parser_withForbiddens___redArg___lam__0), 2, 1);
lean_closure_set(v___f_4473_, 0, v_tks_4471_);
v___x_4474_ = l_Lean_Parser_adaptCacheableContext(v___f_4473_, v_p_4472_);
return v___x_4474_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withForbiddens(lean_object* v_tks_4475_, lean_object* v_p_4476_, lean_object* v___h_4477_){
_start:
{
lean_object* v___x_4478_; 
v___x_4478_ = l_Lean_Parser_withForbiddens___redArg(v_tks_4475_, v_p_4476_);
return v___x_4478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1(){
_start:
{
lean_object* v___x_4486_; lean_object* v___x_4487_; lean_object* v___x_4488_; 
v___x_4486_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__1));
v___x_4487_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___closed__2));
v___x_4488_ = l_Lean_addBuiltinDocString(v___x_4486_, v___x_4487_);
return v___x_4488_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1___boxed(lean_object* v_a_4489_){
_start:
{
lean_object* v_res_4490_; 
v_res_4490_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1();
return v_res_4490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutForbidden___lam__0(lean_object* v_x_4493_){
_start:
{
lean_object* v_prec_4494_; lean_object* v_quotDepth_4495_; uint8_t v_suppressInsideQuot_4496_; lean_object* v_savedPos_x3f_4497_; lean_object* v___x_4499_; uint8_t v_isShared_4500_; uint8_t v_isSharedCheck_4505_; 
v_prec_4494_ = lean_ctor_get(v_x_4493_, 0);
v_quotDepth_4495_ = lean_ctor_get(v_x_4493_, 1);
v_suppressInsideQuot_4496_ = lean_ctor_get_uint8(v_x_4493_, sizeof(void*)*4);
v_savedPos_x3f_4497_ = lean_ctor_get(v_x_4493_, 2);
v_isSharedCheck_4505_ = !lean_is_exclusive(v_x_4493_);
if (v_isSharedCheck_4505_ == 0)
{
lean_object* v_unused_4506_; 
v_unused_4506_ = lean_ctor_get(v_x_4493_, 3);
lean_dec(v_unused_4506_);
v___x_4499_ = v_x_4493_;
v_isShared_4500_ = v_isSharedCheck_4505_;
goto v_resetjp_4498_;
}
else
{
lean_inc(v_savedPos_x3f_4497_);
lean_inc(v_quotDepth_4495_);
lean_inc(v_prec_4494_);
lean_dec(v_x_4493_);
v___x_4499_ = lean_box(0);
v_isShared_4500_ = v_isSharedCheck_4505_;
goto v_resetjp_4498_;
}
v_resetjp_4498_:
{
lean_object* v___x_4501_; lean_object* v___x_4503_; 
v___x_4501_ = ((lean_object*)(l_Lean_Parser_withoutForbidden___lam__0___closed__0));
if (v_isShared_4500_ == 0)
{
lean_ctor_set(v___x_4499_, 3, v___x_4501_);
v___x_4503_ = v___x_4499_;
goto v_reusejp_4502_;
}
else
{
lean_object* v_reuseFailAlloc_4504_; 
v_reuseFailAlloc_4504_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_4504_, 0, v_prec_4494_);
lean_ctor_set(v_reuseFailAlloc_4504_, 1, v_quotDepth_4495_);
lean_ctor_set(v_reuseFailAlloc_4504_, 2, v_savedPos_x3f_4497_);
lean_ctor_set(v_reuseFailAlloc_4504_, 3, v___x_4501_);
lean_ctor_set_uint8(v_reuseFailAlloc_4504_, sizeof(void*)*4, v_suppressInsideQuot_4496_);
v___x_4503_ = v_reuseFailAlloc_4504_;
goto v_reusejp_4502_;
}
v_reusejp_4502_:
{
return v___x_4503_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withoutForbidden(lean_object* v_p_4508_){
_start:
{
lean_object* v___f_4509_; lean_object* v___x_4510_; 
v___f_4509_ = ((lean_object*)(l_Lean_Parser_withoutForbidden___closed__0));
v___x_4510_ = l_Lean_Parser_adaptCacheableContext(v___f_4509_, v_p_4508_);
return v___x_4510_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1(){
_start:
{
lean_object* v___x_4518_; lean_object* v___x_4519_; lean_object* v___x_4520_; 
v___x_4518_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__1));
v___x_4519_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___closed__2));
v___x_4520_ = l_Lean_addBuiltinDocString(v___x_4518_, v___x_4519_);
return v___x_4520_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1___boxed(lean_object* v_a_4521_){
_start:
{
lean_object* v_res_4522_; 
v_res_4522_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1();
return v_res_4522_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_eoiFn(lean_object* v_c_4524_, lean_object* v_s_4525_){
_start:
{
lean_object* v_pos_4526_; lean_object* v_toInputContext_4527_; uint8_t v___x_4528_; 
v_pos_4526_ = lean_ctor_get(v_s_4525_, 2);
v_toInputContext_4527_ = lean_ctor_get(v_c_4524_, 0);
v___x_4528_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_4527_, v_pos_4526_);
if (v___x_4528_ == 0)
{
lean_object* v___x_4529_; lean_object* v___x_4530_; 
v___x_4529_ = ((lean_object*)(l_Lean_Parser_eoiFn___closed__0));
v___x_4530_ = l_Lean_Parser_ParserState_mkError(v_s_4525_, v___x_4529_);
return v___x_4530_;
}
else
{
return v_s_4525_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_eoiFn___boxed(lean_object* v_c_4531_, lean_object* v_s_4532_){
_start:
{
lean_object* v_res_4533_; 
v_res_4533_ = l_Lean_Parser_eoiFn(v_c_4531_, v_s_4532_);
lean_dec_ref(v_c_4531_);
return v_res_4533_;
}
}
static lean_object* _init_l_Lean_Parser_eoi___closed__0(void){
_start:
{
lean_object* v___x_4534_; lean_object* v___x_4535_; lean_object* v___x_4536_; 
v___x_4534_ = lean_alloc_closure((void*)(l_Lean_Parser_eoiFn___boxed), 2, 0);
v___x_4535_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
v___x_4536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4536_, 0, v___x_4535_);
lean_ctor_set(v___x_4536_, 1, v___x_4534_);
return v___x_4536_;
}
}
static lean_object* _init_l_Lean_Parser_eoi(void){
_start:
{
lean_object* v___x_4537_; 
v___x_4537_ = lean_obj_once(&l_Lean_Parser_eoi___closed__0, &l_Lean_Parser_eoi___closed__0_once, _init_l_Lean_Parser_eoi___closed__0);
return v___x_4537_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(lean_object* v_k_4538_, lean_object* v_v_4539_, lean_object* v_t_4540_){
_start:
{
if (lean_obj_tag(v_t_4540_) == 0)
{
lean_object* v_size_4541_; lean_object* v_k_4542_; lean_object* v_v_4543_; lean_object* v_l_4544_; lean_object* v_r_4545_; lean_object* v___x_4547_; uint8_t v_isShared_4548_; uint8_t v_isSharedCheck_4825_; 
v_size_4541_ = lean_ctor_get(v_t_4540_, 0);
v_k_4542_ = lean_ctor_get(v_t_4540_, 1);
v_v_4543_ = lean_ctor_get(v_t_4540_, 2);
v_l_4544_ = lean_ctor_get(v_t_4540_, 3);
v_r_4545_ = lean_ctor_get(v_t_4540_, 4);
v_isSharedCheck_4825_ = !lean_is_exclusive(v_t_4540_);
if (v_isSharedCheck_4825_ == 0)
{
v___x_4547_ = v_t_4540_;
v_isShared_4548_ = v_isSharedCheck_4825_;
goto v_resetjp_4546_;
}
else
{
lean_inc(v_r_4545_);
lean_inc(v_l_4544_);
lean_inc(v_v_4543_);
lean_inc(v_k_4542_);
lean_inc(v_size_4541_);
lean_dec(v_t_4540_);
v___x_4547_ = lean_box(0);
v_isShared_4548_ = v_isSharedCheck_4825_;
goto v_resetjp_4546_;
}
v_resetjp_4546_:
{
uint8_t v___x_4549_; 
v___x_4549_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4538_, v_k_4542_);
switch(v___x_4549_)
{
case 0:
{
lean_object* v_impl_4550_; lean_object* v___x_4551_; 
lean_dec(v_size_4541_);
v_impl_4550_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4538_, v_v_4539_, v_l_4544_);
v___x_4551_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_4545_) == 0)
{
lean_object* v_size_4552_; lean_object* v_size_4553_; lean_object* v_k_4554_; lean_object* v_v_4555_; lean_object* v_l_4556_; lean_object* v_r_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; uint8_t v___x_4560_; 
v_size_4552_ = lean_ctor_get(v_r_4545_, 0);
v_size_4553_ = lean_ctor_get(v_impl_4550_, 0);
v_k_4554_ = lean_ctor_get(v_impl_4550_, 1);
v_v_4555_ = lean_ctor_get(v_impl_4550_, 2);
v_l_4556_ = lean_ctor_get(v_impl_4550_, 3);
v_r_4557_ = lean_ctor_get(v_impl_4550_, 4);
lean_inc(v_r_4557_);
v___x_4558_ = lean_unsigned_to_nat(3u);
v___x_4559_ = lean_nat_mul(v___x_4558_, v_size_4552_);
v___x_4560_ = lean_nat_dec_lt(v___x_4559_, v_size_4553_);
lean_dec(v___x_4559_);
if (v___x_4560_ == 0)
{
lean_object* v___x_4561_; lean_object* v___x_4562_; lean_object* v___x_4564_; 
lean_dec(v_r_4557_);
v___x_4561_ = lean_nat_add(v___x_4551_, v_size_4553_);
v___x_4562_ = lean_nat_add(v___x_4561_, v_size_4552_);
lean_dec(v___x_4561_);
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 3, v_impl_4550_);
lean_ctor_set(v___x_4547_, 0, v___x_4562_);
v___x_4564_ = v___x_4547_;
goto v_reusejp_4563_;
}
else
{
lean_object* v_reuseFailAlloc_4565_; 
v_reuseFailAlloc_4565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4565_, 0, v___x_4562_);
lean_ctor_set(v_reuseFailAlloc_4565_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4565_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4565_, 3, v_impl_4550_);
lean_ctor_set(v_reuseFailAlloc_4565_, 4, v_r_4545_);
v___x_4564_ = v_reuseFailAlloc_4565_;
goto v_reusejp_4563_;
}
v_reusejp_4563_:
{
return v___x_4564_;
}
}
else
{
lean_object* v___x_4567_; uint8_t v_isShared_4568_; uint8_t v_isSharedCheck_4631_; 
lean_inc(v_l_4556_);
lean_inc(v_v_4555_);
lean_inc(v_k_4554_);
lean_inc(v_size_4553_);
v_isSharedCheck_4631_ = !lean_is_exclusive(v_impl_4550_);
if (v_isSharedCheck_4631_ == 0)
{
lean_object* v_unused_4632_; lean_object* v_unused_4633_; lean_object* v_unused_4634_; lean_object* v_unused_4635_; lean_object* v_unused_4636_; 
v_unused_4632_ = lean_ctor_get(v_impl_4550_, 4);
lean_dec(v_unused_4632_);
v_unused_4633_ = lean_ctor_get(v_impl_4550_, 3);
lean_dec(v_unused_4633_);
v_unused_4634_ = lean_ctor_get(v_impl_4550_, 2);
lean_dec(v_unused_4634_);
v_unused_4635_ = lean_ctor_get(v_impl_4550_, 1);
lean_dec(v_unused_4635_);
v_unused_4636_ = lean_ctor_get(v_impl_4550_, 0);
lean_dec(v_unused_4636_);
v___x_4567_ = v_impl_4550_;
v_isShared_4568_ = v_isSharedCheck_4631_;
goto v_resetjp_4566_;
}
else
{
lean_dec(v_impl_4550_);
v___x_4567_ = lean_box(0);
v_isShared_4568_ = v_isSharedCheck_4631_;
goto v_resetjp_4566_;
}
v_resetjp_4566_:
{
lean_object* v_size_4569_; lean_object* v_size_4570_; lean_object* v_k_4571_; lean_object* v_v_4572_; lean_object* v_l_4573_; lean_object* v_r_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; uint8_t v___x_4577_; 
v_size_4569_ = lean_ctor_get(v_l_4556_, 0);
v_size_4570_ = lean_ctor_get(v_r_4557_, 0);
v_k_4571_ = lean_ctor_get(v_r_4557_, 1);
v_v_4572_ = lean_ctor_get(v_r_4557_, 2);
v_l_4573_ = lean_ctor_get(v_r_4557_, 3);
v_r_4574_ = lean_ctor_get(v_r_4557_, 4);
v___x_4575_ = lean_unsigned_to_nat(2u);
v___x_4576_ = lean_nat_mul(v___x_4575_, v_size_4569_);
v___x_4577_ = lean_nat_dec_lt(v_size_4570_, v___x_4576_);
lean_dec(v___x_4576_);
if (v___x_4577_ == 0)
{
lean_object* v___x_4579_; uint8_t v_isShared_4580_; uint8_t v_isSharedCheck_4606_; 
lean_inc(v_r_4574_);
lean_inc(v_l_4573_);
lean_inc(v_v_4572_);
lean_inc(v_k_4571_);
v_isSharedCheck_4606_ = !lean_is_exclusive(v_r_4557_);
if (v_isSharedCheck_4606_ == 0)
{
lean_object* v_unused_4607_; lean_object* v_unused_4608_; lean_object* v_unused_4609_; lean_object* v_unused_4610_; lean_object* v_unused_4611_; 
v_unused_4607_ = lean_ctor_get(v_r_4557_, 4);
lean_dec(v_unused_4607_);
v_unused_4608_ = lean_ctor_get(v_r_4557_, 3);
lean_dec(v_unused_4608_);
v_unused_4609_ = lean_ctor_get(v_r_4557_, 2);
lean_dec(v_unused_4609_);
v_unused_4610_ = lean_ctor_get(v_r_4557_, 1);
lean_dec(v_unused_4610_);
v_unused_4611_ = lean_ctor_get(v_r_4557_, 0);
lean_dec(v_unused_4611_);
v___x_4579_ = v_r_4557_;
v_isShared_4580_ = v_isSharedCheck_4606_;
goto v_resetjp_4578_;
}
else
{
lean_dec(v_r_4557_);
v___x_4579_ = lean_box(0);
v_isShared_4580_ = v_isSharedCheck_4606_;
goto v_resetjp_4578_;
}
v_resetjp_4578_:
{
lean_object* v___x_4581_; lean_object* v___x_4582_; lean_object* v___y_4584_; lean_object* v___y_4585_; lean_object* v___y_4586_; lean_object* v___x_4594_; lean_object* v___y_4596_; 
v___x_4581_ = lean_nat_add(v___x_4551_, v_size_4553_);
lean_dec(v_size_4553_);
v___x_4582_ = lean_nat_add(v___x_4581_, v_size_4552_);
lean_dec(v___x_4581_);
v___x_4594_ = lean_nat_add(v___x_4551_, v_size_4569_);
if (lean_obj_tag(v_l_4573_) == 0)
{
lean_object* v_size_4604_; 
v_size_4604_ = lean_ctor_get(v_l_4573_, 0);
lean_inc(v_size_4604_);
v___y_4596_ = v_size_4604_;
goto v___jp_4595_;
}
else
{
lean_object* v___x_4605_; 
v___x_4605_ = lean_unsigned_to_nat(0u);
v___y_4596_ = v___x_4605_;
goto v___jp_4595_;
}
v___jp_4583_:
{
lean_object* v___x_4587_; lean_object* v___x_4589_; 
v___x_4587_ = lean_nat_add(v___y_4585_, v___y_4586_);
lean_dec(v___y_4586_);
lean_dec(v___y_4585_);
if (v_isShared_4580_ == 0)
{
lean_ctor_set(v___x_4579_, 4, v_r_4545_);
lean_ctor_set(v___x_4579_, 3, v_r_4574_);
lean_ctor_set(v___x_4579_, 2, v_v_4543_);
lean_ctor_set(v___x_4579_, 1, v_k_4542_);
lean_ctor_set(v___x_4579_, 0, v___x_4587_);
v___x_4589_ = v___x_4579_;
goto v_reusejp_4588_;
}
else
{
lean_object* v_reuseFailAlloc_4593_; 
v_reuseFailAlloc_4593_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4593_, 0, v___x_4587_);
lean_ctor_set(v_reuseFailAlloc_4593_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4593_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4593_, 3, v_r_4574_);
lean_ctor_set(v_reuseFailAlloc_4593_, 4, v_r_4545_);
v___x_4589_ = v_reuseFailAlloc_4593_;
goto v_reusejp_4588_;
}
v_reusejp_4588_:
{
lean_object* v___x_4591_; 
if (v_isShared_4568_ == 0)
{
lean_ctor_set(v___x_4567_, 4, v___x_4589_);
lean_ctor_set(v___x_4567_, 3, v___y_4584_);
lean_ctor_set(v___x_4567_, 2, v_v_4572_);
lean_ctor_set(v___x_4567_, 1, v_k_4571_);
lean_ctor_set(v___x_4567_, 0, v___x_4582_);
v___x_4591_ = v___x_4567_;
goto v_reusejp_4590_;
}
else
{
lean_object* v_reuseFailAlloc_4592_; 
v_reuseFailAlloc_4592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4592_, 0, v___x_4582_);
lean_ctor_set(v_reuseFailAlloc_4592_, 1, v_k_4571_);
lean_ctor_set(v_reuseFailAlloc_4592_, 2, v_v_4572_);
lean_ctor_set(v_reuseFailAlloc_4592_, 3, v___y_4584_);
lean_ctor_set(v_reuseFailAlloc_4592_, 4, v___x_4589_);
v___x_4591_ = v_reuseFailAlloc_4592_;
goto v_reusejp_4590_;
}
v_reusejp_4590_:
{
return v___x_4591_;
}
}
}
v___jp_4595_:
{
lean_object* v___x_4597_; lean_object* v___x_4599_; 
v___x_4597_ = lean_nat_add(v___x_4594_, v___y_4596_);
lean_dec(v___y_4596_);
lean_dec(v___x_4594_);
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v_l_4573_);
lean_ctor_set(v___x_4547_, 3, v_l_4556_);
lean_ctor_set(v___x_4547_, 2, v_v_4555_);
lean_ctor_set(v___x_4547_, 1, v_k_4554_);
lean_ctor_set(v___x_4547_, 0, v___x_4597_);
v___x_4599_ = v___x_4547_;
goto v_reusejp_4598_;
}
else
{
lean_object* v_reuseFailAlloc_4603_; 
v_reuseFailAlloc_4603_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4603_, 0, v___x_4597_);
lean_ctor_set(v_reuseFailAlloc_4603_, 1, v_k_4554_);
lean_ctor_set(v_reuseFailAlloc_4603_, 2, v_v_4555_);
lean_ctor_set(v_reuseFailAlloc_4603_, 3, v_l_4556_);
lean_ctor_set(v_reuseFailAlloc_4603_, 4, v_l_4573_);
v___x_4599_ = v_reuseFailAlloc_4603_;
goto v_reusejp_4598_;
}
v_reusejp_4598_:
{
lean_object* v___x_4600_; 
v___x_4600_ = lean_nat_add(v___x_4551_, v_size_4552_);
if (lean_obj_tag(v_r_4574_) == 0)
{
lean_object* v_size_4601_; 
v_size_4601_ = lean_ctor_get(v_r_4574_, 0);
lean_inc(v_size_4601_);
v___y_4584_ = v___x_4599_;
v___y_4585_ = v___x_4600_;
v___y_4586_ = v_size_4601_;
goto v___jp_4583_;
}
else
{
lean_object* v___x_4602_; 
v___x_4602_ = lean_unsigned_to_nat(0u);
v___y_4584_ = v___x_4599_;
v___y_4585_ = v___x_4600_;
v___y_4586_ = v___x_4602_;
goto v___jp_4583_;
}
}
}
}
}
else
{
lean_object* v___x_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4617_; 
lean_del_object(v___x_4547_);
v___x_4612_ = lean_nat_add(v___x_4551_, v_size_4553_);
lean_dec(v_size_4553_);
v___x_4613_ = lean_nat_add(v___x_4612_, v_size_4552_);
lean_dec(v___x_4612_);
v___x_4614_ = lean_nat_add(v___x_4551_, v_size_4552_);
v___x_4615_ = lean_nat_add(v___x_4614_, v_size_4570_);
lean_dec(v___x_4614_);
lean_inc_ref(v_r_4545_);
if (v_isShared_4568_ == 0)
{
lean_ctor_set(v___x_4567_, 4, v_r_4545_);
lean_ctor_set(v___x_4567_, 3, v_r_4557_);
lean_ctor_set(v___x_4567_, 2, v_v_4543_);
lean_ctor_set(v___x_4567_, 1, v_k_4542_);
lean_ctor_set(v___x_4567_, 0, v___x_4615_);
v___x_4617_ = v___x_4567_;
goto v_reusejp_4616_;
}
else
{
lean_object* v_reuseFailAlloc_4630_; 
v_reuseFailAlloc_4630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4630_, 0, v___x_4615_);
lean_ctor_set(v_reuseFailAlloc_4630_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4630_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4630_, 3, v_r_4557_);
lean_ctor_set(v_reuseFailAlloc_4630_, 4, v_r_4545_);
v___x_4617_ = v_reuseFailAlloc_4630_;
goto v_reusejp_4616_;
}
v_reusejp_4616_:
{
lean_object* v___x_4619_; uint8_t v_isShared_4620_; uint8_t v_isSharedCheck_4624_; 
v_isSharedCheck_4624_ = !lean_is_exclusive(v_r_4545_);
if (v_isSharedCheck_4624_ == 0)
{
lean_object* v_unused_4625_; lean_object* v_unused_4626_; lean_object* v_unused_4627_; lean_object* v_unused_4628_; lean_object* v_unused_4629_; 
v_unused_4625_ = lean_ctor_get(v_r_4545_, 4);
lean_dec(v_unused_4625_);
v_unused_4626_ = lean_ctor_get(v_r_4545_, 3);
lean_dec(v_unused_4626_);
v_unused_4627_ = lean_ctor_get(v_r_4545_, 2);
lean_dec(v_unused_4627_);
v_unused_4628_ = lean_ctor_get(v_r_4545_, 1);
lean_dec(v_unused_4628_);
v_unused_4629_ = lean_ctor_get(v_r_4545_, 0);
lean_dec(v_unused_4629_);
v___x_4619_ = v_r_4545_;
v_isShared_4620_ = v_isSharedCheck_4624_;
goto v_resetjp_4618_;
}
else
{
lean_dec(v_r_4545_);
v___x_4619_ = lean_box(0);
v_isShared_4620_ = v_isSharedCheck_4624_;
goto v_resetjp_4618_;
}
v_resetjp_4618_:
{
lean_object* v___x_4622_; 
if (v_isShared_4620_ == 0)
{
lean_ctor_set(v___x_4619_, 4, v___x_4617_);
lean_ctor_set(v___x_4619_, 3, v_l_4556_);
lean_ctor_set(v___x_4619_, 2, v_v_4555_);
lean_ctor_set(v___x_4619_, 1, v_k_4554_);
lean_ctor_set(v___x_4619_, 0, v___x_4613_);
v___x_4622_ = v___x_4619_;
goto v_reusejp_4621_;
}
else
{
lean_object* v_reuseFailAlloc_4623_; 
v_reuseFailAlloc_4623_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4623_, 0, v___x_4613_);
lean_ctor_set(v_reuseFailAlloc_4623_, 1, v_k_4554_);
lean_ctor_set(v_reuseFailAlloc_4623_, 2, v_v_4555_);
lean_ctor_set(v_reuseFailAlloc_4623_, 3, v_l_4556_);
lean_ctor_set(v_reuseFailAlloc_4623_, 4, v___x_4617_);
v___x_4622_ = v_reuseFailAlloc_4623_;
goto v_reusejp_4621_;
}
v_reusejp_4621_:
{
return v___x_4622_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4637_; 
v_l_4637_ = lean_ctor_get(v_impl_4550_, 3);
if (lean_obj_tag(v_l_4637_) == 0)
{
lean_object* v_r_4638_; lean_object* v_k_4639_; lean_object* v_v_4640_; lean_object* v___x_4642_; uint8_t v_isShared_4643_; uint8_t v_isSharedCheck_4651_; 
lean_inc_ref(v_l_4637_);
v_r_4638_ = lean_ctor_get(v_impl_4550_, 4);
v_k_4639_ = lean_ctor_get(v_impl_4550_, 1);
v_v_4640_ = lean_ctor_get(v_impl_4550_, 2);
v_isSharedCheck_4651_ = !lean_is_exclusive(v_impl_4550_);
if (v_isSharedCheck_4651_ == 0)
{
lean_object* v_unused_4652_; lean_object* v_unused_4653_; 
v_unused_4652_ = lean_ctor_get(v_impl_4550_, 3);
lean_dec(v_unused_4652_);
v_unused_4653_ = lean_ctor_get(v_impl_4550_, 0);
lean_dec(v_unused_4653_);
v___x_4642_ = v_impl_4550_;
v_isShared_4643_ = v_isSharedCheck_4651_;
goto v_resetjp_4641_;
}
else
{
lean_inc(v_r_4638_);
lean_inc(v_v_4640_);
lean_inc(v_k_4639_);
lean_dec(v_impl_4550_);
v___x_4642_ = lean_box(0);
v_isShared_4643_ = v_isSharedCheck_4651_;
goto v_resetjp_4641_;
}
v_resetjp_4641_:
{
lean_object* v___x_4644_; lean_object* v___x_4646_; 
v___x_4644_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4638_);
if (v_isShared_4643_ == 0)
{
lean_ctor_set(v___x_4642_, 3, v_r_4638_);
lean_ctor_set(v___x_4642_, 2, v_v_4543_);
lean_ctor_set(v___x_4642_, 1, v_k_4542_);
lean_ctor_set(v___x_4642_, 0, v___x_4551_);
v___x_4646_ = v___x_4642_;
goto v_reusejp_4645_;
}
else
{
lean_object* v_reuseFailAlloc_4650_; 
v_reuseFailAlloc_4650_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4650_, 0, v___x_4551_);
lean_ctor_set(v_reuseFailAlloc_4650_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4650_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4650_, 3, v_r_4638_);
lean_ctor_set(v_reuseFailAlloc_4650_, 4, v_r_4638_);
v___x_4646_ = v_reuseFailAlloc_4650_;
goto v_reusejp_4645_;
}
v_reusejp_4645_:
{
lean_object* v___x_4648_; 
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v___x_4646_);
lean_ctor_set(v___x_4547_, 3, v_l_4637_);
lean_ctor_set(v___x_4547_, 2, v_v_4640_);
lean_ctor_set(v___x_4547_, 1, v_k_4639_);
lean_ctor_set(v___x_4547_, 0, v___x_4644_);
v___x_4648_ = v___x_4547_;
goto v_reusejp_4647_;
}
else
{
lean_object* v_reuseFailAlloc_4649_; 
v_reuseFailAlloc_4649_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4649_, 0, v___x_4644_);
lean_ctor_set(v_reuseFailAlloc_4649_, 1, v_k_4639_);
lean_ctor_set(v_reuseFailAlloc_4649_, 2, v_v_4640_);
lean_ctor_set(v_reuseFailAlloc_4649_, 3, v_l_4637_);
lean_ctor_set(v_reuseFailAlloc_4649_, 4, v___x_4646_);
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
else
{
lean_object* v_r_4654_; 
v_r_4654_ = lean_ctor_get(v_impl_4550_, 4);
lean_inc(v_r_4654_);
if (lean_obj_tag(v_r_4654_) == 0)
{
lean_object* v_k_4655_; lean_object* v_v_4656_; lean_object* v___x_4658_; uint8_t v_isShared_4659_; uint8_t v_isSharedCheck_4679_; 
lean_inc(v_l_4637_);
v_k_4655_ = lean_ctor_get(v_impl_4550_, 1);
v_v_4656_ = lean_ctor_get(v_impl_4550_, 2);
v_isSharedCheck_4679_ = !lean_is_exclusive(v_impl_4550_);
if (v_isSharedCheck_4679_ == 0)
{
lean_object* v_unused_4680_; lean_object* v_unused_4681_; lean_object* v_unused_4682_; 
v_unused_4680_ = lean_ctor_get(v_impl_4550_, 4);
lean_dec(v_unused_4680_);
v_unused_4681_ = lean_ctor_get(v_impl_4550_, 3);
lean_dec(v_unused_4681_);
v_unused_4682_ = lean_ctor_get(v_impl_4550_, 0);
lean_dec(v_unused_4682_);
v___x_4658_ = v_impl_4550_;
v_isShared_4659_ = v_isSharedCheck_4679_;
goto v_resetjp_4657_;
}
else
{
lean_inc(v_v_4656_);
lean_inc(v_k_4655_);
lean_dec(v_impl_4550_);
v___x_4658_ = lean_box(0);
v_isShared_4659_ = v_isSharedCheck_4679_;
goto v_resetjp_4657_;
}
v_resetjp_4657_:
{
lean_object* v_k_4660_; lean_object* v_v_4661_; lean_object* v___x_4663_; uint8_t v_isShared_4664_; uint8_t v_isSharedCheck_4675_; 
v_k_4660_ = lean_ctor_get(v_r_4654_, 1);
v_v_4661_ = lean_ctor_get(v_r_4654_, 2);
v_isSharedCheck_4675_ = !lean_is_exclusive(v_r_4654_);
if (v_isSharedCheck_4675_ == 0)
{
lean_object* v_unused_4676_; lean_object* v_unused_4677_; lean_object* v_unused_4678_; 
v_unused_4676_ = lean_ctor_get(v_r_4654_, 4);
lean_dec(v_unused_4676_);
v_unused_4677_ = lean_ctor_get(v_r_4654_, 3);
lean_dec(v_unused_4677_);
v_unused_4678_ = lean_ctor_get(v_r_4654_, 0);
lean_dec(v_unused_4678_);
v___x_4663_ = v_r_4654_;
v_isShared_4664_ = v_isSharedCheck_4675_;
goto v_resetjp_4662_;
}
else
{
lean_inc(v_v_4661_);
lean_inc(v_k_4660_);
lean_dec(v_r_4654_);
v___x_4663_ = lean_box(0);
v_isShared_4664_ = v_isSharedCheck_4675_;
goto v_resetjp_4662_;
}
v_resetjp_4662_:
{
lean_object* v___x_4665_; lean_object* v___x_4667_; 
v___x_4665_ = lean_unsigned_to_nat(3u);
if (v_isShared_4664_ == 0)
{
lean_ctor_set(v___x_4663_, 4, v_l_4637_);
lean_ctor_set(v___x_4663_, 3, v_l_4637_);
lean_ctor_set(v___x_4663_, 2, v_v_4656_);
lean_ctor_set(v___x_4663_, 1, v_k_4655_);
lean_ctor_set(v___x_4663_, 0, v___x_4551_);
v___x_4667_ = v___x_4663_;
goto v_reusejp_4666_;
}
else
{
lean_object* v_reuseFailAlloc_4674_; 
v_reuseFailAlloc_4674_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4674_, 0, v___x_4551_);
lean_ctor_set(v_reuseFailAlloc_4674_, 1, v_k_4655_);
lean_ctor_set(v_reuseFailAlloc_4674_, 2, v_v_4656_);
lean_ctor_set(v_reuseFailAlloc_4674_, 3, v_l_4637_);
lean_ctor_set(v_reuseFailAlloc_4674_, 4, v_l_4637_);
v___x_4667_ = v_reuseFailAlloc_4674_;
goto v_reusejp_4666_;
}
v_reusejp_4666_:
{
lean_object* v___x_4669_; 
if (v_isShared_4659_ == 0)
{
lean_ctor_set(v___x_4658_, 4, v_l_4637_);
lean_ctor_set(v___x_4658_, 2, v_v_4543_);
lean_ctor_set(v___x_4658_, 1, v_k_4542_);
lean_ctor_set(v___x_4658_, 0, v___x_4551_);
v___x_4669_ = v___x_4658_;
goto v_reusejp_4668_;
}
else
{
lean_object* v_reuseFailAlloc_4673_; 
v_reuseFailAlloc_4673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4673_, 0, v___x_4551_);
lean_ctor_set(v_reuseFailAlloc_4673_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4673_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4673_, 3, v_l_4637_);
lean_ctor_set(v_reuseFailAlloc_4673_, 4, v_l_4637_);
v___x_4669_ = v_reuseFailAlloc_4673_;
goto v_reusejp_4668_;
}
v_reusejp_4668_:
{
lean_object* v___x_4671_; 
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v___x_4669_);
lean_ctor_set(v___x_4547_, 3, v___x_4667_);
lean_ctor_set(v___x_4547_, 2, v_v_4661_);
lean_ctor_set(v___x_4547_, 1, v_k_4660_);
lean_ctor_set(v___x_4547_, 0, v___x_4665_);
v___x_4671_ = v___x_4547_;
goto v_reusejp_4670_;
}
else
{
lean_object* v_reuseFailAlloc_4672_; 
v_reuseFailAlloc_4672_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4672_, 0, v___x_4665_);
lean_ctor_set(v_reuseFailAlloc_4672_, 1, v_k_4660_);
lean_ctor_set(v_reuseFailAlloc_4672_, 2, v_v_4661_);
lean_ctor_set(v_reuseFailAlloc_4672_, 3, v___x_4667_);
lean_ctor_set(v_reuseFailAlloc_4672_, 4, v___x_4669_);
v___x_4671_ = v_reuseFailAlloc_4672_;
goto v_reusejp_4670_;
}
v_reusejp_4670_:
{
return v___x_4671_;
}
}
}
}
}
}
else
{
lean_object* v___x_4683_; lean_object* v___x_4685_; 
v___x_4683_ = lean_unsigned_to_nat(2u);
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v_r_4654_);
lean_ctor_set(v___x_4547_, 3, v_impl_4550_);
lean_ctor_set(v___x_4547_, 0, v___x_4683_);
v___x_4685_ = v___x_4547_;
goto v_reusejp_4684_;
}
else
{
lean_object* v_reuseFailAlloc_4686_; 
v_reuseFailAlloc_4686_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4686_, 0, v___x_4683_);
lean_ctor_set(v_reuseFailAlloc_4686_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4686_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4686_, 3, v_impl_4550_);
lean_ctor_set(v_reuseFailAlloc_4686_, 4, v_r_4654_);
v___x_4685_ = v_reuseFailAlloc_4686_;
goto v_reusejp_4684_;
}
v_reusejp_4684_:
{
return v___x_4685_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4688_; 
lean_dec(v_v_4543_);
lean_dec(v_k_4542_);
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 2, v_v_4539_);
lean_ctor_set(v___x_4547_, 1, v_k_4538_);
v___x_4688_ = v___x_4547_;
goto v_reusejp_4687_;
}
else
{
lean_object* v_reuseFailAlloc_4689_; 
v_reuseFailAlloc_4689_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4689_, 0, v_size_4541_);
lean_ctor_set(v_reuseFailAlloc_4689_, 1, v_k_4538_);
lean_ctor_set(v_reuseFailAlloc_4689_, 2, v_v_4539_);
lean_ctor_set(v_reuseFailAlloc_4689_, 3, v_l_4544_);
lean_ctor_set(v_reuseFailAlloc_4689_, 4, v_r_4545_);
v___x_4688_ = v_reuseFailAlloc_4689_;
goto v_reusejp_4687_;
}
v_reusejp_4687_:
{
return v___x_4688_;
}
}
default: 
{
lean_object* v_impl_4690_; lean_object* v___x_4691_; 
lean_dec(v_size_4541_);
v_impl_4690_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4538_, v_v_4539_, v_r_4545_);
v___x_4691_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_4544_) == 0)
{
lean_object* v_size_4692_; lean_object* v_size_4693_; lean_object* v_k_4694_; lean_object* v_v_4695_; lean_object* v_l_4696_; lean_object* v_r_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; uint8_t v___x_4700_; 
v_size_4692_ = lean_ctor_get(v_l_4544_, 0);
v_size_4693_ = lean_ctor_get(v_impl_4690_, 0);
v_k_4694_ = lean_ctor_get(v_impl_4690_, 1);
v_v_4695_ = lean_ctor_get(v_impl_4690_, 2);
v_l_4696_ = lean_ctor_get(v_impl_4690_, 3);
lean_inc(v_l_4696_);
v_r_4697_ = lean_ctor_get(v_impl_4690_, 4);
v___x_4698_ = lean_unsigned_to_nat(3u);
v___x_4699_ = lean_nat_mul(v___x_4698_, v_size_4692_);
v___x_4700_ = lean_nat_dec_lt(v___x_4699_, v_size_4693_);
lean_dec(v___x_4699_);
if (v___x_4700_ == 0)
{
lean_object* v___x_4701_; lean_object* v___x_4702_; lean_object* v___x_4704_; 
lean_dec(v_l_4696_);
v___x_4701_ = lean_nat_add(v___x_4691_, v_size_4692_);
v___x_4702_ = lean_nat_add(v___x_4701_, v_size_4693_);
lean_dec(v___x_4701_);
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v_impl_4690_);
lean_ctor_set(v___x_4547_, 0, v___x_4702_);
v___x_4704_ = v___x_4547_;
goto v_reusejp_4703_;
}
else
{
lean_object* v_reuseFailAlloc_4705_; 
v_reuseFailAlloc_4705_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4705_, 0, v___x_4702_);
lean_ctor_set(v_reuseFailAlloc_4705_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4705_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4705_, 3, v_l_4544_);
lean_ctor_set(v_reuseFailAlloc_4705_, 4, v_impl_4690_);
v___x_4704_ = v_reuseFailAlloc_4705_;
goto v_reusejp_4703_;
}
v_reusejp_4703_:
{
return v___x_4704_;
}
}
else
{
lean_object* v___x_4707_; uint8_t v_isShared_4708_; uint8_t v_isSharedCheck_4769_; 
lean_inc(v_r_4697_);
lean_inc(v_v_4695_);
lean_inc(v_k_4694_);
lean_inc(v_size_4693_);
v_isSharedCheck_4769_ = !lean_is_exclusive(v_impl_4690_);
if (v_isSharedCheck_4769_ == 0)
{
lean_object* v_unused_4770_; lean_object* v_unused_4771_; lean_object* v_unused_4772_; lean_object* v_unused_4773_; lean_object* v_unused_4774_; 
v_unused_4770_ = lean_ctor_get(v_impl_4690_, 4);
lean_dec(v_unused_4770_);
v_unused_4771_ = lean_ctor_get(v_impl_4690_, 3);
lean_dec(v_unused_4771_);
v_unused_4772_ = lean_ctor_get(v_impl_4690_, 2);
lean_dec(v_unused_4772_);
v_unused_4773_ = lean_ctor_get(v_impl_4690_, 1);
lean_dec(v_unused_4773_);
v_unused_4774_ = lean_ctor_get(v_impl_4690_, 0);
lean_dec(v_unused_4774_);
v___x_4707_ = v_impl_4690_;
v_isShared_4708_ = v_isSharedCheck_4769_;
goto v_resetjp_4706_;
}
else
{
lean_dec(v_impl_4690_);
v___x_4707_ = lean_box(0);
v_isShared_4708_ = v_isSharedCheck_4769_;
goto v_resetjp_4706_;
}
v_resetjp_4706_:
{
lean_object* v_size_4709_; lean_object* v_k_4710_; lean_object* v_v_4711_; lean_object* v_l_4712_; lean_object* v_r_4713_; lean_object* v_size_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; uint8_t v___x_4717_; 
v_size_4709_ = lean_ctor_get(v_l_4696_, 0);
v_k_4710_ = lean_ctor_get(v_l_4696_, 1);
v_v_4711_ = lean_ctor_get(v_l_4696_, 2);
v_l_4712_ = lean_ctor_get(v_l_4696_, 3);
v_r_4713_ = lean_ctor_get(v_l_4696_, 4);
v_size_4714_ = lean_ctor_get(v_r_4697_, 0);
v___x_4715_ = lean_unsigned_to_nat(2u);
v___x_4716_ = lean_nat_mul(v___x_4715_, v_size_4714_);
v___x_4717_ = lean_nat_dec_lt(v_size_4709_, v___x_4716_);
lean_dec(v___x_4716_);
if (v___x_4717_ == 0)
{
lean_object* v___x_4719_; uint8_t v_isShared_4720_; uint8_t v_isSharedCheck_4745_; 
lean_inc(v_r_4713_);
lean_inc(v_l_4712_);
lean_inc(v_v_4711_);
lean_inc(v_k_4710_);
v_isSharedCheck_4745_ = !lean_is_exclusive(v_l_4696_);
if (v_isSharedCheck_4745_ == 0)
{
lean_object* v_unused_4746_; lean_object* v_unused_4747_; lean_object* v_unused_4748_; lean_object* v_unused_4749_; lean_object* v_unused_4750_; 
v_unused_4746_ = lean_ctor_get(v_l_4696_, 4);
lean_dec(v_unused_4746_);
v_unused_4747_ = lean_ctor_get(v_l_4696_, 3);
lean_dec(v_unused_4747_);
v_unused_4748_ = lean_ctor_get(v_l_4696_, 2);
lean_dec(v_unused_4748_);
v_unused_4749_ = lean_ctor_get(v_l_4696_, 1);
lean_dec(v_unused_4749_);
v_unused_4750_ = lean_ctor_get(v_l_4696_, 0);
lean_dec(v_unused_4750_);
v___x_4719_ = v_l_4696_;
v_isShared_4720_ = v_isSharedCheck_4745_;
goto v_resetjp_4718_;
}
else
{
lean_dec(v_l_4696_);
v___x_4719_ = lean_box(0);
v_isShared_4720_ = v_isSharedCheck_4745_;
goto v_resetjp_4718_;
}
v_resetjp_4718_:
{
lean_object* v___x_4721_; lean_object* v___x_4722_; lean_object* v___y_4724_; lean_object* v___y_4725_; lean_object* v___y_4726_; lean_object* v___y_4735_; 
v___x_4721_ = lean_nat_add(v___x_4691_, v_size_4692_);
v___x_4722_ = lean_nat_add(v___x_4721_, v_size_4693_);
lean_dec(v_size_4693_);
if (lean_obj_tag(v_l_4712_) == 0)
{
lean_object* v_size_4743_; 
v_size_4743_ = lean_ctor_get(v_l_4712_, 0);
lean_inc(v_size_4743_);
v___y_4735_ = v_size_4743_;
goto v___jp_4734_;
}
else
{
lean_object* v___x_4744_; 
v___x_4744_ = lean_unsigned_to_nat(0u);
v___y_4735_ = v___x_4744_;
goto v___jp_4734_;
}
v___jp_4723_:
{
lean_object* v___x_4727_; lean_object* v___x_4729_; 
v___x_4727_ = lean_nat_add(v___y_4724_, v___y_4726_);
lean_dec(v___y_4726_);
lean_dec(v___y_4724_);
if (v_isShared_4720_ == 0)
{
lean_ctor_set(v___x_4719_, 4, v_r_4697_);
lean_ctor_set(v___x_4719_, 3, v_r_4713_);
lean_ctor_set(v___x_4719_, 2, v_v_4695_);
lean_ctor_set(v___x_4719_, 1, v_k_4694_);
lean_ctor_set(v___x_4719_, 0, v___x_4727_);
v___x_4729_ = v___x_4719_;
goto v_reusejp_4728_;
}
else
{
lean_object* v_reuseFailAlloc_4733_; 
v_reuseFailAlloc_4733_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4733_, 0, v___x_4727_);
lean_ctor_set(v_reuseFailAlloc_4733_, 1, v_k_4694_);
lean_ctor_set(v_reuseFailAlloc_4733_, 2, v_v_4695_);
lean_ctor_set(v_reuseFailAlloc_4733_, 3, v_r_4713_);
lean_ctor_set(v_reuseFailAlloc_4733_, 4, v_r_4697_);
v___x_4729_ = v_reuseFailAlloc_4733_;
goto v_reusejp_4728_;
}
v_reusejp_4728_:
{
lean_object* v___x_4731_; 
if (v_isShared_4708_ == 0)
{
lean_ctor_set(v___x_4707_, 4, v___x_4729_);
lean_ctor_set(v___x_4707_, 3, v___y_4725_);
lean_ctor_set(v___x_4707_, 2, v_v_4711_);
lean_ctor_set(v___x_4707_, 1, v_k_4710_);
lean_ctor_set(v___x_4707_, 0, v___x_4722_);
v___x_4731_ = v___x_4707_;
goto v_reusejp_4730_;
}
else
{
lean_object* v_reuseFailAlloc_4732_; 
v_reuseFailAlloc_4732_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4732_, 0, v___x_4722_);
lean_ctor_set(v_reuseFailAlloc_4732_, 1, v_k_4710_);
lean_ctor_set(v_reuseFailAlloc_4732_, 2, v_v_4711_);
lean_ctor_set(v_reuseFailAlloc_4732_, 3, v___y_4725_);
lean_ctor_set(v_reuseFailAlloc_4732_, 4, v___x_4729_);
v___x_4731_ = v_reuseFailAlloc_4732_;
goto v_reusejp_4730_;
}
v_reusejp_4730_:
{
return v___x_4731_;
}
}
}
v___jp_4734_:
{
lean_object* v___x_4736_; lean_object* v___x_4738_; 
v___x_4736_ = lean_nat_add(v___x_4721_, v___y_4735_);
lean_dec(v___y_4735_);
lean_dec(v___x_4721_);
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v_l_4712_);
lean_ctor_set(v___x_4547_, 0, v___x_4736_);
v___x_4738_ = v___x_4547_;
goto v_reusejp_4737_;
}
else
{
lean_object* v_reuseFailAlloc_4742_; 
v_reuseFailAlloc_4742_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4742_, 0, v___x_4736_);
lean_ctor_set(v_reuseFailAlloc_4742_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4742_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4742_, 3, v_l_4544_);
lean_ctor_set(v_reuseFailAlloc_4742_, 4, v_l_4712_);
v___x_4738_ = v_reuseFailAlloc_4742_;
goto v_reusejp_4737_;
}
v_reusejp_4737_:
{
lean_object* v___x_4739_; 
v___x_4739_ = lean_nat_add(v___x_4691_, v_size_4714_);
if (lean_obj_tag(v_r_4713_) == 0)
{
lean_object* v_size_4740_; 
v_size_4740_ = lean_ctor_get(v_r_4713_, 0);
lean_inc(v_size_4740_);
v___y_4724_ = v___x_4739_;
v___y_4725_ = v___x_4738_;
v___y_4726_ = v_size_4740_;
goto v___jp_4723_;
}
else
{
lean_object* v___x_4741_; 
v___x_4741_ = lean_unsigned_to_nat(0u);
v___y_4724_ = v___x_4739_;
v___y_4725_ = v___x_4738_;
v___y_4726_ = v___x_4741_;
goto v___jp_4723_;
}
}
}
}
}
else
{
lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4755_; 
lean_del_object(v___x_4547_);
v___x_4751_ = lean_nat_add(v___x_4691_, v_size_4692_);
v___x_4752_ = lean_nat_add(v___x_4751_, v_size_4693_);
lean_dec(v_size_4693_);
v___x_4753_ = lean_nat_add(v___x_4751_, v_size_4709_);
lean_dec(v___x_4751_);
lean_inc_ref(v_l_4544_);
if (v_isShared_4708_ == 0)
{
lean_ctor_set(v___x_4707_, 4, v_l_4696_);
lean_ctor_set(v___x_4707_, 3, v_l_4544_);
lean_ctor_set(v___x_4707_, 2, v_v_4543_);
lean_ctor_set(v___x_4707_, 1, v_k_4542_);
lean_ctor_set(v___x_4707_, 0, v___x_4753_);
v___x_4755_ = v___x_4707_;
goto v_reusejp_4754_;
}
else
{
lean_object* v_reuseFailAlloc_4768_; 
v_reuseFailAlloc_4768_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4768_, 0, v___x_4753_);
lean_ctor_set(v_reuseFailAlloc_4768_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4768_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4768_, 3, v_l_4544_);
lean_ctor_set(v_reuseFailAlloc_4768_, 4, v_l_4696_);
v___x_4755_ = v_reuseFailAlloc_4768_;
goto v_reusejp_4754_;
}
v_reusejp_4754_:
{
lean_object* v___x_4757_; uint8_t v_isShared_4758_; uint8_t v_isSharedCheck_4762_; 
v_isSharedCheck_4762_ = !lean_is_exclusive(v_l_4544_);
if (v_isSharedCheck_4762_ == 0)
{
lean_object* v_unused_4763_; lean_object* v_unused_4764_; lean_object* v_unused_4765_; lean_object* v_unused_4766_; lean_object* v_unused_4767_; 
v_unused_4763_ = lean_ctor_get(v_l_4544_, 4);
lean_dec(v_unused_4763_);
v_unused_4764_ = lean_ctor_get(v_l_4544_, 3);
lean_dec(v_unused_4764_);
v_unused_4765_ = lean_ctor_get(v_l_4544_, 2);
lean_dec(v_unused_4765_);
v_unused_4766_ = lean_ctor_get(v_l_4544_, 1);
lean_dec(v_unused_4766_);
v_unused_4767_ = lean_ctor_get(v_l_4544_, 0);
lean_dec(v_unused_4767_);
v___x_4757_ = v_l_4544_;
v_isShared_4758_ = v_isSharedCheck_4762_;
goto v_resetjp_4756_;
}
else
{
lean_dec(v_l_4544_);
v___x_4757_ = lean_box(0);
v_isShared_4758_ = v_isSharedCheck_4762_;
goto v_resetjp_4756_;
}
v_resetjp_4756_:
{
lean_object* v___x_4760_; 
if (v_isShared_4758_ == 0)
{
lean_ctor_set(v___x_4757_, 4, v_r_4697_);
lean_ctor_set(v___x_4757_, 3, v___x_4755_);
lean_ctor_set(v___x_4757_, 2, v_v_4695_);
lean_ctor_set(v___x_4757_, 1, v_k_4694_);
lean_ctor_set(v___x_4757_, 0, v___x_4752_);
v___x_4760_ = v___x_4757_;
goto v_reusejp_4759_;
}
else
{
lean_object* v_reuseFailAlloc_4761_; 
v_reuseFailAlloc_4761_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4761_, 0, v___x_4752_);
lean_ctor_set(v_reuseFailAlloc_4761_, 1, v_k_4694_);
lean_ctor_set(v_reuseFailAlloc_4761_, 2, v_v_4695_);
lean_ctor_set(v_reuseFailAlloc_4761_, 3, v___x_4755_);
lean_ctor_set(v_reuseFailAlloc_4761_, 4, v_r_4697_);
v___x_4760_ = v_reuseFailAlloc_4761_;
goto v_reusejp_4759_;
}
v_reusejp_4759_:
{
return v___x_4760_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4775_; 
v_l_4775_ = lean_ctor_get(v_impl_4690_, 3);
lean_inc(v_l_4775_);
if (lean_obj_tag(v_l_4775_) == 0)
{
lean_object* v_r_4776_; lean_object* v_k_4777_; lean_object* v_v_4778_; lean_object* v___x_4780_; uint8_t v_isShared_4781_; uint8_t v_isSharedCheck_4801_; 
v_r_4776_ = lean_ctor_get(v_impl_4690_, 4);
v_k_4777_ = lean_ctor_get(v_impl_4690_, 1);
v_v_4778_ = lean_ctor_get(v_impl_4690_, 2);
v_isSharedCheck_4801_ = !lean_is_exclusive(v_impl_4690_);
if (v_isSharedCheck_4801_ == 0)
{
lean_object* v_unused_4802_; lean_object* v_unused_4803_; 
v_unused_4802_ = lean_ctor_get(v_impl_4690_, 3);
lean_dec(v_unused_4802_);
v_unused_4803_ = lean_ctor_get(v_impl_4690_, 0);
lean_dec(v_unused_4803_);
v___x_4780_ = v_impl_4690_;
v_isShared_4781_ = v_isSharedCheck_4801_;
goto v_resetjp_4779_;
}
else
{
lean_inc(v_r_4776_);
lean_inc(v_v_4778_);
lean_inc(v_k_4777_);
lean_dec(v_impl_4690_);
v___x_4780_ = lean_box(0);
v_isShared_4781_ = v_isSharedCheck_4801_;
goto v_resetjp_4779_;
}
v_resetjp_4779_:
{
lean_object* v_k_4782_; lean_object* v_v_4783_; lean_object* v___x_4785_; uint8_t v_isShared_4786_; uint8_t v_isSharedCheck_4797_; 
v_k_4782_ = lean_ctor_get(v_l_4775_, 1);
v_v_4783_ = lean_ctor_get(v_l_4775_, 2);
v_isSharedCheck_4797_ = !lean_is_exclusive(v_l_4775_);
if (v_isSharedCheck_4797_ == 0)
{
lean_object* v_unused_4798_; lean_object* v_unused_4799_; lean_object* v_unused_4800_; 
v_unused_4798_ = lean_ctor_get(v_l_4775_, 4);
lean_dec(v_unused_4798_);
v_unused_4799_ = lean_ctor_get(v_l_4775_, 3);
lean_dec(v_unused_4799_);
v_unused_4800_ = lean_ctor_get(v_l_4775_, 0);
lean_dec(v_unused_4800_);
v___x_4785_ = v_l_4775_;
v_isShared_4786_ = v_isSharedCheck_4797_;
goto v_resetjp_4784_;
}
else
{
lean_inc(v_v_4783_);
lean_inc(v_k_4782_);
lean_dec(v_l_4775_);
v___x_4785_ = lean_box(0);
v_isShared_4786_ = v_isSharedCheck_4797_;
goto v_resetjp_4784_;
}
v_resetjp_4784_:
{
lean_object* v___x_4787_; lean_object* v___x_4789_; 
v___x_4787_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4776_, 2);
if (v_isShared_4786_ == 0)
{
lean_ctor_set(v___x_4785_, 4, v_r_4776_);
lean_ctor_set(v___x_4785_, 3, v_r_4776_);
lean_ctor_set(v___x_4785_, 2, v_v_4543_);
lean_ctor_set(v___x_4785_, 1, v_k_4542_);
lean_ctor_set(v___x_4785_, 0, v___x_4691_);
v___x_4789_ = v___x_4785_;
goto v_reusejp_4788_;
}
else
{
lean_object* v_reuseFailAlloc_4796_; 
v_reuseFailAlloc_4796_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4796_, 0, v___x_4691_);
lean_ctor_set(v_reuseFailAlloc_4796_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4796_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4796_, 3, v_r_4776_);
lean_ctor_set(v_reuseFailAlloc_4796_, 4, v_r_4776_);
v___x_4789_ = v_reuseFailAlloc_4796_;
goto v_reusejp_4788_;
}
v_reusejp_4788_:
{
lean_object* v___x_4791_; 
lean_inc(v_r_4776_);
if (v_isShared_4781_ == 0)
{
lean_ctor_set(v___x_4780_, 3, v_r_4776_);
lean_ctor_set(v___x_4780_, 0, v___x_4691_);
v___x_4791_ = v___x_4780_;
goto v_reusejp_4790_;
}
else
{
lean_object* v_reuseFailAlloc_4795_; 
v_reuseFailAlloc_4795_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4795_, 0, v___x_4691_);
lean_ctor_set(v_reuseFailAlloc_4795_, 1, v_k_4777_);
lean_ctor_set(v_reuseFailAlloc_4795_, 2, v_v_4778_);
lean_ctor_set(v_reuseFailAlloc_4795_, 3, v_r_4776_);
lean_ctor_set(v_reuseFailAlloc_4795_, 4, v_r_4776_);
v___x_4791_ = v_reuseFailAlloc_4795_;
goto v_reusejp_4790_;
}
v_reusejp_4790_:
{
lean_object* v___x_4793_; 
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v___x_4791_);
lean_ctor_set(v___x_4547_, 3, v___x_4789_);
lean_ctor_set(v___x_4547_, 2, v_v_4783_);
lean_ctor_set(v___x_4547_, 1, v_k_4782_);
lean_ctor_set(v___x_4547_, 0, v___x_4787_);
v___x_4793_ = v___x_4547_;
goto v_reusejp_4792_;
}
else
{
lean_object* v_reuseFailAlloc_4794_; 
v_reuseFailAlloc_4794_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4794_, 0, v___x_4787_);
lean_ctor_set(v_reuseFailAlloc_4794_, 1, v_k_4782_);
lean_ctor_set(v_reuseFailAlloc_4794_, 2, v_v_4783_);
lean_ctor_set(v_reuseFailAlloc_4794_, 3, v___x_4789_);
lean_ctor_set(v_reuseFailAlloc_4794_, 4, v___x_4791_);
v___x_4793_ = v_reuseFailAlloc_4794_;
goto v_reusejp_4792_;
}
v_reusejp_4792_:
{
return v___x_4793_;
}
}
}
}
}
}
else
{
lean_object* v_r_4804_; 
v_r_4804_ = lean_ctor_get(v_impl_4690_, 4);
lean_inc(v_r_4804_);
if (lean_obj_tag(v_r_4804_) == 0)
{
lean_object* v_k_4805_; lean_object* v_v_4806_; lean_object* v___x_4808_; uint8_t v_isShared_4809_; uint8_t v_isSharedCheck_4817_; 
v_k_4805_ = lean_ctor_get(v_impl_4690_, 1);
v_v_4806_ = lean_ctor_get(v_impl_4690_, 2);
v_isSharedCheck_4817_ = !lean_is_exclusive(v_impl_4690_);
if (v_isSharedCheck_4817_ == 0)
{
lean_object* v_unused_4818_; lean_object* v_unused_4819_; lean_object* v_unused_4820_; 
v_unused_4818_ = lean_ctor_get(v_impl_4690_, 4);
lean_dec(v_unused_4818_);
v_unused_4819_ = lean_ctor_get(v_impl_4690_, 3);
lean_dec(v_unused_4819_);
v_unused_4820_ = lean_ctor_get(v_impl_4690_, 0);
lean_dec(v_unused_4820_);
v___x_4808_ = v_impl_4690_;
v_isShared_4809_ = v_isSharedCheck_4817_;
goto v_resetjp_4807_;
}
else
{
lean_inc(v_v_4806_);
lean_inc(v_k_4805_);
lean_dec(v_impl_4690_);
v___x_4808_ = lean_box(0);
v_isShared_4809_ = v_isSharedCheck_4817_;
goto v_resetjp_4807_;
}
v_resetjp_4807_:
{
lean_object* v___x_4810_; lean_object* v___x_4812_; 
v___x_4810_ = lean_unsigned_to_nat(3u);
if (v_isShared_4809_ == 0)
{
lean_ctor_set(v___x_4808_, 4, v_l_4775_);
lean_ctor_set(v___x_4808_, 2, v_v_4543_);
lean_ctor_set(v___x_4808_, 1, v_k_4542_);
lean_ctor_set(v___x_4808_, 0, v___x_4691_);
v___x_4812_ = v___x_4808_;
goto v_reusejp_4811_;
}
else
{
lean_object* v_reuseFailAlloc_4816_; 
v_reuseFailAlloc_4816_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4816_, 0, v___x_4691_);
lean_ctor_set(v_reuseFailAlloc_4816_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4816_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4816_, 3, v_l_4775_);
lean_ctor_set(v_reuseFailAlloc_4816_, 4, v_l_4775_);
v___x_4812_ = v_reuseFailAlloc_4816_;
goto v_reusejp_4811_;
}
v_reusejp_4811_:
{
lean_object* v___x_4814_; 
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v_r_4804_);
lean_ctor_set(v___x_4547_, 3, v___x_4812_);
lean_ctor_set(v___x_4547_, 2, v_v_4806_);
lean_ctor_set(v___x_4547_, 1, v_k_4805_);
lean_ctor_set(v___x_4547_, 0, v___x_4810_);
v___x_4814_ = v___x_4547_;
goto v_reusejp_4813_;
}
else
{
lean_object* v_reuseFailAlloc_4815_; 
v_reuseFailAlloc_4815_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4815_, 0, v___x_4810_);
lean_ctor_set(v_reuseFailAlloc_4815_, 1, v_k_4805_);
lean_ctor_set(v_reuseFailAlloc_4815_, 2, v_v_4806_);
lean_ctor_set(v_reuseFailAlloc_4815_, 3, v___x_4812_);
lean_ctor_set(v_reuseFailAlloc_4815_, 4, v_r_4804_);
v___x_4814_ = v_reuseFailAlloc_4815_;
goto v_reusejp_4813_;
}
v_reusejp_4813_:
{
return v___x_4814_;
}
}
}
}
else
{
lean_object* v___x_4821_; lean_object* v___x_4823_; 
v___x_4821_ = lean_unsigned_to_nat(2u);
if (v_isShared_4548_ == 0)
{
lean_ctor_set(v___x_4547_, 4, v_impl_4690_);
lean_ctor_set(v___x_4547_, 3, v_r_4804_);
lean_ctor_set(v___x_4547_, 0, v___x_4821_);
v___x_4823_ = v___x_4547_;
goto v_reusejp_4822_;
}
else
{
lean_object* v_reuseFailAlloc_4824_; 
v_reuseFailAlloc_4824_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4824_, 0, v___x_4821_);
lean_ctor_set(v_reuseFailAlloc_4824_, 1, v_k_4542_);
lean_ctor_set(v_reuseFailAlloc_4824_, 2, v_v_4543_);
lean_ctor_set(v_reuseFailAlloc_4824_, 3, v_r_4804_);
lean_ctor_set(v_reuseFailAlloc_4824_, 4, v_impl_4690_);
v___x_4823_ = v_reuseFailAlloc_4824_;
goto v_reusejp_4822_;
}
v_reusejp_4822_:
{
return v___x_4823_;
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
lean_object* v___x_4826_; lean_object* v___x_4827_; 
v___x_4826_ = lean_unsigned_to_nat(1u);
v___x_4827_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4827_, 0, v___x_4826_);
lean_ctor_set(v___x_4827_, 1, v_k_4538_);
lean_ctor_set(v___x_4827_, 2, v_v_4539_);
lean_ctor_set(v___x_4827_, 3, v_t_4540_);
lean_ctor_set(v___x_4827_, 4, v_t_4540_);
return v___x_4827_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(lean_object* v_t_4828_, lean_object* v_k_4829_){
_start:
{
if (lean_obj_tag(v_t_4828_) == 0)
{
lean_object* v_k_4830_; lean_object* v_v_4831_; lean_object* v_l_4832_; lean_object* v_r_4833_; uint8_t v___x_4834_; 
v_k_4830_ = lean_ctor_get(v_t_4828_, 1);
v_v_4831_ = lean_ctor_get(v_t_4828_, 2);
v_l_4832_ = lean_ctor_get(v_t_4828_, 3);
v_r_4833_ = lean_ctor_get(v_t_4828_, 4);
v___x_4834_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4829_, v_k_4830_);
switch(v___x_4834_)
{
case 0:
{
v_t_4828_ = v_l_4832_;
goto _start;
}
case 1:
{
lean_object* v___x_4836_; 
lean_inc(v_v_4831_);
v___x_4836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4836_, 0, v_v_4831_);
return v___x_4836_;
}
default: 
{
v_t_4828_ = v_r_4833_;
goto _start;
}
}
}
else
{
lean_object* v___x_4838_; 
v___x_4838_ = lean_box(0);
return v___x_4838_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg___boxed(lean_object* v_t_4839_, lean_object* v_k_4840_){
_start:
{
lean_object* v_res_4841_; 
v_res_4841_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_t_4839_, v_k_4840_);
lean_dec(v_k_4840_);
lean_dec(v_t_4839_);
return v_res_4841_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_insert___redArg(lean_object* v_map_4842_, lean_object* v_k_4843_, lean_object* v_v_4844_){
_start:
{
lean_object* v___x_4845_; 
v___x_4845_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_4842_, v_k_4843_);
if (lean_obj_tag(v___x_4845_) == 0)
{
lean_object* v___x_4846_; lean_object* v___x_4847_; lean_object* v___x_4848_; 
v___x_4846_ = lean_box(0);
v___x_4847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4847_, 0, v_v_4844_);
lean_ctor_set(v___x_4847_, 1, v___x_4846_);
v___x_4848_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4843_, v___x_4847_, v_map_4842_);
return v___x_4848_;
}
else
{
lean_object* v_val_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; 
v_val_4849_ = lean_ctor_get(v___x_4845_, 0);
lean_inc(v_val_4849_);
lean_dec_ref_known(v___x_4845_, 1);
v___x_4850_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4850_, 0, v_v_4844_);
lean_ctor_set(v___x_4850_, 1, v_val_4849_);
v___x_4851_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4843_, v___x_4850_, v_map_4842_);
return v___x_4851_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_insert(lean_object* v_00_u03b1_4852_, lean_object* v_map_4853_, lean_object* v_k_4854_, lean_object* v_v_4855_){
_start:
{
lean_object* v___x_4856_; 
v___x_4856_ = l_Lean_Parser_TokenMap_insert___redArg(v_map_4853_, v_k_4854_, v_v_4855_);
return v___x_4856_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0(lean_object* v_00_u03b4_4857_, lean_object* v_t_4858_, lean_object* v_k_4859_){
_start:
{
lean_object* v___x_4860_; 
v___x_4860_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_t_4858_, v_k_4859_);
return v___x_4860_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___boxed(lean_object* v_00_u03b4_4861_, lean_object* v_t_4862_, lean_object* v_k_4863_){
_start:
{
lean_object* v_res_4864_; 
v_res_4864_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0(v_00_u03b4_4861_, v_t_4862_, v_k_4863_);
lean_dec(v_k_4863_);
lean_dec(v_t_4862_);
return v_res_4864_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1(lean_object* v_00_u03b2_4865_, lean_object* v_k_4866_, lean_object* v_v_4867_, lean_object* v_t_4868_, lean_object* v_hl_4869_){
_start:
{
lean_object* v___x_4870_; 
v___x_4870_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Parser_TokenMap_insert_spec__1___redArg(v_k_4866_, v_v_4867_, v_t_4868_);
return v___x_4870_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited___redArg(){
_start:
{
lean_object* v___x_4872_; 
v___x_4872_ = lean_box(1);
return v___x_4872_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited___redArg___boxed(lean_object* v___dummy_4873_){
_start:
{
lean_object* v_res_4874_; 
v_res_4874_ = l_Lean_Parser_TokenMap_instInhabited___redArg();
return v_res_4874_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instInhabited(lean_object* v_00_u03b1_4875_){
_start:
{
lean_object* v___x_4876_; 
v___x_4876_ = lean_box(1);
return v___x_4876_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection___redArg(){
_start:
{
lean_object* v___x_4878_; 
v___x_4878_ = lean_box(1);
return v___x_4878_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection___redArg___boxed(lean_object* v___dummy_4879_){
_start:
{
lean_object* v_res_4880_; 
v_res_4880_ = l_Lean_Parser_TokenMap_instEmptyCollection___redArg();
return v_res_4880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instEmptyCollection(lean_object* v_00_u03b1_4881_){
_start:
{
lean_object* v___x_4882_; 
v___x_4882_ = lean_box(1);
return v___x_4882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__0(lean_object* v_f_4883_, lean_object* v_a_4884_, lean_object* v_b_4885_, lean_object* v_c_4886_){
_start:
{
lean_object* v___x_4887_; lean_object* v___x_4888_; 
v___x_4887_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4887_, 0, v_a_4884_);
lean_ctor_set(v___x_4887_, 1, v_b_4885_);
v___x_4888_ = lean_apply_2(v_f_4883_, v___x_4887_, v_c_4886_);
return v___x_4888_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__1(lean_object* v_toPure_4889_, lean_object* v_____do__lift_4890_){
_start:
{
lean_object* v_a_4891_; lean_object* v___x_4892_; 
v_a_4891_ = lean_ctor_get(v_____do__lift_4890_, 0);
lean_inc(v_a_4891_);
lean_dec_ref(v_____do__lift_4890_);
v___x_4892_ = lean_apply_2(v_toPure_4889_, lean_box(0), v_a_4891_);
return v___x_4892_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg(lean_object* v_inst_4893_, lean_object* v_m_4894_, lean_object* v_init_4895_, lean_object* v_f_4896_){
_start:
{
lean_object* v_toApplicative_4897_; lean_object* v_toBind_4898_; lean_object* v_toPure_4899_; lean_object* v___f_4900_; lean_object* v___x_4901_; lean_object* v___f_4902_; lean_object* v___x_4903_; 
v_toApplicative_4897_ = lean_ctor_get(v_inst_4893_, 0);
v_toBind_4898_ = lean_ctor_get(v_inst_4893_, 1);
lean_inc(v_toBind_4898_);
v_toPure_4899_ = lean_ctor_get(v_toApplicative_4897_, 1);
lean_inc(v_toPure_4899_);
v___f_4900_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_4900_, 0, v_f_4896_);
v___x_4901_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_4893_, v___f_4900_, v_init_4895_, v_m_4894_);
v___f_4902_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4902_, 0, v_toPure_4899_);
v___x_4903_ = lean_apply_4(v_toBind_4898_, lean_box(0), lean_box(0), v___x_4901_, v___f_4902_);
return v___x_4903_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1(lean_object* v_m_4904_, lean_object* v_00_u03b1_4905_, lean_object* v_inst_4906_, lean_object* v_00_u03b2_4907_, lean_object* v_m_4908_, lean_object* v_init_4909_, lean_object* v_f_4910_){
_start:
{
lean_object* v_toApplicative_4911_; lean_object* v_toBind_4912_; lean_object* v_toPure_4913_; lean_object* v___f_4914_; lean_object* v___x_4915_; lean_object* v___f_4916_; lean_object* v___x_4917_; 
v_toApplicative_4911_ = lean_ctor_get(v_inst_4906_, 0);
v_toBind_4912_ = lean_ctor_get(v_inst_4906_, 1);
lean_inc(v_toBind_4912_);
v_toPure_4913_ = lean_ctor_get(v_toApplicative_4911_, 1);
lean_inc(v_toPure_4913_);
v___f_4914_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_4914_, 0, v_f_4910_);
v___x_4915_ = l_Std_DTreeMap_Internal_Impl_forInStep___redArg(v_inst_4906_, v___f_4914_, v_init_4909_, v_m_4908_);
v___f_4916_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4916_, 0, v_toPure_4913_);
v___x_4917_ = lean_apply_4(v_toBind_4912_, lean_box(0), lean_box(0), v___x_4915_, v___f_4916_);
return v___x_4917_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___redArg(lean_object* v_inst_4918_){
_start:
{
lean_object* v___x_4919_; 
v___x_4919_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_4919_, 0, lean_box(0));
lean_closure_set(v___x_4919_, 1, lean_box(0));
lean_closure_set(v___x_4919_, 2, v_inst_4918_);
return v___x_4919_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_TokenMap_instForInProdNameListOfMonad(lean_object* v_m_4920_, lean_object* v_00_u03b1_4921_, lean_object* v_inst_4922_){
_start:
{
lean_object* v___x_4923_; 
v___x_4923_ = lean_alloc_closure((void*)(l_Lean_Parser_TokenMap_instForInProdNameListOfMonad___aux__1), 7, 3);
lean_closure_set(v___x_4923_, 0, lean_box(0));
lean_closure_set(v___x_4923_, 1, lean_box(0));
lean_closure_set(v___x_4923_, 2, v_inst_4922_);
return v___x_4923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl(uint8_t v_x_4928_){
_start:
{
lean_object* v___x_4929_; lean_object* v___x_4930_; 
v___x_4929_ = lean_box(v_x_4928_);
v___x_4930_ = lean_obj_tag_nat(v___x_4929_);
lean_dec(v___x_4929_);
return v___x_4930_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl___boxed(lean_object* v_x_4931_){
_start:
{
uint8_t v_x_4__boxed_4932_; lean_object* v_res_4933_; 
v_x_4__boxed_4932_ = lean_unbox(v_x_4931_);
v_res_4933_ = l_Lean_Parser_LeadingIdentBehavior_ctorIdx___impl(v_x_4__boxed_4932_);
return v_res_4933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg(lean_object* v_k_4934_){
_start:
{
lean_inc(v_k_4934_);
return v_k_4934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg___boxed(lean_object* v_k_4935_){
_start:
{
lean_object* v_res_4936_; 
v_res_4936_ = l_Lean_Parser_LeadingIdentBehavior_ctorElim___redArg(v_k_4935_);
lean_dec(v_k_4935_);
return v_res_4936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim(lean_object* v_motive_4937_, lean_object* v_ctorIdx_4938_, uint8_t v_t_4939_, lean_object* v_h_4940_, lean_object* v_k_4941_){
_start:
{
lean_inc(v_k_4941_);
return v_k_4941_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_ctorElim___boxed(lean_object* v_motive_4942_, lean_object* v_ctorIdx_4943_, lean_object* v_t_4944_, lean_object* v_h_4945_, lean_object* v_k_4946_){
_start:
{
uint8_t v_t_boxed_4947_; lean_object* v_res_4948_; 
v_t_boxed_4947_ = lean_unbox(v_t_4944_);
v_res_4948_ = l_Lean_Parser_LeadingIdentBehavior_ctorElim(v_motive_4942_, v_ctorIdx_4943_, v_t_boxed_4947_, v_h_4945_, v_k_4946_);
lean_dec(v_k_4946_);
lean_dec(v_ctorIdx_4943_);
return v_res_4948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg(lean_object* v_default_4949_){
_start:
{
lean_inc(v_default_4949_);
return v_default_4949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg___boxed(lean_object* v_default_4950_){
_start:
{
lean_object* v_res_4951_; 
v_res_4951_ = l_Lean_Parser_LeadingIdentBehavior_default_elim___redArg(v_default_4950_);
lean_dec(v_default_4950_);
return v_res_4951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim(lean_object* v_motive_4952_, uint8_t v_t_4953_, lean_object* v_h_4954_, lean_object* v_default_4955_){
_start:
{
lean_inc(v_default_4955_);
return v_default_4955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_default_elim___boxed(lean_object* v_motive_4956_, lean_object* v_t_4957_, lean_object* v_h_4958_, lean_object* v_default_4959_){
_start:
{
uint8_t v_t_boxed_4960_; lean_object* v_res_4961_; 
v_t_boxed_4960_ = lean_unbox(v_t_4957_);
v_res_4961_ = l_Lean_Parser_LeadingIdentBehavior_default_elim(v_motive_4956_, v_t_boxed_4960_, v_h_4958_, v_default_4959_);
lean_dec(v_default_4959_);
return v_res_4961_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg(lean_object* v_symbol_4962_){
_start:
{
lean_inc(v_symbol_4962_);
return v_symbol_4962_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg___boxed(lean_object* v_symbol_4963_){
_start:
{
lean_object* v_res_4964_; 
v_res_4964_ = l_Lean_Parser_LeadingIdentBehavior_symbol_elim___redArg(v_symbol_4963_);
lean_dec(v_symbol_4963_);
return v_res_4964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim(lean_object* v_motive_4965_, uint8_t v_t_4966_, lean_object* v_h_4967_, lean_object* v_symbol_4968_){
_start:
{
lean_inc(v_symbol_4968_);
return v_symbol_4968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_symbol_elim___boxed(lean_object* v_motive_4969_, lean_object* v_t_4970_, lean_object* v_h_4971_, lean_object* v_symbol_4972_){
_start:
{
uint8_t v_t_boxed_4973_; lean_object* v_res_4974_; 
v_t_boxed_4973_ = lean_unbox(v_t_4970_);
v_res_4974_ = l_Lean_Parser_LeadingIdentBehavior_symbol_elim(v_motive_4969_, v_t_boxed_4973_, v_h_4971_, v_symbol_4972_);
lean_dec(v_symbol_4972_);
return v_res_4974_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg(lean_object* v_both_4975_){
_start:
{
lean_inc(v_both_4975_);
return v_both_4975_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg___boxed(lean_object* v_both_4976_){
_start:
{
lean_object* v_res_4977_; 
v_res_4977_ = l_Lean_Parser_LeadingIdentBehavior_both_elim___redArg(v_both_4976_);
lean_dec(v_both_4976_);
return v_res_4977_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim(lean_object* v_motive_4978_, uint8_t v_t_4979_, lean_object* v_h_4980_, lean_object* v_both_4981_){
_start:
{
lean_inc(v_both_4981_);
return v_both_4981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_LeadingIdentBehavior_both_elim___boxed(lean_object* v_motive_4982_, lean_object* v_t_4983_, lean_object* v_h_4984_, lean_object* v_both_4985_){
_start:
{
uint8_t v_t_boxed_4986_; lean_object* v_res_4987_; 
v_t_boxed_4986_ = lean_unbox(v_t_4983_);
v_res_4987_ = l_Lean_Parser_LeadingIdentBehavior_both_elim(v_motive_4982_, v_t_boxed_4986_, v_h_4984_, v_both_4985_);
lean_dec(v_both_4985_);
return v_res_4987_;
}
}
static uint8_t _init_l_Lean_Parser_instInhabitedLeadingIdentBehavior_default(void){
_start:
{
uint8_t v___x_4988_; 
v___x_4988_ = 0;
return v___x_4988_;
}
}
static uint8_t _init_l_Lean_Parser_instInhabitedLeadingIdentBehavior(void){
_start:
{
uint8_t v___x_4989_; 
v___x_4989_ = 0;
return v___x_4989_;
}
}
LEAN_EXPORT uint8_t l_Lean_Parser_instBEqLeadingIdentBehavior_beq(uint8_t v_x_4990_, uint8_t v_y_4991_){
_start:
{
lean_object* v___x_4992_; lean_object* v___x_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; uint8_t v___x_4996_; 
v___x_4992_ = lean_box(v_x_4990_);
v___x_4993_ = lean_obj_tag_nat(v___x_4992_);
lean_dec(v___x_4992_);
v___x_4994_ = lean_box(v_y_4991_);
v___x_4995_ = lean_obj_tag_nat(v___x_4994_);
lean_dec(v___x_4994_);
v___x_4996_ = lean_nat_dec_eq(v___x_4993_, v___x_4995_);
return v___x_4996_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instBEqLeadingIdentBehavior_beq___boxed(lean_object* v_x_4997_, lean_object* v_y_4998_){
_start:
{
uint8_t v_x_24__boxed_4999_; uint8_t v_y_25__boxed_5000_; uint8_t v_res_5001_; lean_object* v_r_5002_; 
v_x_24__boxed_4999_ = lean_unbox(v_x_4997_);
v_y_25__boxed_5000_ = lean_unbox(v_y_4998_);
v_res_5001_ = l_Lean_Parser_instBEqLeadingIdentBehavior_beq(v_x_24__boxed_4999_, v_y_25__boxed_5000_);
v_r_5002_ = lean_box(v_res_5001_);
return v_r_5002_;
}
}
static lean_object* _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6(void){
_start:
{
lean_object* v___x_5014_; lean_object* v___x_5015_; 
v___x_5014_ = lean_unsigned_to_nat(2u);
v___x_5015_ = lean_nat_to_int(v___x_5014_);
return v___x_5015_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr(uint8_t v_x_5016_, lean_object* v_prec_5017_){
_start:
{
lean_object* v___y_5019_; lean_object* v___y_5026_; lean_object* v___y_5033_; 
switch(v_x_5016_)
{
case 0:
{
lean_object* v___x_5039_; uint8_t v___x_5040_; 
v___x_5039_ = lean_unsigned_to_nat(1024u);
v___x_5040_ = lean_nat_dec_le(v___x_5039_, v_prec_5017_);
if (v___x_5040_ == 0)
{
lean_object* v___x_5041_; 
v___x_5041_ = lean_obj_once(&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6, &l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6_once, _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6);
v___y_5019_ = v___x_5041_;
goto v___jp_5018_;
}
else
{
lean_object* v___x_5042_; 
v___x_5042_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___y_5019_ = v___x_5042_;
goto v___jp_5018_;
}
}
case 1:
{
lean_object* v___x_5043_; uint8_t v___x_5044_; 
v___x_5043_ = lean_unsigned_to_nat(1024u);
v___x_5044_ = lean_nat_dec_le(v___x_5043_, v_prec_5017_);
if (v___x_5044_ == 0)
{
lean_object* v___x_5045_; 
v___x_5045_ = lean_obj_once(&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6, &l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6_once, _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6);
v___y_5026_ = v___x_5045_;
goto v___jp_5025_;
}
else
{
lean_object* v___x_5046_; 
v___x_5046_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___y_5026_ = v___x_5046_;
goto v___jp_5025_;
}
}
default: 
{
lean_object* v___x_5047_; uint8_t v___x_5048_; 
v___x_5047_ = lean_unsigned_to_nat(1024u);
v___x_5048_ = lean_nat_dec_le(v___x_5047_, v_prec_5017_);
if (v___x_5048_ == 0)
{
lean_object* v___x_5049_; 
v___x_5049_ = lean_obj_once(&l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6, &l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6_once, _init_l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__6);
v___y_5033_ = v___x_5049_;
goto v___jp_5032_;
}
else
{
lean_object* v___x_5050_; 
v___x_5050_ = lean_obj_once(&l_Lean_Parser_incQuotDepth___closed__0, &l_Lean_Parser_incQuotDepth___closed__0_once, _init_l_Lean_Parser_incQuotDepth___closed__0);
v___y_5033_ = v___x_5050_;
goto v___jp_5032_;
}
}
}
v___jp_5018_:
{
lean_object* v___x_5020_; lean_object* v___x_5021_; uint8_t v___x_5022_; lean_object* v___x_5023_; lean_object* v___x_5024_; 
v___x_5020_ = ((lean_object*)(l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__1));
lean_inc(v___y_5019_);
v___x_5021_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5021_, 0, v___y_5019_);
lean_ctor_set(v___x_5021_, 1, v___x_5020_);
v___x_5022_ = 0;
v___x_5023_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5023_, 0, v___x_5021_);
lean_ctor_set_uint8(v___x_5023_, sizeof(void*)*1, v___x_5022_);
v___x_5024_ = l_Repr_addAppParen(v___x_5023_, v_prec_5017_);
return v___x_5024_;
}
v___jp_5025_:
{
lean_object* v___x_5027_; lean_object* v___x_5028_; uint8_t v___x_5029_; lean_object* v___x_5030_; lean_object* v___x_5031_; 
v___x_5027_ = ((lean_object*)(l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__3));
lean_inc(v___y_5026_);
v___x_5028_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5028_, 0, v___y_5026_);
lean_ctor_set(v___x_5028_, 1, v___x_5027_);
v___x_5029_ = 0;
v___x_5030_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5030_, 0, v___x_5028_);
lean_ctor_set_uint8(v___x_5030_, sizeof(void*)*1, v___x_5029_);
v___x_5031_ = l_Repr_addAppParen(v___x_5030_, v_prec_5017_);
return v___x_5031_;
}
v___jp_5032_:
{
lean_object* v___x_5034_; lean_object* v___x_5035_; uint8_t v___x_5036_; lean_object* v___x_5037_; lean_object* v___x_5038_; 
v___x_5034_ = ((lean_object*)(l_Lean_Parser_instReprLeadingIdentBehavior_repr___closed__5));
lean_inc(v___y_5033_);
v___x_5035_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_5035_, 0, v___y_5033_);
lean_ctor_set(v___x_5035_, 1, v___x_5034_);
v___x_5036_ = 0;
v___x_5037_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_5037_, 0, v___x_5035_);
lean_ctor_set_uint8(v___x_5037_, sizeof(void*)*1, v___x_5036_);
v___x_5038_ = l_Repr_addAppParen(v___x_5037_, v_prec_5017_);
return v___x_5038_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_instReprLeadingIdentBehavior_repr___boxed(lean_object* v_x_5051_, lean_object* v_prec_5052_){
_start:
{
uint8_t v_x_169__boxed_5053_; lean_object* v_res_5054_; 
v_x_169__boxed_5053_ = lean_unbox(v_x_5051_);
v_res_5054_ = l_Lean_Parser_instReprLeadingIdentBehavior_repr(v_x_169__boxed_5053_, v_prec_5052_);
lean_dec(v_prec_5052_);
return v_res_5054_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__0(void){
_start:
{
lean_object* v___x_5057_; 
v___x_5057_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_5057_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__1(void){
_start:
{
lean_object* v___x_5058_; lean_object* v___x_5059_; 
v___x_5058_ = lean_obj_once(&l_Lean_Parser_instInhabitedParserCategory_default___closed__0, &l_Lean_Parser_instInhabitedParserCategory_default___closed__0_once, _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__0);
v___x_5059_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5059_, 0, v___x_5058_);
return v___x_5059_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__2(void){
_start:
{
uint8_t v___x_5060_; lean_object* v___x_5061_; lean_object* v___x_5062_; lean_object* v___x_5063_; lean_object* v___x_5064_; 
v___x_5060_ = 0;
v___x_5061_ = ((lean_object*)(l_Lean_Parser_instInhabitedPrattParsingTables___closed__0));
v___x_5062_ = lean_obj_once(&l_Lean_Parser_instInhabitedParserCategory_default___closed__1, &l_Lean_Parser_instInhabitedParserCategory_default___closed__1_once, _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__1);
v___x_5063_ = lean_box(0);
v___x_5064_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_5064_, 0, v___x_5063_);
lean_ctor_set(v___x_5064_, 1, v___x_5062_);
lean_ctor_set(v___x_5064_, 2, v___x_5061_);
lean_ctor_set_uint8(v___x_5064_, sizeof(void*)*3, v___x_5060_);
return v___x_5064_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory_default(void){
_start:
{
lean_object* v___x_5065_; 
v___x_5065_ = lean_obj_once(&l_Lean_Parser_instInhabitedParserCategory_default___closed__2, &l_Lean_Parser_instInhabitedParserCategory_default___closed__2_once, _init_l_Lean_Parser_instInhabitedParserCategory_default___closed__2);
return v___x_5065_;
}
}
static lean_object* _init_l_Lean_Parser_instInhabitedParserCategory(void){
_start:
{
lean_object* v___x_5066_; 
v___x_5066_ = l_Lean_Parser_instInhabitedParserCategory_default;
return v___x_5066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___redArg(lean_object* v_map_5067_, lean_object* v_c_5068_, lean_object* v_s_5069_, uint8_t v_behavior_5070_){
_start:
{
lean_object* v___x_5071_; lean_object* v_fst_5072_; lean_object* v_snd_5073_; lean_object* v___x_5075_; uint8_t v_isShared_5076_; uint8_t v_isSharedCheck_5115_; 
v___x_5071_ = l_Lean_Parser_peekToken(v_c_5068_, v_s_5069_);
v_fst_5072_ = lean_ctor_get(v___x_5071_, 0);
v_snd_5073_ = lean_ctor_get(v___x_5071_, 1);
v_isSharedCheck_5115_ = !lean_is_exclusive(v___x_5071_);
if (v_isSharedCheck_5115_ == 0)
{
v___x_5075_ = v___x_5071_;
v_isShared_5076_ = v_isSharedCheck_5115_;
goto v_resetjp_5074_;
}
else
{
lean_inc(v_snd_5073_);
lean_inc(v_fst_5072_);
lean_dec(v___x_5071_);
v___x_5075_ = lean_box(0);
v_isShared_5076_ = v_isSharedCheck_5115_;
goto v_resetjp_5074_;
}
v_resetjp_5074_:
{
lean_object* v_n_5078_; 
if (lean_obj_tag(v_snd_5073_) == 0)
{
lean_object* v_a_5090_; lean_object* v___x_5091_; lean_object* v___x_5092_; 
lean_del_object(v___x_5075_);
lean_dec(v_fst_5072_);
v_a_5090_ = lean_ctor_get(v_snd_5073_, 0);
lean_inc(v_a_5090_);
lean_dec_ref_known(v_snd_5073_, 1);
v___x_5091_ = lean_box(0);
v___x_5092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5092_, 0, v_a_5090_);
lean_ctor_set(v___x_5092_, 1, v___x_5091_);
return v___x_5092_;
}
else
{
lean_object* v_a_5093_; 
v_a_5093_ = lean_ctor_get(v_snd_5073_, 0);
lean_inc(v_a_5093_);
lean_dec_ref_known(v_snd_5073_, 1);
switch(lean_obj_tag(v_a_5093_))
{
case 2:
{
lean_object* v_val_5094_; lean_object* v___x_5095_; lean_object* v___x_5096_; 
v_val_5094_ = lean_ctor_get(v_a_5093_, 1);
lean_inc_ref(v_val_5094_);
lean_dec_ref_known(v_a_5093_, 2);
v___x_5095_ = lean_box(0);
v___x_5096_ = l_Lean_Name_str___override(v___x_5095_, v_val_5094_);
v_n_5078_ = v___x_5096_;
goto v___jp_5077_;
}
case 3:
{
switch(v_behavior_5070_)
{
case 0:
{
lean_dec_ref_known(v_a_5093_, 4);
goto v___jp_5088_;
}
case 1:
{
lean_object* v_val_5097_; lean_object* v___x_5098_; 
v_val_5097_ = lean_ctor_get(v_a_5093_, 2);
lean_inc(v_val_5097_);
lean_dec_ref_known(v_a_5093_, 4);
v___x_5098_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5067_, v_val_5097_);
lean_dec(v_val_5097_);
if (lean_obj_tag(v___x_5098_) == 0)
{
goto v___jp_5088_;
}
else
{
lean_object* v_val_5099_; lean_object* v___x_5100_; 
lean_del_object(v___x_5075_);
v_val_5099_ = lean_ctor_get(v___x_5098_, 0);
lean_inc(v_val_5099_);
lean_dec_ref_known(v___x_5098_, 1);
v___x_5100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5100_, 0, v_fst_5072_);
lean_ctor_set(v___x_5100_, 1, v_val_5099_);
return v___x_5100_;
}
}
default: 
{
lean_object* v_val_5101_; lean_object* v___x_5102_; 
v_val_5101_ = lean_ctor_get(v_a_5093_, 2);
lean_inc(v_val_5101_);
lean_dec_ref_known(v_a_5093_, 4);
v___x_5102_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5067_, v_val_5101_);
if (lean_obj_tag(v___x_5102_) == 0)
{
lean_dec(v_val_5101_);
goto v___jp_5088_;
}
else
{
lean_object* v_val_5103_; lean_object* v___x_5104_; uint8_t v___x_5105_; 
lean_del_object(v___x_5075_);
v_val_5103_ = lean_ctor_get(v___x_5102_, 0);
lean_inc(v_val_5103_);
lean_dec_ref_known(v___x_5102_, 1);
v___x_5104_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v___x_5105_ = lean_name_eq(v_val_5101_, v___x_5104_);
lean_dec(v_val_5101_);
if (v___x_5105_ == 0)
{
lean_object* v___x_5106_; 
v___x_5106_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5067_, v___x_5104_);
if (lean_obj_tag(v___x_5106_) == 1)
{
lean_object* v_val_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; 
v_val_5107_ = lean_ctor_get(v___x_5106_, 0);
lean_inc(v_val_5107_);
lean_dec_ref_known(v___x_5106_, 1);
v___x_5108_ = l_List_appendTR___redArg(v_val_5103_, v_val_5107_);
v___x_5109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5109_, 0, v_fst_5072_);
lean_ctor_set(v___x_5109_, 1, v___x_5108_);
return v___x_5109_;
}
else
{
lean_object* v___x_5110_; 
lean_dec(v___x_5106_);
v___x_5110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5110_, 0, v_fst_5072_);
lean_ctor_set(v___x_5110_, 1, v_val_5103_);
return v___x_5110_;
}
}
else
{
lean_object* v___x_5111_; 
v___x_5111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5111_, 0, v_fst_5072_);
lean_ctor_set(v___x_5111_, 1, v_val_5103_);
return v___x_5111_;
}
}
}
}
}
case 1:
{
lean_object* v_kind_5112_; 
v_kind_5112_ = lean_ctor_get(v_a_5093_, 1);
lean_inc(v_kind_5112_);
lean_dec_ref_known(v_a_5093_, 3);
v_n_5078_ = v_kind_5112_;
goto v___jp_5077_;
}
default: 
{
lean_object* v___x_5113_; lean_object* v___x_5114_; 
lean_dec(v_a_5093_);
lean_del_object(v___x_5075_);
v___x_5113_ = lean_box(0);
v___x_5114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5114_, 0, v_fst_5072_);
lean_ctor_set(v___x_5114_, 1, v___x_5113_);
return v___x_5114_;
}
}
}
v___jp_5077_:
{
lean_object* v___x_5079_; 
v___x_5079_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_Parser_TokenMap_insert_spec__0___redArg(v_map_5067_, v_n_5078_);
lean_dec(v_n_5078_);
if (lean_obj_tag(v___x_5079_) == 1)
{
lean_object* v_val_5080_; lean_object* v___x_5082_; 
v_val_5080_ = lean_ctor_get(v___x_5079_, 0);
lean_inc(v_val_5080_);
lean_dec_ref_known(v___x_5079_, 1);
if (v_isShared_5076_ == 0)
{
lean_ctor_set(v___x_5075_, 1, v_val_5080_);
v___x_5082_ = v___x_5075_;
goto v_reusejp_5081_;
}
else
{
lean_object* v_reuseFailAlloc_5083_; 
v_reuseFailAlloc_5083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5083_, 0, v_fst_5072_);
lean_ctor_set(v_reuseFailAlloc_5083_, 1, v_val_5080_);
v___x_5082_ = v_reuseFailAlloc_5083_;
goto v_reusejp_5081_;
}
v_reusejp_5081_:
{
return v___x_5082_;
}
}
else
{
lean_object* v___x_5084_; lean_object* v___x_5086_; 
lean_dec(v___x_5079_);
v___x_5084_ = lean_box(0);
if (v_isShared_5076_ == 0)
{
lean_ctor_set(v___x_5075_, 1, v___x_5084_);
v___x_5086_ = v___x_5075_;
goto v_reusejp_5085_;
}
else
{
lean_object* v_reuseFailAlloc_5087_; 
v_reuseFailAlloc_5087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5087_, 0, v_fst_5072_);
lean_ctor_set(v_reuseFailAlloc_5087_, 1, v___x_5084_);
v___x_5086_ = v_reuseFailAlloc_5087_;
goto v_reusejp_5085_;
}
v_reusejp_5085_:
{
return v___x_5086_;
}
}
}
v___jp_5088_:
{
lean_object* v___x_5089_; 
v___x_5089_ = ((lean_object*)(l_Lean_Parser_identFn___closed__0));
v_n_5078_ = v___x_5089_;
goto v___jp_5077_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___redArg___boxed(lean_object* v_map_5116_, lean_object* v_c_5117_, lean_object* v_s_5118_, lean_object* v_behavior_5119_){
_start:
{
uint8_t v_behavior_boxed_5120_; lean_object* v_res_5121_; 
v_behavior_boxed_5120_ = lean_unbox(v_behavior_5119_);
v_res_5121_ = l_Lean_Parser_indexed___redArg(v_map_5116_, v_c_5117_, v_s_5118_, v_behavior_boxed_5120_);
lean_dec(v_map_5116_);
return v_res_5121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed(lean_object* v_00_u03b1_5122_, lean_object* v_map_5123_, lean_object* v_c_5124_, lean_object* v_s_5125_, uint8_t v_behavior_5126_){
_start:
{
lean_object* v___x_5127_; 
v___x_5127_ = l_Lean_Parser_indexed___redArg(v_map_5123_, v_c_5124_, v_s_5125_, v_behavior_5126_);
return v___x_5127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_indexed___boxed(lean_object* v_00_u03b1_5128_, lean_object* v_map_5129_, lean_object* v_c_5130_, lean_object* v_s_5131_, lean_object* v_behavior_5132_){
_start:
{
uint8_t v_behavior_boxed_5133_; lean_object* v_res_5134_; 
v_behavior_boxed_5133_ = lean_unbox(v_behavior_5132_);
v_res_5134_ = l_Lean_Parser_indexed(v_00_u03b1_5128_, v_map_5129_, v_c_5130_, v_s_5131_, v_behavior_boxed_5133_);
lean_dec(v_map_5129_);
return v_res_5134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_(lean_object* v_x_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_){
_start:
{
lean_object* v___x_5138_; 
v___x_5138_ = l_Lean_Parser_whitespace(v___y_5136_, v___y_5137_);
return v___x_5138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed(lean_object* v_x_5139_, lean_object* v___y_5140_, lean_object* v___y_5141_){
_start:
{
lean_object* v_res_5142_; 
v_res_5142_ = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_(v_x_5139_, v___y_5140_, v___y_5141_);
lean_dec(v_x_5139_);
return v_res_5142_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5145_; lean_object* v___x_5146_; lean_object* v___x_5147_; 
v___f_5145_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_));
v___x_5146_ = lean_st_mk_ref(v___f_5145_);
v___x_5147_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5147_, 0, v___x_5146_);
return v___x_5147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2____boxed(lean_object* v_a_5148_){
_start:
{
lean_object* v_res_5149_; 
v_res_5149_ = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_();
return v_res_5149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(lean_object* v___x_5150_){
_start:
{
lean_object* v___x_5152_; lean_object* v___x_5153_; 
v___x_5152_ = lean_st_ref_get(v___x_5150_);
v___x_5153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5153_, 0, v___x_5152_);
return v___x_5153_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed(lean_object* v___x_5154_, lean_object* v___y_5155_){
_start:
{
lean_object* v_res_5156_; 
v_res_5156_ = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(v___x_5154_);
lean_dec(v___x_5154_);
return v_res_5156_;
}
}
static lean_object* _init_l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5157_; lean_object* v___f_5158_; 
v___x_5157_ = l_Lean_Parser_categoryParserFnRef;
v___f_5158_ = lean_alloc_closure((void*)(l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___lam__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed), 2, 1);
lean_closure_set(v___f_5158_, 0, v___x_5157_);
return v___f_5158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_5165_; lean_object* v___x_5166_; lean_object* v___x_5167_; lean_object* v___x_5168_; uint8_t v___x_5169_; lean_object* v___x_5170_; 
v___f_5165_ = lean_obj_once(&l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_, &l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2__once, _init_l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__0_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_);
v___x_5166_ = lean_box(0);
v___x_5167_ = lean_box(2);
v___x_5168_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_initFn___closed__2_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_));
v___x_5169_ = 0;
v___x_5170_ = l_Lean_registerEnvExtension___redArg(v___f_5165_, v___x_5166_, v___x_5167_, v___x_5168_, v___x_5169_, v___x_5169_);
return v___x_5170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2____boxed(lean_object* v_a_5171_){
_start:
{
lean_object* v_res_5172_; 
v_res_5172_ = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_();
return v_res_5172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn___lam__0(lean_object* v_a_5173_, lean_object* v___y_5174_, lean_object* v___y_5175_){
_start:
{
lean_object* v___x_5176_; 
v___x_5176_ = l_Lean_Parser_instInhabitedParserFn___lam__0(v___y_5174_, v___y_5175_);
return v___x_5176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn___lam__0___boxed(lean_object* v_a_5177_, lean_object* v___y_5178_, lean_object* v___y_5179_){
_start:
{
lean_object* v_res_5180_; 
v_res_5180_ = l_Lean_Parser_categoryParserFn___lam__0(v_a_5177_, v___y_5178_, v___y_5179_);
lean_dec_ref(v___y_5179_);
lean_dec_ref(v___y_5178_);
lean_dec(v_a_5177_);
return v_res_5180_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParserFn(lean_object* v_catName_5184_, lean_object* v_ctx_5185_, lean_object* v_s_5186_){
_start:
{
lean_object* v_toParserModuleContext_5187_; lean_object* v_env_5188_; lean_object* v___x_5189_; lean_object* v_asyncMode_5190_; lean_object* v___f_5191_; lean_object* v___x_5192_; uint8_t v___x_5193_; lean_object* v___x_21__overap_5194_; lean_object* v___x_5195_; 
v_toParserModuleContext_5187_ = lean_ctor_get(v_ctx_5185_, 1);
v_env_5188_ = lean_ctor_get(v_toParserModuleContext_5187_, 0);
v___x_5189_ = l_Lean_Parser_categoryParserFnExtension;
v_asyncMode_5190_ = lean_ctor_get(v___x_5189_, 2);
v___f_5191_ = ((lean_object*)(l_Lean_Parser_categoryParserFn___closed__1));
v___x_5192_ = lean_box(0);
v___x_5193_ = 0;
lean_inc_ref(v_env_5188_);
v___x_21__overap_5194_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___f_5191_, v___x_5189_, v_env_5188_, v_asyncMode_5190_, v___x_5192_, v___x_5193_);
v___x_5195_ = lean_apply_3(v___x_21__overap_5194_, v_catName_5184_, v_ctx_5185_, v_s_5186_);
return v___x_5195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParser___lam__0(lean_object* v_prec_5196_, lean_object* v_x_5197_){
_start:
{
lean_object* v_quotDepth_5198_; uint8_t v_suppressInsideQuot_5199_; lean_object* v_savedPos_x3f_5200_; lean_object* v_forbiddenTks_5201_; lean_object* v___x_5203_; uint8_t v_isShared_5204_; uint8_t v_isSharedCheck_5208_; 
v_quotDepth_5198_ = lean_ctor_get(v_x_5197_, 1);
v_suppressInsideQuot_5199_ = lean_ctor_get_uint8(v_x_5197_, sizeof(void*)*4);
v_savedPos_x3f_5200_ = lean_ctor_get(v_x_5197_, 2);
v_forbiddenTks_5201_ = lean_ctor_get(v_x_5197_, 3);
v_isSharedCheck_5208_ = !lean_is_exclusive(v_x_5197_);
if (v_isSharedCheck_5208_ == 0)
{
lean_object* v_unused_5209_; 
v_unused_5209_ = lean_ctor_get(v_x_5197_, 0);
lean_dec(v_unused_5209_);
v___x_5203_ = v_x_5197_;
v_isShared_5204_ = v_isSharedCheck_5208_;
goto v_resetjp_5202_;
}
else
{
lean_inc(v_forbiddenTks_5201_);
lean_inc(v_savedPos_x3f_5200_);
lean_inc(v_quotDepth_5198_);
lean_dec(v_x_5197_);
v___x_5203_ = lean_box(0);
v_isShared_5204_ = v_isSharedCheck_5208_;
goto v_resetjp_5202_;
}
v_resetjp_5202_:
{
lean_object* v___x_5206_; 
if (v_isShared_5204_ == 0)
{
lean_ctor_set(v___x_5203_, 0, v_prec_5196_);
v___x_5206_ = v___x_5203_;
goto v_reusejp_5205_;
}
else
{
lean_object* v_reuseFailAlloc_5207_; 
v_reuseFailAlloc_5207_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_5207_, 0, v_prec_5196_);
lean_ctor_set(v_reuseFailAlloc_5207_, 1, v_quotDepth_5198_);
lean_ctor_set(v_reuseFailAlloc_5207_, 2, v_savedPos_x3f_5200_);
lean_ctor_set(v_reuseFailAlloc_5207_, 3, v_forbiddenTks_5201_);
lean_ctor_set_uint8(v_reuseFailAlloc_5207_, sizeof(void*)*4, v_suppressInsideQuot_5199_);
v___x_5206_ = v_reuseFailAlloc_5207_;
goto v_reusejp_5205_;
}
v_reusejp_5205_:
{
return v___x_5206_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_categoryParser(lean_object* v_catName_5210_, lean_object* v_prec_5211_){
_start:
{
lean_object* v___f_5212_; lean_object* v___x_5213_; lean_object* v___x_5214_; lean_object* v___x_5215_; lean_object* v___x_5216_; lean_object* v___x_5217_; 
v___f_5212_ = lean_alloc_closure((void*)(l_Lean_Parser_categoryParser___lam__0), 2, 1);
lean_closure_set(v___f_5212_, 0, v_prec_5211_);
v___x_5213_ = ((lean_object*)(l_Lean_Parser_errorAtSavedPos___closed__0));
lean_inc(v_catName_5210_);
v___x_5214_ = lean_alloc_closure((void*)(l_Lean_Parser_categoryParserFn), 3, 1);
lean_closure_set(v___x_5214_, 0, v_catName_5210_);
v___x_5215_ = lean_alloc_closure((void*)(l_Lean_Parser_withCacheFn), 4, 2);
lean_closure_set(v___x_5215_, 0, v_catName_5210_);
lean_closure_set(v___x_5215_, 1, v___x_5214_);
v___x_5216_ = lean_alloc_closure((void*)(l_Lean_Parser_adaptCacheableContextFn), 4, 2);
lean_closure_set(v___x_5216_, 0, v___f_5212_);
lean_closure_set(v___x_5216_, 1, v___x_5215_);
v___x_5217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5217_, 0, v___x_5213_);
lean_ctor_set(v___x_5217_, 1, v___x_5216_);
return v___x_5217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_termParser(lean_object* v_prec_5221_){
_start:
{
lean_object* v___x_5222_; lean_object* v___x_5223_; 
v___x_5222_ = ((lean_object*)(l_Lean_Parser_termParser___closed__1));
v___x_5223_ = l_Lean_Parser_categoryParser(v___x_5222_, v_prec_5221_);
return v___x_5223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoImmediateColon___lam__0(lean_object* v_c_5225_, lean_object* v_s_5226_){
_start:
{
lean_object* v_stxStack_5227_; lean_object* v_pos_5228_; lean_object* v_prev_5229_; uint8_t v___x_5230_; 
v_stxStack_5227_ = lean_ctor_get(v_s_5226_, 0);
v_pos_5228_ = lean_ctor_get(v_s_5226_, 2);
v_prev_5229_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5227_);
v___x_5230_ = l_Lean_Parser_checkTailNoWs(v_prev_5229_);
lean_dec(v_prev_5229_);
if (v___x_5230_ == 0)
{
return v_s_5226_;
}
else
{
lean_object* v_toInputContext_5231_; uint8_t v___x_5232_; 
v_toInputContext_5231_ = lean_ctor_get(v_c_5225_, 0);
v___x_5232_ = l_Lean_Parser_InputContext_atEnd(v_toInputContext_5231_, v_pos_5228_);
if (v___x_5232_ == 0)
{
lean_object* v_inputString_5233_; uint32_t v_curr_5234_; uint32_t v___x_5235_; uint8_t v___x_5236_; 
v_inputString_5233_ = lean_ctor_get(v_toInputContext_5231_, 0);
v_curr_5234_ = lean_string_utf8_get_fast(v_inputString_5233_, v_pos_5228_);
v___x_5235_ = 58;
v___x_5236_ = lean_uint32_dec_eq(v_curr_5234_, v___x_5235_);
if (v___x_5236_ == 0)
{
return v_s_5226_;
}
else
{
lean_object* v___x_5237_; lean_object* v___x_5238_; lean_object* v___x_5239_; 
v___x_5237_ = ((lean_object*)(l_Lean_Parser_checkNoImmediateColon___lam__0___closed__0));
v___x_5238_ = lean_box(0);
v___x_5239_ = l_Lean_Parser_ParserState_mkUnexpectedError(v_s_5226_, v___x_5237_, v___x_5238_, v___x_5236_);
return v___x_5239_;
}
}
else
{
return v_s_5226_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_checkNoImmediateColon___lam__0___boxed(lean_object* v_c_5240_, lean_object* v_s_5241_){
_start:
{
lean_object* v_res_5242_; 
v_res_5242_ = l_Lean_Parser_checkNoImmediateColon___lam__0(v_c_5240_, v_s_5241_);
lean_dec_ref(v_c_5240_);
return v_res_5242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1(){
_start:
{
lean_object* v___x_5255_; lean_object* v___x_5256_; lean_object* v___x_5257_; 
v___x_5255_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__1));
v___x_5256_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___closed__2));
v___x_5257_ = l_Lean_addBuiltinDocString(v___x_5255_, v___x_5256_);
return v___x_5257_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1___boxed(lean_object* v_a_5258_){
_start:
{
lean_object* v_res_5259_; 
v_res_5259_ = l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1();
return v_res_5259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setExpectedFn(lean_object* v_expected_5260_, lean_object* v_p_5261_, lean_object* v_c_5262_, lean_object* v_s_5263_){
_start:
{
lean_object* v___x_5264_; lean_object* v_errorMsg_5265_; 
v___x_5264_ = lean_apply_2(v_p_5261_, v_c_5262_, v_s_5263_);
v_errorMsg_5265_ = lean_ctor_get(v___x_5264_, 4);
lean_inc(v_errorMsg_5265_);
if (lean_obj_tag(v_errorMsg_5265_) == 1)
{
lean_object* v_val_5266_; lean_object* v___x_5268_; uint8_t v_isShared_5269_; uint8_t v_isSharedCheck_5296_; 
v_val_5266_ = lean_ctor_get(v_errorMsg_5265_, 0);
v_isSharedCheck_5296_ = !lean_is_exclusive(v_errorMsg_5265_);
if (v_isSharedCheck_5296_ == 0)
{
v___x_5268_ = v_errorMsg_5265_;
v_isShared_5269_ = v_isSharedCheck_5296_;
goto v_resetjp_5267_;
}
else
{
lean_inc(v_val_5266_);
lean_dec(v_errorMsg_5265_);
v___x_5268_ = lean_box(0);
v_isShared_5269_ = v_isSharedCheck_5296_;
goto v_resetjp_5267_;
}
v_resetjp_5267_:
{
lean_object* v_stxStack_5270_; lean_object* v_lhsPrec_5271_; lean_object* v_pos_5272_; lean_object* v_cache_5273_; lean_object* v_recoveredErrors_5274_; lean_object* v___x_5276_; uint8_t v_isShared_5277_; uint8_t v_isSharedCheck_5294_; 
v_stxStack_5270_ = lean_ctor_get(v___x_5264_, 0);
v_lhsPrec_5271_ = lean_ctor_get(v___x_5264_, 1);
v_pos_5272_ = lean_ctor_get(v___x_5264_, 2);
v_cache_5273_ = lean_ctor_get(v___x_5264_, 3);
v_recoveredErrors_5274_ = lean_ctor_get(v___x_5264_, 5);
v_isSharedCheck_5294_ = !lean_is_exclusive(v___x_5264_);
if (v_isSharedCheck_5294_ == 0)
{
lean_object* v_unused_5295_; 
v_unused_5295_ = lean_ctor_get(v___x_5264_, 4);
lean_dec(v_unused_5295_);
v___x_5276_ = v___x_5264_;
v_isShared_5277_ = v_isSharedCheck_5294_;
goto v_resetjp_5275_;
}
else
{
lean_inc(v_recoveredErrors_5274_);
lean_inc(v_cache_5273_);
lean_inc(v_pos_5272_);
lean_inc(v_lhsPrec_5271_);
lean_inc(v_stxStack_5270_);
lean_dec(v___x_5264_);
v___x_5276_ = lean_box(0);
v_isShared_5277_ = v_isSharedCheck_5294_;
goto v_resetjp_5275_;
}
v_resetjp_5275_:
{
lean_object* v_unexpectedTk_5278_; lean_object* v_unexpected_5279_; lean_object* v___x_5281_; uint8_t v_isShared_5282_; uint8_t v_isSharedCheck_5292_; 
v_unexpectedTk_5278_ = lean_ctor_get(v_val_5266_, 0);
v_unexpected_5279_ = lean_ctor_get(v_val_5266_, 1);
v_isSharedCheck_5292_ = !lean_is_exclusive(v_val_5266_);
if (v_isSharedCheck_5292_ == 0)
{
lean_object* v_unused_5293_; 
v_unused_5293_ = lean_ctor_get(v_val_5266_, 2);
lean_dec(v_unused_5293_);
v___x_5281_ = v_val_5266_;
v_isShared_5282_ = v_isSharedCheck_5292_;
goto v_resetjp_5280_;
}
else
{
lean_inc(v_unexpected_5279_);
lean_inc(v_unexpectedTk_5278_);
lean_dec(v_val_5266_);
v___x_5281_ = lean_box(0);
v_isShared_5282_ = v_isSharedCheck_5292_;
goto v_resetjp_5280_;
}
v_resetjp_5280_:
{
lean_object* v___x_5284_; 
if (v_isShared_5282_ == 0)
{
lean_ctor_set(v___x_5281_, 2, v_expected_5260_);
v___x_5284_ = v___x_5281_;
goto v_reusejp_5283_;
}
else
{
lean_object* v_reuseFailAlloc_5291_; 
v_reuseFailAlloc_5291_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5291_, 0, v_unexpectedTk_5278_);
lean_ctor_set(v_reuseFailAlloc_5291_, 1, v_unexpected_5279_);
lean_ctor_set(v_reuseFailAlloc_5291_, 2, v_expected_5260_);
v___x_5284_ = v_reuseFailAlloc_5291_;
goto v_reusejp_5283_;
}
v_reusejp_5283_:
{
lean_object* v___x_5286_; 
if (v_isShared_5269_ == 0)
{
lean_ctor_set(v___x_5268_, 0, v___x_5284_);
v___x_5286_ = v___x_5268_;
goto v_reusejp_5285_;
}
else
{
lean_object* v_reuseFailAlloc_5290_; 
v_reuseFailAlloc_5290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5290_, 0, v___x_5284_);
v___x_5286_ = v_reuseFailAlloc_5290_;
goto v_reusejp_5285_;
}
v_reusejp_5285_:
{
lean_object* v___x_5288_; 
if (v_isShared_5277_ == 0)
{
lean_ctor_set(v___x_5276_, 4, v___x_5286_);
v___x_5288_ = v___x_5276_;
goto v_reusejp_5287_;
}
else
{
lean_object* v_reuseFailAlloc_5289_; 
v_reuseFailAlloc_5289_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_5289_, 0, v_stxStack_5270_);
lean_ctor_set(v_reuseFailAlloc_5289_, 1, v_lhsPrec_5271_);
lean_ctor_set(v_reuseFailAlloc_5289_, 2, v_pos_5272_);
lean_ctor_set(v_reuseFailAlloc_5289_, 3, v_cache_5273_);
lean_ctor_set(v_reuseFailAlloc_5289_, 4, v___x_5286_);
lean_ctor_set(v_reuseFailAlloc_5289_, 5, v_recoveredErrors_5274_);
v___x_5288_ = v_reuseFailAlloc_5289_;
goto v_reusejp_5287_;
}
v_reusejp_5287_:
{
return v___x_5288_;
}
}
}
}
}
}
}
else
{
lean_dec(v_errorMsg_5265_);
lean_dec(v_expected_5260_);
return v___x_5264_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_setExpected(lean_object* v_expected_5297_, lean_object* v_p_5298_){
_start:
{
lean_object* v_info_5299_; lean_object* v_fn_5300_; lean_object* v___x_5302_; uint8_t v_isShared_5303_; uint8_t v_isSharedCheck_5308_; 
v_info_5299_ = lean_ctor_get(v_p_5298_, 0);
v_fn_5300_ = lean_ctor_get(v_p_5298_, 1);
v_isSharedCheck_5308_ = !lean_is_exclusive(v_p_5298_);
if (v_isSharedCheck_5308_ == 0)
{
v___x_5302_ = v_p_5298_;
v_isShared_5303_ = v_isSharedCheck_5308_;
goto v_resetjp_5301_;
}
else
{
lean_inc(v_fn_5300_);
lean_inc(v_info_5299_);
lean_dec(v_p_5298_);
v___x_5302_ = lean_box(0);
v_isShared_5303_ = v_isSharedCheck_5308_;
goto v_resetjp_5301_;
}
v_resetjp_5301_:
{
lean_object* v___x_5304_; lean_object* v___x_5306_; 
v___x_5304_ = lean_alloc_closure((void*)(l_Lean_Parser_setExpectedFn), 4, 2);
lean_closure_set(v___x_5304_, 0, v_expected_5297_);
lean_closure_set(v___x_5304_, 1, v_fn_5300_);
if (v_isShared_5303_ == 0)
{
lean_ctor_set(v___x_5302_, 1, v___x_5304_);
v___x_5306_ = v___x_5302_;
goto v_reusejp_5305_;
}
else
{
lean_object* v_reuseFailAlloc_5307_; 
v_reuseFailAlloc_5307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5307_, 0, v_info_5299_);
lean_ctor_set(v_reuseFailAlloc_5307_, 1, v___x_5304_);
v___x_5306_ = v_reuseFailAlloc_5307_;
goto v_reusejp_5305_;
}
v_reusejp_5305_:
{
return v___x_5306_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_pushNone___lam__0(lean_object* v_x_5309_, lean_object* v_s_5310_){
_start:
{
lean_object* v___x_5311_; lean_object* v___x_5312_; 
v___x_5311_ = ((lean_object*)(l_Lean_Parser_withForbiddens___auto__1___closed__12));
v___x_5312_ = l_Lean_Parser_ParserState_pushSyntax(v_s_5310_, v___x_5311_);
return v___x_5312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_pushNone___lam__0___boxed(lean_object* v_x_5313_, lean_object* v_s_5314_){
_start:
{
lean_object* v_res_5315_; 
v_res_5315_ = l_Lean_Parser_pushNone___lam__0(v_x_5313_, v_s_5314_);
lean_dec_ref(v_x_5313_);
return v_res_5315_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__3(void){
_start:
{
lean_object* v___x_5325_; lean_object* v___x_5326_; 
v___x_5325_ = ((lean_object*)(l_Lean_Parser_antiquotNestedExpr___closed__2));
v___x_5326_ = l_Lean_Parser_symbolNoAntiquot(v___x_5325_);
return v___x_5326_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__4(void){
_start:
{
lean_object* v___x_5327_; lean_object* v___x_5328_; 
v___x_5327_ = lean_unsigned_to_nat(0u);
v___x_5328_ = l_Lean_Parser_termParser(v___x_5327_);
return v___x_5328_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__5(void){
_start:
{
lean_object* v___x_5329_; lean_object* v___x_5330_; 
v___x_5329_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__4, &l_Lean_Parser_antiquotNestedExpr___closed__4_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__4);
v___x_5330_ = l_Lean_Parser_decQuotDepth(v___x_5329_);
return v___x_5330_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__6(void){
_start:
{
lean_object* v___x_5331_; lean_object* v___x_5332_; 
v___x_5331_ = ((lean_object*)(l_Lean_Parser_dbgTraceStateFn___closed__6));
v___x_5332_ = l_Lean_Parser_symbolNoAntiquot(v___x_5331_);
return v___x_5332_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__7(void){
_start:
{
lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; 
v___x_5333_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__6, &l_Lean_Parser_antiquotNestedExpr___closed__6_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__6);
v___x_5334_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__5, &l_Lean_Parser_antiquotNestedExpr___closed__5_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__5);
v___x_5335_ = l_Lean_Parser_andthen(v___x_5334_, v___x_5333_);
return v___x_5335_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__8(void){
_start:
{
lean_object* v___x_5336_; lean_object* v___x_5337_; lean_object* v___x_5338_; 
v___x_5336_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__7, &l_Lean_Parser_antiquotNestedExpr___closed__7_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__7);
v___x_5337_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__3, &l_Lean_Parser_antiquotNestedExpr___closed__3_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__3);
v___x_5338_ = l_Lean_Parser_andthen(v___x_5337_, v___x_5336_);
return v___x_5338_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr___closed__9(void){
_start:
{
lean_object* v___x_5339_; lean_object* v___x_5340_; lean_object* v___x_5341_; 
v___x_5339_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__8, &l_Lean_Parser_antiquotNestedExpr___closed__8_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__8);
v___x_5340_ = ((lean_object*)(l_Lean_Parser_antiquotNestedExpr___closed__1));
v___x_5341_ = l_Lean_Parser_node(v___x_5340_, v___x_5339_);
return v___x_5341_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotNestedExpr(void){
_start:
{
lean_object* v___x_5342_; 
v___x_5342_ = lean_obj_once(&l_Lean_Parser_antiquotNestedExpr___closed__9, &l_Lean_Parser_antiquotNestedExpr___closed__9_once, _init_l_Lean_Parser_antiquotNestedExpr___closed__9);
return v___x_5342_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr___closed__1(void){
_start:
{
lean_object* v___x_5344_; lean_object* v___x_5345_; 
v___x_5344_ = ((lean_object*)(l_Lean_Parser_antiquotExpr___closed__0));
v___x_5345_ = l_Lean_Parser_symbolNoAntiquot(v___x_5344_);
return v___x_5345_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr___closed__2(void){
_start:
{
lean_object* v___x_5346_; lean_object* v___x_5347_; lean_object* v___x_5348_; 
v___x_5346_ = l_Lean_Parser_antiquotNestedExpr;
v___x_5347_ = lean_obj_once(&l_Lean_Parser_antiquotExpr___closed__1, &l_Lean_Parser_antiquotExpr___closed__1_once, _init_l_Lean_Parser_antiquotExpr___closed__1);
v___x_5348_ = l_Lean_Parser_orelse(v___x_5347_, v___x_5346_);
return v___x_5348_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr___closed__3(void){
_start:
{
lean_object* v___x_5349_; lean_object* v___x_5350_; lean_object* v___x_5351_; 
v___x_5349_ = lean_obj_once(&l_Lean_Parser_antiquotExpr___closed__2, &l_Lean_Parser_antiquotExpr___closed__2_once, _init_l_Lean_Parser_antiquotExpr___closed__2);
v___x_5350_ = l_Lean_Parser_identNoAntiquot;
v___x_5351_ = l_Lean_Parser_orelse(v___x_5350_, v___x_5349_);
return v___x_5351_;
}
}
static lean_object* _init_l_Lean_Parser_antiquotExpr(void){
_start:
{
lean_object* v___x_5352_; 
v___x_5352_ = lean_obj_once(&l_Lean_Parser_antiquotExpr___closed__3, &l_Lean_Parser_antiquotExpr___closed__3_once, _init_l_Lean_Parser_antiquotExpr___closed__3);
return v___x_5352_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__1(void){
_start:
{
lean_object* v___x_5354_; lean_object* v___x_5355_; 
v___x_5354_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__0));
v___x_5355_ = l_Lean_Parser_checkNoWsBefore(v___x_5354_);
return v___x_5355_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__3(void){
_start:
{
lean_object* v___x_5357_; lean_object* v___x_5358_; 
v___x_5357_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__2));
v___x_5358_ = l_Lean_Parser_symbolNoAntiquot(v___x_5357_);
return v___x_5358_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__5(void){
_start:
{
lean_object* v___x_5360_; lean_object* v___x_5361_; 
v___x_5360_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__4));
v___x_5361_ = l_Lean_Parser_symbolNoAntiquot(v___x_5360_);
return v___x_5361_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__6(void){
_start:
{
lean_object* v___x_5362_; lean_object* v___x_5363_; lean_object* v___x_5364_; 
v___x_5362_ = l_Lean_Parser_antiquotExpr;
v___x_5363_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__1, &l_Lean_Parser_tokenAntiquotFn___closed__1_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__1);
v___x_5364_ = l_Lean_Parser_andthen(v___x_5363_, v___x_5362_);
return v___x_5364_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__7(void){
_start:
{
lean_object* v___x_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; 
v___x_5365_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__6, &l_Lean_Parser_tokenAntiquotFn___closed__6_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__6);
v___x_5366_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__5, &l_Lean_Parser_tokenAntiquotFn___closed__5_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__5);
v___x_5367_ = l_Lean_Parser_andthen(v___x_5366_, v___x_5365_);
return v___x_5367_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__8(void){
_start:
{
lean_object* v___x_5368_; lean_object* v___x_5369_; lean_object* v___x_5370_; 
v___x_5368_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__7, &l_Lean_Parser_tokenAntiquotFn___closed__7_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__7);
v___x_5369_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__3, &l_Lean_Parser_tokenAntiquotFn___closed__3_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__3);
v___x_5370_ = l_Lean_Parser_andthen(v___x_5369_, v___x_5368_);
return v___x_5370_;
}
}
static lean_object* _init_l_Lean_Parser_tokenAntiquotFn___closed__9(void){
_start:
{
lean_object* v___x_5371_; lean_object* v___x_5372_; lean_object* v___x_5373_; 
v___x_5371_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__8, &l_Lean_Parser_tokenAntiquotFn___closed__8_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__8);
v___x_5372_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__1, &l_Lean_Parser_tokenAntiquotFn___closed__1_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__1);
v___x_5373_ = l_Lean_Parser_andthen(v___x_5372_, v___x_5371_);
return v___x_5373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenAntiquotFn(lean_object* v_c_5377_, lean_object* v_s_5378_){
_start:
{
lean_object* v_pos_5379_; lean_object* v_errorMsg_5380_; lean_object* v___x_5381_; uint8_t v___x_5382_; 
v_pos_5379_ = lean_ctor_get(v_s_5378_, 2);
v_errorMsg_5380_ = lean_ctor_get(v_s_5378_, 4);
v___x_5381_ = lean_box(0);
v___x_5382_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5380_, v___x_5381_);
if (v___x_5382_ == 0)
{
lean_dec_ref(v_c_5377_);
return v_s_5378_;
}
else
{
lean_object* v___x_5383_; lean_object* v_fn_5384_; lean_object* v_iniSz_5385_; lean_object* v_s_5386_; lean_object* v_errorMsg_5387_; uint8_t v___x_5388_; 
lean_inc(v_pos_5379_);
v___x_5383_ = lean_obj_once(&l_Lean_Parser_tokenAntiquotFn___closed__9, &l_Lean_Parser_tokenAntiquotFn___closed__9_once, _init_l_Lean_Parser_tokenAntiquotFn___closed__9);
v_fn_5384_ = lean_ctor_get(v___x_5383_, 1);
v_iniSz_5385_ = l_Lean_Parser_ParserState_stackSize(v_s_5378_);
lean_inc_ref(v_fn_5384_);
v_s_5386_ = lean_apply_2(v_fn_5384_, v_c_5377_, v_s_5378_);
v_errorMsg_5387_ = lean_ctor_get(v_s_5386_, 4);
lean_inc(v_errorMsg_5387_);
v___x_5388_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5387_, v___x_5381_);
lean_dec(v_errorMsg_5387_);
if (v___x_5388_ == 0)
{
lean_object* v___x_5389_; 
v___x_5389_ = l_Lean_Parser_ParserState_restore(v_s_5386_, v_iniSz_5385_, v_pos_5379_);
lean_dec(v_iniSz_5385_);
return v___x_5389_;
}
else
{
lean_object* v___x_5390_; lean_object* v___x_5391_; lean_object* v___x_5392_; lean_object* v___x_5393_; 
lean_dec(v_pos_5379_);
v___x_5390_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__11));
v___x_5391_ = lean_unsigned_to_nat(1u);
v___x_5392_ = lean_nat_sub(v_iniSz_5385_, v___x_5391_);
lean_dec(v_iniSz_5385_);
v___x_5393_ = l_Lean_Parser_ParserState_mkNode(v_s_5386_, v___x_5390_, v___x_5392_);
lean_dec(v___x_5392_);
return v___x_5393_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenWithAntiquot___lam__0(lean_object* v_fn_5394_, lean_object* v___y_5395_, lean_object* v___y_5396_){
_start:
{
lean_object* v_toInputContext_5397_; lean_object* v_s_5398_; lean_object* v_pos_5399_; lean_object* v_inputString_5400_; uint32_t v___x_5401_; uint32_t v___x_5402_; uint8_t v___x_5403_; 
v_toInputContext_5397_ = lean_ctor_get(v___y_5395_, 0);
lean_inc_ref(v___y_5395_);
v_s_5398_ = lean_apply_2(v_fn_5394_, v___y_5395_, v___y_5396_);
v_pos_5399_ = lean_ctor_get(v_s_5398_, 2);
lean_inc(v_pos_5399_);
v_inputString_5400_ = lean_ctor_get(v_toInputContext_5397_, 0);
v___x_5401_ = lean_string_utf8_get(v_inputString_5400_, v_pos_5399_);
lean_dec(v_pos_5399_);
v___x_5402_ = 37;
v___x_5403_ = lean_uint32_dec_eq(v___x_5401_, v___x_5402_);
if (v___x_5403_ == 0)
{
lean_dec_ref(v___y_5395_);
return v_s_5398_;
}
else
{
lean_object* v___x_5404_; 
v___x_5404_ = l_Lean_Parser_tokenAntiquotFn(v___y_5395_, v_s_5398_);
return v___x_5404_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_tokenWithAntiquot(lean_object* v_p_5405_){
_start:
{
lean_object* v_info_5406_; lean_object* v_fn_5407_; lean_object* v___x_5409_; uint8_t v_isShared_5410_; uint8_t v_isSharedCheck_5415_; 
v_info_5406_ = lean_ctor_get(v_p_5405_, 0);
v_fn_5407_ = lean_ctor_get(v_p_5405_, 1);
v_isSharedCheck_5415_ = !lean_is_exclusive(v_p_5405_);
if (v_isSharedCheck_5415_ == 0)
{
v___x_5409_ = v_p_5405_;
v_isShared_5410_ = v_isSharedCheck_5415_;
goto v_resetjp_5408_;
}
else
{
lean_inc(v_fn_5407_);
lean_inc(v_info_5406_);
lean_dec(v_p_5405_);
v___x_5409_ = lean_box(0);
v_isShared_5410_ = v_isSharedCheck_5415_;
goto v_resetjp_5408_;
}
v_resetjp_5408_:
{
lean_object* v___f_5411_; lean_object* v___x_5413_; 
v___f_5411_ = lean_alloc_closure((void*)(l_Lean_Parser_tokenWithAntiquot___lam__0), 3, 1);
lean_closure_set(v___f_5411_, 0, v_fn_5407_);
if (v_isShared_5410_ == 0)
{
lean_ctor_set(v___x_5409_, 1, v___f_5411_);
v___x_5413_ = v___x_5409_;
goto v_reusejp_5412_;
}
else
{
lean_object* v_reuseFailAlloc_5414_; 
v_reuseFailAlloc_5414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5414_, 0, v_info_5406_);
lean_ctor_set(v_reuseFailAlloc_5414_, 1, v___f_5411_);
v___x_5413_ = v_reuseFailAlloc_5414_;
goto v_reusejp_5412_;
}
v_reusejp_5412_:
{
return v___x_5413_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_symbol(lean_object* v_sym_5416_){
_start:
{
lean_object* v___x_5417_; lean_object* v___x_5418_; 
v___x_5417_ = l_Lean_Parser_symbolNoAntiquot(v_sym_5416_);
v___x_5418_ = l_Lean_Parser_tokenWithAntiquot(v___x_5417_);
return v___x_5418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbol(lean_object* v_sym_5421_, uint8_t v_includeIdent_5422_){
_start:
{
lean_object* v___x_5423_; lean_object* v___x_5424_; 
v___x_5423_ = l_Lean_Parser_nonReservedSymbolNoAntiquot(v_sym_5421_, v_includeIdent_5422_);
v___x_5424_ = l_Lean_Parser_tokenWithAntiquot(v___x_5423_);
return v___x_5424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nonReservedSymbol___boxed(lean_object* v_sym_5425_, lean_object* v_includeIdent_5426_){
_start:
{
uint8_t v_includeIdent_boxed_5427_; lean_object* v_res_5428_; 
v_includeIdent_boxed_5427_ = lean_unbox(v_includeIdent_5426_);
v_res_5428_ = l_Lean_Parser_nonReservedSymbol(v_sym_5425_, v_includeIdent_boxed_5427_);
return v_res_5428_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol___redArg(lean_object* v_sym_5429_, lean_object* v_asciiSym_5430_){
_start:
{
lean_object* v___x_5431_; lean_object* v___x_5432_; 
v___x_5431_ = l_Lean_Parser_unicodeSymbolNoAntiquot___redArg(v_sym_5429_, v_asciiSym_5430_);
v___x_5432_ = l_Lean_Parser_tokenWithAntiquot(v___x_5431_);
return v___x_5432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol(lean_object* v_sym_5433_, lean_object* v_asciiSym_5434_, uint8_t v_preserveForPP_5435_){
_start:
{
lean_object* v___x_5436_; 
v___x_5436_ = l_Lean_Parser_unicodeSymbol___redArg(v_sym_5433_, v_asciiSym_5434_);
return v___x_5436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_unicodeSymbol___boxed(lean_object* v_sym_5437_, lean_object* v_asciiSym_5438_, lean_object* v_preserveForPP_5439_){
_start:
{
uint8_t v_preserveForPP_boxed_5440_; lean_object* v_res_5441_; 
v_preserveForPP_boxed_5440_ = lean_unbox(v_preserveForPP_5439_);
v_res_5441_ = l_Lean_Parser_unicodeSymbol(v_sym_5437_, v_asciiSym_5438_, v_preserveForPP_boxed_5440_);
return v_res_5441_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__0(void){
_start:
{
lean_object* v___x_5442_; lean_object* v___x_5443_; 
v___x_5442_ = ((lean_object*)(l_Lean_Parser_tokenAntiquotFn___closed__4));
v___x_5443_ = l_Lean_Parser_symbol(v___x_5442_);
return v___x_5443_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__1(void){
_start:
{
lean_object* v___x_5444_; lean_object* v___x_5445_; lean_object* v___x_5446_; 
v___x_5444_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__0, &l_Lean_Parser_mkAntiquot___closed__0_once, _init_l_Lean_Parser_mkAntiquot___closed__0);
v___x_5445_ = lean_box(0);
v___x_5446_ = l_Lean_Parser_setExpected(v___x_5445_, v___x_5444_);
return v___x_5446_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__2(void){
_start:
{
lean_object* v___x_5447_; lean_object* v___x_5448_; 
v___x_5447_ = ((lean_object*)(l_Lean_Parser_chFn___closed__1));
v___x_5448_ = l_Lean_Parser_checkNoWsBefore(v___x_5447_);
return v___x_5448_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__3(void){
_start:
{
lean_object* v___x_5449_; lean_object* v___x_5450_; lean_object* v___x_5451_; 
v___x_5449_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__0, &l_Lean_Parser_mkAntiquot___closed__0_once, _init_l_Lean_Parser_mkAntiquot___closed__0);
v___x_5450_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__2, &l_Lean_Parser_mkAntiquot___closed__2_once, _init_l_Lean_Parser_mkAntiquot___closed__2);
v___x_5451_ = l_Lean_Parser_andthen(v___x_5450_, v___x_5449_);
return v___x_5451_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__4(void){
_start:
{
lean_object* v___x_5452_; lean_object* v___x_5453_; 
v___x_5452_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__3, &l_Lean_Parser_mkAntiquot___closed__3_once, _init_l_Lean_Parser_mkAntiquot___closed__3);
v___x_5453_ = l_Lean_Parser_manyNoAntiquot(v___x_5452_);
return v___x_5453_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__6(void){
_start:
{
lean_object* v___x_5455_; lean_object* v___x_5456_; 
v___x_5455_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__5));
v___x_5456_ = l_Lean_Parser_checkNoWsBefore(v___x_5455_);
return v___x_5456_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__13(void){
_start:
{
lean_object* v___x_5465_; lean_object* v___x_5466_; 
v___x_5465_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__12));
v___x_5466_ = l_Lean_Parser_symbol(v___x_5465_);
return v___x_5466_;
}
}
static lean_object* _init_l_Lean_Parser_mkAntiquot___closed__14(void){
_start:
{
lean_object* v___x_5467_; lean_object* v___x_5468_; lean_object* v___x_5469_; 
v___x_5467_ = ((lean_object*)(l_Lean_Parser_pushNone));
v___x_5468_ = ((lean_object*)(l_Lean_Parser_checkNoImmediateColon));
v___x_5469_ = l_Lean_Parser_andthen(v___x_5468_, v___x_5467_);
return v___x_5469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquot(lean_object* v_name_5473_, lean_object* v_kind_5474_, uint8_t v_anonymous_5475_, uint8_t v_isPseudoKind_5476_){
_start:
{
lean_object* v___y_5478_; lean_object* v___y_5479_; lean_object* v___y_5492_; 
if (v_isPseudoKind_5476_ == 0)
{
lean_object* v___x_5510_; 
v___x_5510_ = lean_box(0);
v___y_5492_ = v___x_5510_;
goto v___jp_5491_;
}
else
{
lean_object* v___x_5511_; 
v___x_5511_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__16));
v___y_5492_ = v___x_5511_;
goto v___jp_5491_;
}
v___jp_5477_:
{
lean_object* v___x_5480_; lean_object* v___x_5481_; lean_object* v___x_5482_; lean_object* v___x_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; lean_object* v___x_5486_; lean_object* v___x_5487_; lean_object* v___x_5488_; lean_object* v___x_5489_; lean_object* v___x_5490_; 
v___x_5480_ = l_Lean_Parser_maxPrec;
v___x_5481_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__1, &l_Lean_Parser_mkAntiquot___closed__1_once, _init_l_Lean_Parser_mkAntiquot___closed__1);
v___x_5482_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__4, &l_Lean_Parser_mkAntiquot___closed__4_once, _init_l_Lean_Parser_mkAntiquot___closed__4);
v___x_5483_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__6, &l_Lean_Parser_mkAntiquot___closed__6_once, _init_l_Lean_Parser_mkAntiquot___closed__6);
v___x_5484_ = l_Lean_Parser_antiquotExpr;
v___x_5485_ = l_Lean_Parser_andthen(v___x_5484_, v___y_5479_);
v___x_5486_ = l_Lean_Parser_andthen(v___x_5483_, v___x_5485_);
v___x_5487_ = l_Lean_Parser_andthen(v___x_5482_, v___x_5486_);
v___x_5488_ = l_Lean_Parser_andthen(v___x_5481_, v___x_5487_);
v___x_5489_ = l_Lean_Parser_atomic(v___x_5488_);
v___x_5490_ = l_Lean_Parser_leadingNode(v___y_5478_, v___x_5480_, v___x_5489_);
return v___x_5490_;
}
v___jp_5491_:
{
lean_object* v___x_5493_; lean_object* v___x_5494_; lean_object* v_kind_5495_; lean_object* v___x_5496_; lean_object* v___x_5497_; lean_object* v___x_5498_; lean_object* v___x_5499_; lean_object* v___x_5500_; lean_object* v___x_5501_; lean_object* v___x_5502_; uint8_t v___x_5503_; lean_object* v___x_5504_; lean_object* v___x_5505_; lean_object* v___x_5506_; lean_object* v_nameP_5507_; 
lean_inc(v___y_5492_);
v___x_5493_ = l_Lean_Name_append(v_kind_5474_, v___y_5492_);
v___x_5494_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__8));
v_kind_5495_ = l_Lean_Name_append(v___x_5493_, v___x_5494_);
v___x_5496_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__10));
v___x_5497_ = ((lean_object*)(l_Lean_Parser_mkAntiquot___closed__11));
v___x_5498_ = lean_string_append(v___x_5497_, v_name_5473_);
v___x_5499_ = ((lean_object*)(l_Lean_Parser_chFn___closed__0));
v___x_5500_ = lean_string_append(v___x_5498_, v___x_5499_);
v___x_5501_ = l_Lean_Parser_checkNoWsBefore(v___x_5500_);
v___x_5502_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__13, &l_Lean_Parser_mkAntiquot___closed__13_once, _init_l_Lean_Parser_mkAntiquot___closed__13);
v___x_5503_ = 0;
v___x_5504_ = l_Lean_Parser_nonReservedSymbol(v_name_5473_, v___x_5503_);
v___x_5505_ = l_Lean_Parser_andthen(v___x_5502_, v___x_5504_);
v___x_5506_ = l_Lean_Parser_andthen(v___x_5501_, v___x_5505_);
v_nameP_5507_ = l_Lean_Parser_node(v___x_5496_, v___x_5506_);
if (v_anonymous_5475_ == 0)
{
v___y_5478_ = v_kind_5495_;
v___y_5479_ = v_nameP_5507_;
goto v___jp_5477_;
}
else
{
lean_object* v___x_5508_; lean_object* v___x_5509_; 
v___x_5508_ = lean_obj_once(&l_Lean_Parser_mkAntiquot___closed__14, &l_Lean_Parser_mkAntiquot___closed__14_once, _init_l_Lean_Parser_mkAntiquot___closed__14);
v___x_5509_ = l_Lean_Parser_orelse(v_nameP_5507_, v___x_5508_);
v___y_5478_ = v_kind_5495_;
v___y_5479_ = v___x_5509_;
goto v___jp_5477_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_mkAntiquot___boxed(lean_object* v_name_5512_, lean_object* v_kind_5513_, lean_object* v_anonymous_5514_, lean_object* v_isPseudoKind_5515_){
_start:
{
uint8_t v_anonymous_boxed_5516_; uint8_t v_isPseudoKind_boxed_5517_; lean_object* v_res_5518_; 
v_anonymous_boxed_5516_ = lean_unbox(v_anonymous_5514_);
v_isPseudoKind_boxed_5517_ = lean_unbox(v_isPseudoKind_5515_);
v_res_5518_ = l_Lean_Parser_mkAntiquot(v_name_5512_, v_kind_5513_, v_anonymous_boxed_5516_, v_isPseudoKind_boxed_5517_);
return v_res_5518_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1(){
_start:
{
lean_object* v___x_5526_; lean_object* v___x_5527_; lean_object* v___x_5528_; 
v___x_5526_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__1));
v___x_5527_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___closed__2));
v___x_5528_ = l_Lean_addBuiltinDocString(v___x_5526_, v___x_5527_);
return v___x_5528_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1___boxed(lean_object* v_a_5529_){
_start:
{
lean_object* v_res_5530_; 
v_res_5530_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1();
return v_res_5530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotFn(lean_object* v_antiquotP_5531_, lean_object* v_p_5532_, uint8_t v_antiquotBehavior_5533_, lean_object* v_c_5534_, lean_object* v_s_5535_){
_start:
{
lean_object* v_toInputContext_5536_; lean_object* v_pos_5537_; lean_object* v_inputString_5538_; uint32_t v___x_5539_; uint32_t v___x_5540_; uint8_t v___x_5541_; 
v_toInputContext_5536_ = lean_ctor_get(v_c_5534_, 0);
v_pos_5537_ = lean_ctor_get(v_s_5535_, 2);
v_inputString_5538_ = lean_ctor_get(v_toInputContext_5536_, 0);
v___x_5539_ = lean_string_utf8_get(v_inputString_5538_, v_pos_5537_);
v___x_5540_ = 36;
v___x_5541_ = lean_uint32_dec_eq(v___x_5539_, v___x_5540_);
if (v___x_5541_ == 0)
{
lean_object* v___x_5542_; 
lean_dec_ref(v_antiquotP_5531_);
v___x_5542_ = lean_apply_2(v_p_5532_, v_c_5534_, v_s_5535_);
return v___x_5542_;
}
else
{
lean_object* v___x_5543_; 
v___x_5543_ = l_Lean_Parser_orelseFnCore(v_antiquotP_5531_, v_p_5532_, v_antiquotBehavior_5533_, v_c_5534_, v_s_5535_);
return v___x_5543_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotFn___boxed(lean_object* v_antiquotP_5544_, lean_object* v_p_5545_, lean_object* v_antiquotBehavior_5546_, lean_object* v_c_5547_, lean_object* v_s_5548_){
_start:
{
uint8_t v_antiquotBehavior_boxed_5549_; lean_object* v_res_5550_; 
v_antiquotBehavior_boxed_5549_ = lean_unbox(v_antiquotBehavior_5546_);
v_res_5550_ = l_Lean_Parser_withAntiquotFn(v_antiquotP_5544_, v_p_5545_, v_antiquotBehavior_boxed_5549_, v_c_5547_, v_s_5548_);
return v_res_5550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquot(lean_object* v_antiquotP_5551_, lean_object* v_p_5552_){
_start:
{
lean_object* v_info_5553_; lean_object* v_fn_5554_; lean_object* v_info_5555_; lean_object* v_fn_5556_; lean_object* v___x_5558_; uint8_t v_isShared_5559_; uint8_t v_isSharedCheck_5567_; 
v_info_5553_ = lean_ctor_get(v_antiquotP_5551_, 0);
lean_inc_ref(v_info_5553_);
v_fn_5554_ = lean_ctor_get(v_antiquotP_5551_, 1);
lean_inc_ref(v_fn_5554_);
lean_dec_ref(v_antiquotP_5551_);
v_info_5555_ = lean_ctor_get(v_p_5552_, 0);
v_fn_5556_ = lean_ctor_get(v_p_5552_, 1);
v_isSharedCheck_5567_ = !lean_is_exclusive(v_p_5552_);
if (v_isSharedCheck_5567_ == 0)
{
v___x_5558_ = v_p_5552_;
v_isShared_5559_ = v_isSharedCheck_5567_;
goto v_resetjp_5557_;
}
else
{
lean_inc(v_fn_5556_);
lean_inc(v_info_5555_);
lean_dec(v_p_5552_);
v___x_5558_ = lean_box(0);
v_isShared_5559_ = v_isSharedCheck_5567_;
goto v_resetjp_5557_;
}
v_resetjp_5557_:
{
lean_object* v___x_5560_; uint8_t v___x_5561_; lean_object* v___x_5562_; lean_object* v___x_5563_; lean_object* v___x_5565_; 
v___x_5560_ = l_Lean_Parser_orelseInfo(v_info_5553_, v_info_5555_);
v___x_5561_ = 1;
v___x_5562_ = lean_box(v___x_5561_);
v___x_5563_ = lean_alloc_closure((void*)(l_Lean_Parser_withAntiquotFn___boxed), 5, 3);
lean_closure_set(v___x_5563_, 0, v_fn_5554_);
lean_closure_set(v___x_5563_, 1, v_fn_5556_);
lean_closure_set(v___x_5563_, 2, v___x_5562_);
if (v_isShared_5559_ == 0)
{
lean_ctor_set(v___x_5558_, 1, v___x_5563_);
lean_ctor_set(v___x_5558_, 0, v___x_5560_);
v___x_5565_ = v___x_5558_;
goto v_reusejp_5564_;
}
else
{
lean_object* v_reuseFailAlloc_5566_; 
v_reuseFailAlloc_5566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5566_, 0, v___x_5560_);
lean_ctor_set(v_reuseFailAlloc_5566_, 1, v___x_5563_);
v___x_5565_ = v_reuseFailAlloc_5566_;
goto v_reusejp_5564_;
}
v_reusejp_5564_:
{
return v___x_5565_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1(){
_start:
{
lean_object* v___x_5575_; lean_object* v___x_5576_; lean_object* v___x_5577_; 
v___x_5575_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__1));
v___x_5576_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___closed__2));
v___x_5577_ = l_Lean_addBuiltinDocString(v___x_5575_, v___x_5576_);
return v___x_5577_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1___boxed(lean_object* v_a_5578_){
_start:
{
lean_object* v_res_5579_; 
v_res_5579_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1();
return v_res_5579_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotAcceptLhs(lean_object* v_antiquotP_5580_, lean_object* v_p_5581_){
_start:
{
lean_object* v_info_5582_; lean_object* v_fn_5583_; lean_object* v_info_5584_; lean_object* v_fn_5585_; lean_object* v___x_5587_; uint8_t v_isShared_5588_; uint8_t v_isSharedCheck_5596_; 
v_info_5582_ = lean_ctor_get(v_antiquotP_5580_, 0);
lean_inc_ref(v_info_5582_);
v_fn_5583_ = lean_ctor_get(v_antiquotP_5580_, 1);
lean_inc_ref(v_fn_5583_);
lean_dec_ref(v_antiquotP_5580_);
v_info_5584_ = lean_ctor_get(v_p_5581_, 0);
v_fn_5585_ = lean_ctor_get(v_p_5581_, 1);
v_isSharedCheck_5596_ = !lean_is_exclusive(v_p_5581_);
if (v_isSharedCheck_5596_ == 0)
{
v___x_5587_ = v_p_5581_;
v_isShared_5588_ = v_isSharedCheck_5596_;
goto v_resetjp_5586_;
}
else
{
lean_inc(v_fn_5585_);
lean_inc(v_info_5584_);
lean_dec(v_p_5581_);
v___x_5587_ = lean_box(0);
v_isShared_5588_ = v_isSharedCheck_5596_;
goto v_resetjp_5586_;
}
v_resetjp_5586_:
{
lean_object* v___x_5589_; uint8_t v___x_5590_; lean_object* v___x_5591_; lean_object* v___x_5592_; lean_object* v___x_5594_; 
v___x_5589_ = l_Lean_Parser_orelseInfo(v_info_5582_, v_info_5584_);
v___x_5590_ = 0;
v___x_5591_ = lean_box(v___x_5590_);
v___x_5592_ = lean_alloc_closure((void*)(l_Lean_Parser_withAntiquotFn___boxed), 5, 3);
lean_closure_set(v___x_5592_, 0, v_fn_5583_);
lean_closure_set(v___x_5592_, 1, v_fn_5585_);
lean_closure_set(v___x_5592_, 2, v___x_5591_);
if (v_isShared_5588_ == 0)
{
lean_ctor_set(v___x_5587_, 1, v___x_5592_);
lean_ctor_set(v___x_5587_, 0, v___x_5589_);
v___x_5594_ = v___x_5587_;
goto v_reusejp_5593_;
}
else
{
lean_object* v_reuseFailAlloc_5595_; 
v_reuseFailAlloc_5595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5595_, 0, v___x_5589_);
lean_ctor_set(v_reuseFailAlloc_5595_, 1, v___x_5592_);
v___x_5594_ = v_reuseFailAlloc_5595_;
goto v_reusejp_5593_;
}
v_reusejp_5593_:
{
return v___x_5594_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1(){
_start:
{
lean_object* v___x_5604_; lean_object* v___x_5605_; lean_object* v___x_5606_; 
v___x_5604_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__1));
v___x_5605_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___closed__2));
v___x_5606_ = l_Lean_addBuiltinDocString(v___x_5604_, v___x_5605_);
return v___x_5606_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1___boxed(lean_object* v_a_5607_){
_start:
{
lean_object* v_res_5608_; 
v_res_5608_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1();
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
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1(){
_start:
{
lean_object* v___x_5655_; lean_object* v___x_5656_; lean_object* v___x_5657_; 
v___x_5655_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__1));
v___x_5656_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___closed__2));
v___x_5657_ = l_Lean_addBuiltinDocString(v___x_5655_, v___x_5656_);
return v___x_5657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1___boxed(lean_object* v_a_5658_){
_start:
{
lean_object* v_res_5659_; 
v_res_5659_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1();
return v_res_5659_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn(lean_object* v_kind_5663_, lean_object* v_suffix_5664_, lean_object* v_c_5665_, lean_object* v_s_5666_){
_start:
{
lean_object* v_pos_5667_; lean_object* v_iniSz_5668_; lean_object* v_s_5669_; lean_object* v_stxStack_5670_; lean_object* v_errorMsg_5671_; lean_object* v___x_5672_; uint8_t v___x_5673_; 
v_pos_5667_ = lean_ctor_get(v_s_5666_, 2);
lean_inc(v_pos_5667_);
v_iniSz_5668_ = l_Lean_Parser_ParserState_stackSize(v_s_5666_);
v_s_5669_ = lean_apply_2(v_suffix_5664_, v_c_5665_, v_s_5666_);
v_stxStack_5670_ = lean_ctor_get(v_s_5669_, 0);
lean_inc_ref(v_stxStack_5670_);
v_errorMsg_5671_ = lean_ctor_get(v_s_5669_, 4);
lean_inc(v_errorMsg_5671_);
v___x_5672_ = lean_box(0);
v___x_5673_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5671_, v___x_5672_);
lean_dec(v_errorMsg_5671_);
if (v___x_5673_ == 0)
{
lean_object* v___x_5674_; 
lean_dec_ref(v_stxStack_5670_);
lean_dec(v_kind_5663_);
v___x_5674_ = l_Lean_Parser_ParserState_restore(v_s_5669_, v_iniSz_5668_, v_pos_5667_);
lean_dec(v_iniSz_5668_);
return v___x_5674_;
}
else
{
lean_object* v___x_5675_; lean_object* v___x_5676_; lean_object* v___x_5677_; lean_object* v___x_5678_; lean_object* v___x_5679_; lean_object* v___x_5680_; 
lean_dec(v_iniSz_5668_);
lean_dec(v_pos_5667_);
v___x_5675_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn___closed__1));
v___x_5676_ = l_Lean_Name_append(v_kind_5663_, v___x_5675_);
v___x_5677_ = l_Lean_Parser_SyntaxStack_size(v_stxStack_5670_);
lean_dec_ref(v_stxStack_5670_);
v___x_5678_ = lean_unsigned_to_nat(2u);
v___x_5679_ = lean_nat_sub(v___x_5677_, v___x_5678_);
lean_dec(v___x_5677_);
v___x_5680_ = l_Lean_Parser_ParserState_mkNode(v_s_5669_, v___x_5676_, v___x_5679_);
lean_dec(v___x_5679_);
return v___x_5680_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSuffixSplice___lam__0(lean_object* v_fn_5681_, lean_object* v_kind_5682_, lean_object* v_fn_5683_, lean_object* v_c_5684_, lean_object* v_s_5685_){
_start:
{
lean_object* v_s_5686_; lean_object* v_stxStack_5687_; lean_object* v_errorMsg_5688_; lean_object* v___x_5689_; uint8_t v___x_5690_; 
lean_inc_ref(v_c_5684_);
v_s_5686_ = lean_apply_2(v_fn_5681_, v_c_5684_, v_s_5685_);
v_stxStack_5687_ = lean_ctor_get(v_s_5686_, 0);
lean_inc_ref(v_stxStack_5687_);
v_errorMsg_5688_ = lean_ctor_get(v_s_5686_, 4);
lean_inc(v_errorMsg_5688_);
v___x_5689_ = lean_box(0);
v___x_5690_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5688_, v___x_5689_);
lean_dec(v_errorMsg_5688_);
if (v___x_5690_ == 0)
{
lean_dec_ref(v_stxStack_5687_);
lean_dec_ref(v_c_5684_);
lean_dec_ref(v_fn_5683_);
lean_dec(v_kind_5682_);
return v_s_5686_;
}
else
{
lean_object* v___x_5691_; uint8_t v___x_5692_; 
v___x_5691_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5687_);
lean_dec_ref(v_stxStack_5687_);
v___x_5692_ = l_Lean_Syntax_isAntiquots(v___x_5691_);
if (v___x_5692_ == 0)
{
lean_dec_ref(v_c_5684_);
lean_dec_ref(v_fn_5683_);
lean_dec(v_kind_5682_);
return v_s_5686_;
}
else
{
lean_object* v___x_5693_; 
v___x_5693_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSpliceFn(v_kind_5682_, v_fn_5683_, v_c_5684_, v_s_5686_);
return v___x_5693_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSuffixSplice(lean_object* v_kind_5694_, lean_object* v_p_5695_, lean_object* v_suffix_5696_){
_start:
{
lean_object* v_info_5697_; lean_object* v_fn_5698_; lean_object* v_info_5699_; lean_object* v_fn_5700_; lean_object* v___x_5702_; uint8_t v_isShared_5703_; uint8_t v_isSharedCheck_5709_; 
v_info_5697_ = lean_ctor_get(v_p_5695_, 0);
lean_inc_ref(v_info_5697_);
v_fn_5698_ = lean_ctor_get(v_p_5695_, 1);
lean_inc_ref(v_fn_5698_);
lean_dec_ref(v_p_5695_);
v_info_5699_ = lean_ctor_get(v_suffix_5696_, 0);
v_fn_5700_ = lean_ctor_get(v_suffix_5696_, 1);
v_isSharedCheck_5709_ = !lean_is_exclusive(v_suffix_5696_);
if (v_isSharedCheck_5709_ == 0)
{
v___x_5702_ = v_suffix_5696_;
v_isShared_5703_ = v_isSharedCheck_5709_;
goto v_resetjp_5701_;
}
else
{
lean_inc(v_fn_5700_);
lean_inc(v_info_5699_);
lean_dec(v_suffix_5696_);
v___x_5702_ = lean_box(0);
v_isShared_5703_ = v_isSharedCheck_5709_;
goto v_resetjp_5701_;
}
v_resetjp_5701_:
{
lean_object* v___f_5704_; lean_object* v___x_5705_; lean_object* v___x_5707_; 
v___f_5704_ = lean_alloc_closure((void*)(l_Lean_Parser_withAntiquotSuffixSplice___lam__0), 5, 3);
lean_closure_set(v___f_5704_, 0, v_fn_5698_);
lean_closure_set(v___f_5704_, 1, v_kind_5694_);
lean_closure_set(v___f_5704_, 2, v_fn_5700_);
v___x_5705_ = l_Lean_Parser_andthenInfo(v_info_5697_, v_info_5699_);
if (v_isShared_5703_ == 0)
{
lean_ctor_set(v___x_5702_, 1, v___f_5704_);
lean_ctor_set(v___x_5702_, 0, v___x_5705_);
v___x_5707_ = v___x_5702_;
goto v_reusejp_5706_;
}
else
{
lean_object* v_reuseFailAlloc_5708_; 
v_reuseFailAlloc_5708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5708_, 0, v___x_5705_);
lean_ctor_set(v_reuseFailAlloc_5708_, 1, v___f_5704_);
v___x_5707_ = v_reuseFailAlloc_5708_;
goto v_reusejp_5706_;
}
v_reusejp_5706_:
{
return v___x_5707_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1(){
_start:
{
lean_object* v___x_5717_; lean_object* v___x_5718_; lean_object* v___x_5719_; 
v___x_5717_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__1));
v___x_5718_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___closed__2));
v___x_5719_ = l_Lean_addBuiltinDocString(v___x_5717_, v___x_5718_);
return v___x_5719_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1___boxed(lean_object* v_a_5720_){
_start:
{
lean_object* v_res_5721_; 
v_res_5721_ = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1();
return v_res_5721_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_withAntiquotSpliceAndSuffix(lean_object* v_kind_5722_, lean_object* v_p_5723_, lean_object* v_suffix_5724_){
_start:
{
lean_object* v___x_5725_; lean_object* v___x_5726_; lean_object* v___x_5727_; lean_object* v___x_5728_; 
lean_inc_ref(v_p_5723_);
v___x_5725_ = l_Lean_Parser_withoutInfo(v_p_5723_);
lean_inc_ref(v_suffix_5724_);
lean_inc(v_kind_5722_);
v___x_5726_ = l_Lean_Parser_mkAntiquotSplice(v_kind_5722_, v___x_5725_, v_suffix_5724_);
v___x_5727_ = l_Lean_Parser_withAntiquotSuffixSplice(v_kind_5722_, v_p_5723_, v_suffix_5724_);
v___x_5728_ = l_Lean_Parser_withAntiquot(v___x_5726_, v___x_5727_);
return v___x_5728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nodeWithAntiquot(lean_object* v_name_5729_, lean_object* v_kind_5730_, lean_object* v_p_5731_, uint8_t v_anonymous_5732_){
_start:
{
uint8_t v___x_5733_; lean_object* v___x_5734_; lean_object* v___x_5735_; lean_object* v___x_5736_; 
v___x_5733_ = 0;
lean_inc(v_kind_5730_);
v___x_5734_ = l_Lean_Parser_mkAntiquot(v_name_5729_, v_kind_5730_, v_anonymous_5732_, v___x_5733_);
v___x_5735_ = l_Lean_Parser_node(v_kind_5730_, v_p_5731_);
v___x_5736_ = l_Lean_Parser_withAntiquot(v___x_5734_, v___x_5735_);
return v___x_5736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_nodeWithAntiquot___boxed(lean_object* v_name_5737_, lean_object* v_kind_5738_, lean_object* v_p_5739_, lean_object* v_anonymous_5740_){
_start:
{
uint8_t v_anonymous_boxed_5741_; lean_object* v_res_5742_; 
v_anonymous_boxed_5741_ = lean_unbox(v_anonymous_5740_);
v_res_5742_ = l_Lean_Parser_nodeWithAntiquot(v_name_5737_, v_kind_5738_, v_p_5739_, v_anonymous_boxed_5741_);
return v_res_5742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepByElemParser(lean_object* v_p_5747_, lean_object* v_sep_5748_){
_start:
{
lean_object* v___x_5749_; lean_object* v___x_5750_; lean_object* v___x_5751_; lean_object* v___x_5752_; lean_object* v_str_5753_; lean_object* v_startInclusive_5754_; lean_object* v_endExclusive_5755_; lean_object* v___x_5756_; lean_object* v___x_5757_; lean_object* v___x_5758_; lean_object* v___x_5759_; lean_object* v___x_5760_; lean_object* v___x_5761_; 
v___x_5749_ = lean_unsigned_to_nat(0u);
v___x_5750_ = lean_string_utf8_byte_size(v_sep_5748_);
v___x_5751_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5751_, 0, v_sep_5748_);
lean_ctor_set(v___x_5751_, 1, v___x_5749_);
lean_ctor_set(v___x_5751_, 2, v___x_5750_);
v___x_5752_ = l_String_Slice_trimAscii(v___x_5751_);
v_str_5753_ = lean_ctor_get(v___x_5752_, 0);
lean_inc_ref(v_str_5753_);
v_startInclusive_5754_ = lean_ctor_get(v___x_5752_, 1);
lean_inc(v_startInclusive_5754_);
v_endExclusive_5755_ = lean_ctor_get(v___x_5752_, 2);
lean_inc(v_endExclusive_5755_);
lean_dec_ref(v___x_5752_);
v___x_5756_ = ((lean_object*)(l_Lean_Parser_sepByElemParser___closed__1));
v___x_5757_ = lean_string_utf8_extract_fast(v_str_5753_, v_startInclusive_5754_, v_endExclusive_5755_);
lean_dec(v_endExclusive_5755_);
lean_dec(v_startInclusive_5754_);
lean_dec_ref(v_str_5753_);
v___x_5758_ = ((lean_object*)(l_Lean_Parser_sepByElemParser___closed__2));
v___x_5759_ = lean_string_append(v___x_5757_, v___x_5758_);
v___x_5760_ = l_Lean_Parser_symbol(v___x_5759_);
v___x_5761_ = l_Lean_Parser_withAntiquotSpliceAndSuffix(v___x_5756_, v_p_5747_, v___x_5760_);
return v___x_5761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy(lean_object* v_p_5762_, lean_object* v_sep_5763_, lean_object* v_psep_5764_, uint8_t v_allowTrailingSep_5765_){
_start:
{
lean_object* v___x_5766_; lean_object* v___x_5767_; 
v___x_5766_ = l_Lean_Parser_sepByElemParser(v_p_5762_, v_sep_5763_);
v___x_5767_ = l_Lean_Parser_sepByNoAntiquot(v___x_5766_, v_psep_5764_, v_allowTrailingSep_5765_);
return v___x_5767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy___boxed(lean_object* v_p_5768_, lean_object* v_sep_5769_, lean_object* v_psep_5770_, lean_object* v_allowTrailingSep_5771_){
_start:
{
uint8_t v_allowTrailingSep_boxed_5772_; lean_object* v_res_5773_; 
v_allowTrailingSep_boxed_5772_ = lean_unbox(v_allowTrailingSep_5771_);
v_res_5773_ = l_Lean_Parser_sepBy(v_p_5768_, v_sep_5769_, v_psep_5770_, v_allowTrailingSep_boxed_5772_);
return v_res_5773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1(lean_object* v_p_5774_, lean_object* v_sep_5775_, lean_object* v_psep_5776_, uint8_t v_allowTrailingSep_5777_){
_start:
{
lean_object* v___x_5778_; lean_object* v___x_5779_; 
v___x_5778_ = l_Lean_Parser_sepByElemParser(v_p_5774_, v_sep_5775_);
v___x_5779_ = l_Lean_Parser_sepBy1NoAntiquot(v___x_5778_, v_psep_5776_, v_allowTrailingSep_5777_);
return v___x_5779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_sepBy1___boxed(lean_object* v_p_5780_, lean_object* v_sep_5781_, lean_object* v_psep_5782_, lean_object* v_allowTrailingSep_5783_){
_start:
{
uint8_t v_allowTrailingSep_boxed_5784_; lean_object* v_res_5785_; 
v_allowTrailingSep_boxed_5784_ = lean_unbox(v_allowTrailingSep_5783_);
v_res_5785_ = l_Lean_Parser_sepBy1(v_p_5780_, v_sep_5781_, v_psep_5782_, v_allowTrailingSep_boxed_5784_);
return v_res_5785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult(lean_object* v_s_5786_, lean_object* v_iniSz_5787_){
_start:
{
lean_object* v___x_5788_; lean_object* v___x_5789_; lean_object* v___x_5790_; uint8_t v___x_5791_; 
v___x_5788_ = l_Lean_Parser_ParserState_stackSize(v_s_5786_);
v___x_5789_ = lean_unsigned_to_nat(1u);
v___x_5790_ = lean_nat_add(v_iniSz_5787_, v___x_5789_);
v___x_5791_ = lean_nat_dec_eq(v___x_5788_, v___x_5790_);
lean_dec(v___x_5790_);
lean_dec(v___x_5788_);
if (v___x_5791_ == 0)
{
lean_object* v___x_5792_; lean_object* v___x_5793_; 
v___x_5792_ = ((lean_object*)(l_Lean_Parser_optionalFn___closed__1));
v___x_5793_ = l_Lean_Parser_ParserState_mkNode(v_s_5786_, v___x_5792_, v_iniSz_5787_);
return v___x_5793_;
}
else
{
return v_s_5786_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult___boxed(lean_object* v_s_5794_, lean_object* v_iniSz_5795_){
_start:
{
lean_object* v_res_5796_; 
v_res_5796_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult(v_s_5794_, v_iniSz_5795_);
lean_dec(v_iniSz_5795_);
return v_res_5796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParserAux(lean_object* v_kind_5797_, lean_object* v_tables_5798_, uint8_t v_behavior_5799_, lean_object* v_c_5800_, lean_object* v_s_5801_){
_start:
{
lean_object* v_leadingTable_5802_; lean_object* v_leadingParsers_5803_; lean_object* v_iniSz_5804_; lean_object* v___x_5805_; lean_object* v_fst_5806_; lean_object* v_snd_5807_; lean_object* v___x_5809_; uint8_t v_isShared_5810_; uint8_t v_isSharedCheck_5828_; 
v_leadingTable_5802_ = lean_ctor_get(v_tables_5798_, 0);
lean_inc(v_leadingTable_5802_);
v_leadingParsers_5803_ = lean_ctor_get(v_tables_5798_, 1);
lean_inc(v_leadingParsers_5803_);
lean_dec_ref(v_tables_5798_);
v_iniSz_5804_ = l_Lean_Parser_ParserState_stackSize(v_s_5801_);
lean_inc_ref(v_c_5800_);
v___x_5805_ = l_Lean_Parser_indexed___redArg(v_leadingTable_5802_, v_c_5800_, v_s_5801_, v_behavior_5799_);
lean_dec(v_leadingTable_5802_);
v_fst_5806_ = lean_ctor_get(v___x_5805_, 0);
v_snd_5807_ = lean_ctor_get(v___x_5805_, 1);
v_isSharedCheck_5828_ = !lean_is_exclusive(v___x_5805_);
if (v_isSharedCheck_5828_ == 0)
{
v___x_5809_ = v___x_5805_;
v_isShared_5810_ = v_isSharedCheck_5828_;
goto v_resetjp_5808_;
}
else
{
lean_inc(v_snd_5807_);
lean_inc(v_fst_5806_);
lean_dec(v___x_5805_);
v___x_5809_ = lean_box(0);
v_isShared_5810_ = v_isSharedCheck_5828_;
goto v_resetjp_5808_;
}
v_resetjp_5808_:
{
lean_object* v_errorMsg_5811_; lean_object* v___x_5812_; uint8_t v___x_5813_; 
v_errorMsg_5811_ = lean_ctor_get(v_fst_5806_, 4);
v___x_5812_ = lean_box(0);
v___x_5813_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5811_, v___x_5812_);
if (v___x_5813_ == 0)
{
lean_del_object(v___x_5809_);
lean_dec(v_snd_5807_);
lean_dec(v_iniSz_5804_);
lean_dec(v_leadingParsers_5803_);
lean_dec_ref(v_c_5800_);
lean_dec(v_kind_5797_);
return v_fst_5806_;
}
else
{
lean_object* v_ps_5814_; uint8_t v___x_5815_; 
v_ps_5814_ = l_List_appendTR___redArg(v_leadingParsers_5803_, v_snd_5807_);
v___x_5815_ = l_List_isEmpty___redArg(v_ps_5814_);
if (v___x_5815_ == 0)
{
lean_object* v_s_5816_; lean_object* v___x_5817_; 
lean_del_object(v___x_5809_);
lean_dec(v_kind_5797_);
v_s_5816_ = l_Lean_Parser_longestMatchFn(v___x_5812_, v_ps_5814_, v_c_5800_, v_fst_5806_);
v___x_5817_ = l___private_Lean_Parser_Basic_0__Lean_Parser_mkResult(v_s_5816_, v_iniSz_5804_);
lean_dec(v_iniSz_5804_);
return v___x_5817_;
}
else
{
lean_object* v___x_5818_; lean_object* v___x_5819_; lean_object* v___x_5821_; 
lean_dec(v_ps_5814_);
lean_dec(v_iniSz_5804_);
v___x_5818_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_5797_, v___x_5815_);
v___x_5819_ = lean_box(0);
lean_inc_ref(v___x_5818_);
if (v_isShared_5810_ == 0)
{
lean_ctor_set_tag(v___x_5809_, 1);
lean_ctor_set(v___x_5809_, 1, v___x_5819_);
lean_ctor_set(v___x_5809_, 0, v___x_5818_);
v___x_5821_ = v___x_5809_;
goto v_reusejp_5820_;
}
else
{
lean_object* v_reuseFailAlloc_5827_; 
v_reuseFailAlloc_5827_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5827_, 0, v___x_5818_);
lean_ctor_set(v_reuseFailAlloc_5827_, 1, v___x_5819_);
v___x_5821_ = v_reuseFailAlloc_5827_;
goto v_reusejp_5820_;
}
v_reusejp_5820_:
{
lean_object* v_s_5822_; lean_object* v_errorMsg_5823_; uint8_t v___x_5824_; 
v_s_5822_ = l_Lean_Parser_tokenFn(v___x_5821_, v_c_5800_, v_fst_5806_);
v_errorMsg_5823_ = lean_ctor_get(v_s_5822_, 4);
v___x_5824_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5823_, v___x_5812_);
if (v___x_5824_ == 0)
{
lean_dec_ref(v___x_5818_);
return v_s_5822_;
}
else
{
lean_object* v___x_5825_; lean_object* v___x_5826_; 
v___x_5825_ = lean_unsigned_to_nat(0u);
v___x_5826_ = l_Lean_Parser_ParserState_mkUnexpectedTokenError(v_s_5822_, v___x_5818_, v___x_5825_);
return v___x_5826_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParserAux___boxed(lean_object* v_kind_5829_, lean_object* v_tables_5830_, lean_object* v_behavior_5831_, lean_object* v_c_5832_, lean_object* v_s_5833_){
_start:
{
uint8_t v_behavior_boxed_5834_; lean_object* v_res_5835_; 
v_behavior_boxed_5834_ = lean_unbox(v_behavior_5831_);
v_res_5835_ = l_Lean_Parser_leadingParserAux(v_kind_5829_, v_tables_5830_, v_behavior_boxed_5834_, v_c_5832_, v_s_5833_);
return v_res_5835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParser(lean_object* v_kind_5836_, lean_object* v_tables_5837_, uint8_t v_behavior_5838_, lean_object* v_antiquotParser_5839_, lean_object* v_a_5840_, lean_object* v_a_5841_){
_start:
{
lean_object* v___x_5842_; lean_object* v___x_5843_; uint8_t v___x_5844_; lean_object* v___x_5845_; 
v___x_5842_ = lean_box(v_behavior_5838_);
v___x_5843_ = lean_alloc_closure((void*)(l_Lean_Parser_leadingParserAux___boxed), 5, 3);
lean_closure_set(v___x_5843_, 0, v_kind_5836_);
lean_closure_set(v___x_5843_, 1, v_tables_5837_);
lean_closure_set(v___x_5843_, 2, v___x_5842_);
v___x_5844_ = 0;
v___x_5845_ = l_Lean_Parser_withAntiquotFn(v_antiquotParser_5839_, v___x_5843_, v___x_5844_, v_a_5840_, v_a_5841_);
return v___x_5845_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_leadingParser___boxed(lean_object* v_kind_5846_, lean_object* v_tables_5847_, lean_object* v_behavior_5848_, lean_object* v_antiquotParser_5849_, lean_object* v_a_5850_, lean_object* v_a_5851_){
_start:
{
uint8_t v_behavior_boxed_5852_; lean_object* v_res_5853_; 
v_behavior_boxed_5852_ = lean_unbox(v_behavior_5848_);
v_res_5853_ = l_Lean_Parser_leadingParser(v_kind_5846_, v_tables_5847_, v_behavior_boxed_5852_, v_antiquotParser_5849_, v_a_5850_, v_a_5851_);
return v_res_5853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingLoopStep(lean_object* v_tables_5854_, lean_object* v_left_5855_, lean_object* v_ps_5856_, lean_object* v_c_5857_, lean_object* v_s_5858_){
_start:
{
lean_object* v_trailingParsers_5859_; lean_object* v___x_5860_; lean_object* v___x_5861_; lean_object* v___x_5862_; 
v_trailingParsers_5859_ = lean_ctor_get(v_tables_5854_, 3);
lean_inc(v_trailingParsers_5859_);
lean_dec_ref(v_tables_5854_);
v___x_5860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5860_, 0, v_left_5855_);
v___x_5861_ = l_List_appendTR___redArg(v_ps_5856_, v_trailingParsers_5859_);
v___x_5862_ = l_Lean_Parser_longestMatchFn(v___x_5860_, v___x_5861_, v_c_5857_, v_s_5858_);
return v___x_5862_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_trailingLoop(lean_object* v_tables_5863_, lean_object* v_c_5864_, lean_object* v_s_5865_){
_start:
{
lean_object* v_pos_5866_; lean_object* v_trailingTable_5867_; lean_object* v_trailingParsers_5868_; lean_object* v_iniSz_5869_; uint8_t v___x_5870_; lean_object* v___x_5871_; lean_object* v_fst_5872_; lean_object* v_snd_5873_; lean_object* v_stxStack_5874_; lean_object* v_errorMsg_5875_; lean_object* v___x_5890_; uint8_t v___x_5891_; 
v_pos_5866_ = lean_ctor_get(v_s_5865_, 2);
lean_inc(v_pos_5866_);
v_trailingTable_5867_ = lean_ctor_get(v_tables_5863_, 2);
v_trailingParsers_5868_ = lean_ctor_get(v_tables_5863_, 3);
v_iniSz_5869_ = l_Lean_Parser_ParserState_stackSize(v_s_5865_);
v___x_5870_ = 0;
lean_inc_ref(v_c_5864_);
v___x_5871_ = l_Lean_Parser_indexed___redArg(v_trailingTable_5867_, v_c_5864_, v_s_5865_, v___x_5870_);
v_fst_5872_ = lean_ctor_get(v___x_5871_, 0);
lean_inc(v_fst_5872_);
v_snd_5873_ = lean_ctor_get(v___x_5871_, 1);
lean_inc(v_snd_5873_);
lean_dec_ref(v___x_5871_);
v_stxStack_5874_ = lean_ctor_get(v_fst_5872_, 0);
v_errorMsg_5875_ = lean_ctor_get(v_fst_5872_, 4);
v___x_5890_ = lean_box(0);
v___x_5891_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5875_, v___x_5890_);
if (v___x_5891_ == 0)
{
lean_object* v___x_5892_; 
lean_dec(v_snd_5873_);
lean_dec_ref(v_c_5864_);
lean_dec_ref(v_tables_5863_);
v___x_5892_ = l_Lean_Parser_ParserState_restore(v_fst_5872_, v_iniSz_5869_, v_pos_5866_);
lean_dec(v_iniSz_5869_);
return v___x_5892_;
}
else
{
uint8_t v___x_5893_; 
v___x_5893_ = l_List_isEmpty___redArg(v_snd_5873_);
if (v___x_5893_ == 0)
{
goto v___jp_5876_;
}
else
{
uint8_t v___x_5894_; 
v___x_5894_ = l_List_isEmpty___redArg(v_trailingParsers_5868_);
if (v___x_5894_ == 0)
{
goto v___jp_5876_;
}
else
{
lean_dec(v_snd_5873_);
lean_dec(v_iniSz_5869_);
lean_dec(v_pos_5866_);
lean_dec_ref(v_c_5864_);
lean_dec_ref(v_tables_5863_);
return v_fst_5872_;
}
}
}
v___jp_5876_:
{
lean_object* v_left_5877_; lean_object* v_s_5878_; lean_object* v_s_5879_; lean_object* v_pos_5880_; lean_object* v_errorMsg_5881_; lean_object* v___x_5882_; uint8_t v___x_5883_; 
v_left_5877_ = l_Lean_Parser_SyntaxStack_back(v_stxStack_5874_);
v_s_5878_ = l_Lean_Parser_ParserState_popSyntax(v_fst_5872_);
lean_inc_ref(v_c_5864_);
lean_inc(v_left_5877_);
lean_inc_ref(v_tables_5863_);
v_s_5879_ = l_Lean_Parser_trailingLoopStep(v_tables_5863_, v_left_5877_, v_snd_5873_, v_c_5864_, v_s_5878_);
v_pos_5880_ = lean_ctor_get(v_s_5879_, 2);
v_errorMsg_5881_ = lean_ctor_get(v_s_5879_, 4);
v___x_5882_ = lean_box(0);
v___x_5883_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5881_, v___x_5882_);
if (v___x_5883_ == 0)
{
uint8_t v_decide_5884_; 
lean_dec_ref(v_c_5864_);
lean_dec_ref(v_tables_5863_);
v_decide_5884_ = lean_nat_dec_eq(v_pos_5880_, v_pos_5866_);
if (v_decide_5884_ == 0)
{
lean_dec(v_left_5877_);
lean_dec(v_iniSz_5869_);
lean_dec(v_pos_5866_);
return v_s_5879_;
}
else
{
lean_object* v___x_5885_; lean_object* v___x_5886_; lean_object* v___x_5887_; lean_object* v___x_5888_; 
v___x_5885_ = lean_unsigned_to_nat(1u);
v___x_5886_ = lean_nat_sub(v_iniSz_5869_, v___x_5885_);
lean_dec(v_iniSz_5869_);
v___x_5887_ = l_Lean_Parser_ParserState_restore(v_s_5879_, v___x_5886_, v_pos_5866_);
lean_dec(v___x_5886_);
v___x_5888_ = l_Lean_Parser_ParserState_pushSyntax(v___x_5887_, v_left_5877_);
return v___x_5888_;
}
}
else
{
lean_dec(v_left_5877_);
lean_dec(v_iniSz_5869_);
lean_dec(v_pos_5866_);
v_s_5865_ = v_s_5879_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_prattParser(lean_object* v_kind_5895_, lean_object* v_tables_5896_, uint8_t v_behavior_5897_, lean_object* v_antiquotParser_5898_, lean_object* v_c_5899_, lean_object* v_s_5900_){
_start:
{
lean_object* v_s_5901_; lean_object* v_errorMsg_5902_; lean_object* v___x_5903_; uint8_t v___x_5904_; 
lean_inc_ref(v_c_5899_);
lean_inc_ref(v_tables_5896_);
v_s_5901_ = l_Lean_Parser_leadingParser(v_kind_5895_, v_tables_5896_, v_behavior_5897_, v_antiquotParser_5898_, v_c_5899_, v_s_5900_);
v_errorMsg_5902_ = lean_ctor_get(v_s_5901_, 4);
v___x_5903_ = lean_box(0);
v___x_5904_ = l_instBEqOption_beq___at___00Lean_Parser_andthenFn_spec__0(v_errorMsg_5902_, v___x_5903_);
if (v___x_5904_ == 0)
{
lean_dec_ref(v_c_5899_);
lean_dec_ref(v_tables_5896_);
return v_s_5901_;
}
else
{
lean_object* v___x_5905_; 
v___x_5905_ = l_Lean_Parser_trailingLoop(v_tables_5896_, v_c_5899_, v_s_5901_);
return v___x_5905_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_prattParser___boxed(lean_object* v_kind_5906_, lean_object* v_tables_5907_, lean_object* v_behavior_5908_, lean_object* v_antiquotParser_5909_, lean_object* v_c_5910_, lean_object* v_s_5911_){
_start:
{
uint8_t v_behavior_boxed_5912_; lean_object* v_res_5913_; 
v_behavior_boxed_5912_ = lean_unbox(v_behavior_5908_);
v_res_5913_ = l_Lean_Parser_prattParser(v_kind_5906_, v_tables_5907_, v_behavior_boxed_5912_, v_antiquotParser_5909_, v_c_5910_, v_s_5911_);
return v_res_5913_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_fieldIdxFn(lean_object* v_c_5918_, lean_object* v_s_5919_){
_start:
{
lean_object* v_toInputContext_5920_; lean_object* v_pos_5921_; lean_object* v_inputString_5922_; lean_object* v_initStackSz_5923_; uint32_t v_curr_5928_; uint32_t v___x_5929_; uint8_t v___x_5930_; 
v_toInputContext_5920_ = lean_ctor_get(v_c_5918_, 0);
v_pos_5921_ = lean_ctor_get(v_s_5919_, 2);
lean_inc(v_pos_5921_);
v_inputString_5922_ = lean_ctor_get(v_toInputContext_5920_, 0);
v_initStackSz_5923_ = l_Lean_Parser_ParserState_stackSize(v_s_5919_);
v_curr_5928_ = lean_string_utf8_get(v_inputString_5922_, v_pos_5921_);
v___x_5929_ = 48;
v___x_5930_ = lean_uint32_dec_le(v___x_5929_, v_curr_5928_);
if (v___x_5930_ == 0)
{
lean_dec_ref(v_c_5918_);
goto v___jp_5924_;
}
else
{
uint32_t v___x_5931_; uint8_t v___x_5932_; 
v___x_5931_ = 57;
v___x_5932_ = lean_uint32_dec_le(v_curr_5928_, v___x_5931_);
if (v___x_5932_ == 0)
{
lean_dec_ref(v_c_5918_);
goto v___jp_5924_;
}
else
{
uint8_t v___x_5933_; 
v___x_5933_ = lean_uint32_dec_eq(v_curr_5928_, v___x_5929_);
if (v___x_5933_ == 0)
{
lean_object* v___f_5934_; lean_object* v_s_5935_; lean_object* v___x_5936_; lean_object* v___x_5937_; 
lean_dec(v_initStackSz_5923_);
v___f_5934_ = ((lean_object*)(l___private_Lean_Parser_Basic_0__Lean_Parser_decimalNumberFn_parseOptExp___closed__0));
v_s_5935_ = l_Lean_Parser_takeWhileFn(v___f_5934_, v_c_5918_, v_s_5919_);
v___x_5936_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__2));
v___x_5937_ = l_Lean_Parser_mkNodeToken(v___x_5936_, v_pos_5921_, v___x_5932_, v_c_5918_, v_s_5935_);
return v___x_5937_;
}
else
{
lean_dec_ref(v_c_5918_);
goto v___jp_5924_;
}
}
}
v___jp_5924_:
{
lean_object* v___x_5925_; lean_object* v___x_5926_; lean_object* v___x_5927_; 
v___x_5925_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__0));
v___x_5926_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5926_, 0, v_initStackSz_5923_);
v___x_5927_ = l_Lean_Parser_ParserState_mkErrorAt(v_s_5919_, v___x_5925_, v_pos_5921_, v___x_5926_);
lean_dec_ref_known(v___x_5926_, 1);
return v___x_5927_;
}
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__0(void){
_start:
{
uint8_t v___x_5938_; uint8_t v___x_5939_; lean_object* v___x_5940_; lean_object* v___x_5941_; lean_object* v___x_5942_; 
v___x_5938_ = 0;
v___x_5939_ = 1;
v___x_5940_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__2));
v___x_5941_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__1));
v___x_5942_ = l_Lean_Parser_mkAntiquot(v___x_5941_, v___x_5940_, v___x_5939_, v___x_5938_);
return v___x_5942_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__1(void){
_start:
{
lean_object* v___x_5943_; lean_object* v___x_5944_; 
v___x_5943_ = ((lean_object*)(l_Lean_Parser_fieldIdxFn___closed__1));
v___x_5944_ = l_Lean_Parser_mkAtomicInfo(v___x_5943_);
return v___x_5944_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__2(void){
_start:
{
lean_object* v___x_5945_; lean_object* v___x_5946_; lean_object* v___x_5947_; 
v___x_5945_ = lean_alloc_closure((void*)(l_Lean_Parser_fieldIdxFn), 2, 0);
v___x_5946_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__1, &l_Lean_Parser_fieldIdx___closed__1_once, _init_l_Lean_Parser_fieldIdx___closed__1);
v___x_5947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5947_, 0, v___x_5946_);
lean_ctor_set(v___x_5947_, 1, v___x_5945_);
return v___x_5947_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx___closed__3(void){
_start:
{
lean_object* v___x_5948_; lean_object* v___x_5949_; lean_object* v___x_5950_; 
v___x_5948_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__2, &l_Lean_Parser_fieldIdx___closed__2_once, _init_l_Lean_Parser_fieldIdx___closed__2);
v___x_5949_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__0, &l_Lean_Parser_fieldIdx___closed__0_once, _init_l_Lean_Parser_fieldIdx___closed__0);
v___x_5950_ = l_Lean_Parser_withAntiquot(v___x_5949_, v___x_5948_);
return v___x_5950_;
}
}
static lean_object* _init_l_Lean_Parser_fieldIdx(void){
_start:
{
lean_object* v___x_5951_; 
v___x_5951_ = lean_obj_once(&l_Lean_Parser_fieldIdx___closed__3, &l_Lean_Parser_fieldIdx___closed__3_once, _init_l_Lean_Parser_fieldIdx___closed__3);
return v___x_5951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_skip___lam__0(lean_object* v_x_5952_, lean_object* v_s_5953_){
_start:
{
lean_inc_ref(v_s_5953_);
return v_s_5953_;
}
}
LEAN_EXPORT lean_object* l_Lean_Parser_skip___lam__0___boxed(lean_object* v_x_5954_, lean_object* v_s_5955_){
_start:
{
lean_object* v_res_5956_; 
v_res_5956_ = l_Lean_Parser_skip___lam__0(v_x_5954_, v_s_5955_);
lean_dec_ref(v_s_5955_);
lean_dec_ref(v_x_5954_);
return v_res_5956_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___redArg(lean_object* v_inst_5962_, lean_object* v_s_5963_, lean_object* v_f_5964_, lean_object* v_b_5965_){
_start:
{
lean_object* v_toApplicative_5966_; lean_object* v_toPure_5967_; lean_object* v___x_5968_; lean_object* v___x_5969_; lean_object* v___x_5970_; uint8_t v___x_5971_; 
v_toApplicative_5966_ = lean_ctor_get(v_inst_5962_, 0);
v_toPure_5967_ = lean_ctor_get(v_toApplicative_5966_, 1);
v___x_5968_ = l_Lean_Syntax_getArgs(v_s_5963_);
v___x_5969_ = lean_unsigned_to_nat(0u);
v___x_5970_ = lean_array_get_size(v___x_5968_);
v___x_5971_ = lean_nat_dec_lt(v___x_5969_, v___x_5970_);
if (v___x_5971_ == 0)
{
lean_object* v___x_5972_; 
lean_inc(v_toPure_5967_);
lean_dec_ref(v___x_5968_);
lean_dec(v_f_5964_);
lean_dec_ref(v_inst_5962_);
v___x_5972_ = lean_apply_2(v_toPure_5967_, lean_box(0), v_b_5965_);
return v___x_5972_;
}
else
{
lean_object* v___x_5973_; size_t v___x_5974_; size_t v___x_5975_; lean_object* v___x_5976_; 
v___x_5973_ = lean_alloc_closure((void*)(l_flip), 6, 4);
lean_closure_set(v___x_5973_, 0, lean_box(0));
lean_closure_set(v___x_5973_, 1, lean_box(0));
lean_closure_set(v___x_5973_, 2, lean_box(0));
lean_closure_set(v___x_5973_, 3, v_f_5964_);
v___x_5974_ = ((size_t)0ULL);
v___x_5975_ = lean_usize_of_nat(v___x_5970_);
v___x_5976_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v_inst_5962_, v___x_5973_, v___x_5968_, v___x_5974_, v___x_5975_, v_b_5965_);
return v___x_5976_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___redArg___boxed(lean_object* v_inst_5977_, lean_object* v_s_5978_, lean_object* v_f_5979_, lean_object* v_b_5980_){
_start:
{
lean_object* v_res_5981_; 
v_res_5981_ = l_Lean_Syntax_foldArgsM___redArg(v_inst_5977_, v_s_5978_, v_f_5979_, v_b_5980_);
lean_dec(v_s_5978_);
return v_res_5981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM(lean_object* v_m_5982_, lean_object* v_inst_5983_, lean_object* v_00_u03b2_5984_, lean_object* v_s_5985_, lean_object* v_f_5986_, lean_object* v_b_5987_){
_start:
{
lean_object* v___x_5988_; 
v___x_5988_ = l_Lean_Syntax_foldArgsM___redArg(v_inst_5983_, v_s_5985_, v_f_5986_, v_b_5987_);
return v___x_5988_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___boxed(lean_object* v_m_5989_, lean_object* v_inst_5990_, lean_object* v_00_u03b2_5991_, lean_object* v_s_5992_, lean_object* v_f_5993_, lean_object* v_b_5994_){
_start:
{
lean_object* v_res_5995_; 
v_res_5995_ = l_Lean_Syntax_foldArgsM(v_m_5989_, v_inst_5990_, v_00_u03b2_5991_, v_s_5992_, v_f_5993_, v_b_5994_);
lean_dec(v_s_5992_);
return v_res_5995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg___lam__0(lean_object* v_f_5996_, lean_object* v_x1_5997_, lean_object* v_x2_5998_){
_start:
{
lean_object* v___x_5999_; 
v___x_5999_ = lean_apply_2(v_f_5996_, v_x1_5997_, v_x2_5998_);
return v___x_5999_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(lean_object* v_f_6000_, lean_object* v_as_6001_, size_t v_i_6002_, size_t v_stop_6003_, lean_object* v_b_6004_){
_start:
{
uint8_t v___x_6005_; 
v___x_6005_ = lean_usize_dec_eq(v_i_6002_, v_stop_6003_);
if (v___x_6005_ == 0)
{
lean_object* v___x_6006_; lean_object* v___x_6007_; size_t v___x_6008_; size_t v___x_6009_; 
v___x_6006_ = lean_array_uget_borrowed(v_as_6001_, v_i_6002_);
lean_inc(v_f_6000_);
lean_inc(v___x_6006_);
v___x_6007_ = lean_apply_2(v_f_6000_, v___x_6006_, v_b_6004_);
v___x_6008_ = ((size_t)1ULL);
v___x_6009_ = lean_usize_add(v_i_6002_, v___x_6008_);
v_i_6002_ = v___x_6009_;
v_b_6004_ = v___x_6007_;
goto _start;
}
else
{
lean_dec(v_f_6000_);
return v_b_6004_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg___boxed(lean_object* v_f_6011_, lean_object* v_as_6012_, lean_object* v_i_6013_, lean_object* v_stop_6014_, lean_object* v_b_6015_){
_start:
{
size_t v_i_boxed_6016_; size_t v_stop_boxed_6017_; lean_object* v_res_6018_; 
v_i_boxed_6016_ = lean_unbox_usize(v_i_6013_);
lean_dec(v_i_6013_);
v_stop_boxed_6017_ = lean_unbox_usize(v_stop_6014_);
lean_dec(v_stop_6014_);
v_res_6018_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(v_f_6011_, v_as_6012_, v_i_boxed_6016_, v_stop_boxed_6017_, v_b_6015_);
lean_dec_ref(v_as_6012_);
return v_res_6018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(lean_object* v_s_6019_, lean_object* v_f_6020_, lean_object* v_b_6021_){
_start:
{
lean_object* v___x_6022_; lean_object* v___x_6023_; lean_object* v___x_6024_; uint8_t v___x_6025_; 
v___x_6022_ = l_Lean_Syntax_getArgs(v_s_6019_);
v___x_6023_ = lean_unsigned_to_nat(0u);
v___x_6024_ = lean_array_get_size(v___x_6022_);
v___x_6025_ = lean_nat_dec_lt(v___x_6023_, v___x_6024_);
if (v___x_6025_ == 0)
{
lean_dec_ref(v___x_6022_);
lean_dec(v_f_6020_);
return v_b_6021_;
}
else
{
size_t v___x_6026_; size_t v___x_6027_; lean_object* v___x_6028_; 
v___x_6026_ = ((size_t)0ULL);
v___x_6027_ = lean_usize_of_nat(v___x_6024_);
v___x_6028_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(v_f_6020_, v___x_6022_, v___x_6026_, v___x_6027_, v_b_6021_);
lean_dec_ref(v___x_6022_);
return v___x_6028_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg___boxed(lean_object* v_s_6029_, lean_object* v_f_6030_, lean_object* v_b_6031_){
_start:
{
lean_object* v_res_6032_; 
v_res_6032_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(v_s_6029_, v_f_6030_, v_b_6031_);
lean_dec(v_s_6029_);
return v_res_6032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg(lean_object* v_s_6033_, lean_object* v_f_6034_, lean_object* v_b_6035_){
_start:
{
lean_object* v___f_6036_; lean_object* v___x_6037_; 
v___f_6036_ = lean_alloc_closure((void*)(l_Lean_Syntax_foldArgs___redArg___lam__0), 3, 1);
lean_closure_set(v___f_6036_, 0, v_f_6034_);
v___x_6037_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(v_s_6033_, v___f_6036_, v_b_6035_);
return v___x_6037_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___redArg___boxed(lean_object* v_s_6038_, lean_object* v_f_6039_, lean_object* v_b_6040_){
_start:
{
lean_object* v_res_6041_; 
v_res_6041_ = l_Lean_Syntax_foldArgs___redArg(v_s_6038_, v_f_6039_, v_b_6040_);
lean_dec(v_s_6038_);
return v_res_6041_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs(lean_object* v_00_u03b2_6042_, lean_object* v_s_6043_, lean_object* v_f_6044_, lean_object* v_b_6045_){
_start:
{
lean_object* v___x_6046_; 
v___x_6046_ = l_Lean_Syntax_foldArgs___redArg(v_s_6043_, v_f_6044_, v_b_6045_);
return v___x_6046_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgs___boxed(lean_object* v_00_u03b2_6047_, lean_object* v_s_6048_, lean_object* v_f_6049_, lean_object* v_b_6050_){
_start:
{
lean_object* v_res_6051_; 
v_res_6051_ = l_Lean_Syntax_foldArgs(v_00_u03b2_6047_, v_s_6048_, v_f_6049_, v_b_6050_);
lean_dec(v_s_6048_);
return v_res_6051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0(lean_object* v_00_u03b2_6052_, lean_object* v_s_6053_, lean_object* v_f_6054_, lean_object* v_b_6055_){
_start:
{
lean_object* v___x_6056_; 
v___x_6056_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___redArg(v_s_6053_, v_f_6054_, v_b_6055_);
return v___x_6056_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0___boxed(lean_object* v_00_u03b2_6057_, lean_object* v_s_6058_, lean_object* v_f_6059_, lean_object* v_b_6060_){
_start:
{
lean_object* v_res_6061_; 
v_res_6061_ = l_Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0(v_00_u03b2_6057_, v_s_6058_, v_f_6059_, v_b_6060_);
lean_dec(v_s_6058_);
return v_res_6061_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0(lean_object* v_00_u03b2_6062_, lean_object* v_f_6063_, lean_object* v_as_6064_, size_t v_i_6065_, size_t v_stop_6066_, lean_object* v_b_6067_){
_start:
{
lean_object* v___x_6068_; 
v___x_6068_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___redArg(v_f_6063_, v_as_6064_, v_i_6065_, v_stop_6066_, v_b_6067_);
return v___x_6068_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0___boxed(lean_object* v_00_u03b2_6069_, lean_object* v_f_6070_, lean_object* v_as_6071_, lean_object* v_i_6072_, lean_object* v_stop_6073_, lean_object* v_b_6074_){
_start:
{
size_t v_i_boxed_6075_; size_t v_stop_boxed_6076_; lean_object* v_res_6077_; 
v_i_boxed_6075_ = lean_unbox_usize(v_i_6072_);
lean_dec(v_i_6072_);
v_stop_boxed_6076_ = lean_unbox_usize(v_stop_6073_);
lean_dec(v_stop_6073_);
v_res_6077_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Syntax_foldArgsM___at___00Lean_Syntax_foldArgs_spec__0_spec__0(v_00_u03b2_6069_, v_f_6070_, v_as_6071_, v_i_boxed_6075_, v_stop_boxed_6076_, v_b_6074_);
lean_dec_ref(v_as_6071_);
return v_res_6077_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg___lam__0(lean_object* v_f_6078_, lean_object* v_s_6079_, lean_object* v_x_6080_){
_start:
{
lean_object* v___x_6081_; 
v___x_6081_ = lean_apply_1(v_f_6078_, v_s_6079_);
return v___x_6081_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg(lean_object* v_inst_6082_, lean_object* v_s_6083_, lean_object* v_f_6084_){
_start:
{
lean_object* v___f_6085_; lean_object* v___x_6086_; lean_object* v___x_6087_; 
v___f_6085_ = lean_alloc_closure((void*)(l_Lean_Syntax_forArgsM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_6085_, 0, v_f_6084_);
v___x_6086_ = lean_box(0);
v___x_6087_ = l_Lean_Syntax_foldArgsM___redArg(v_inst_6082_, v_s_6083_, v___f_6085_, v___x_6086_);
return v___x_6087_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___redArg___boxed(lean_object* v_inst_6088_, lean_object* v_s_6089_, lean_object* v_f_6090_){
_start:
{
lean_object* v_res_6091_; 
v_res_6091_ = l_Lean_Syntax_forArgsM___redArg(v_inst_6088_, v_s_6089_, v_f_6090_);
lean_dec(v_s_6089_);
return v_res_6091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM(lean_object* v_m_6092_, lean_object* v_inst_6093_, lean_object* v_s_6094_, lean_object* v_f_6095_){
_start:
{
lean_object* v___x_6096_; 
v___x_6096_ = l_Lean_Syntax_forArgsM___redArg(v_inst_6093_, v_s_6094_, v_f_6095_);
return v___x_6096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Syntax_forArgsM___boxed(lean_object* v_m_6097_, lean_object* v_inst_6098_, lean_object* v_s_6099_, lean_object* v_f_6100_){
_start:
{
lean_object* v_res_6101_; 
v_res_6101_ = l_Lean_Syntax_forArgsM(v_m_6097_, v_inst_6098_, v_s_6099_, v_f_6100_);
lean_dec(v_s_6099_);
return v_res_6101_;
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
res = l___private_Lean_Parser_Basic_0__Lean_Parser_errorAtSavedPos___regBuiltin_Lean_Parser_errorAtSavedPos_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_orelse___regBuiltin_Lean_Parser_orelse_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_atomic___regBuiltin_Lean_Parser_atomic_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_recover_x27___regBuiltin_Lean_Parser_recover_x27_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_recover___regBuiltin_Lean_Parser_recover_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_lookahead___regBuiltin_Lean_Parser_lookahead_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_notFollowedBy___regBuiltin_Lean_Parser_notFollowedBy_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkWsBefore___regBuiltin_Lean_Parser_checkWsBefore_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkLinebreakBefore___regBuiltin_Lean_Parser_checkLinebreakBefore_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoWsBefore___regBuiltin_Lean_Parser_checkNoWsBefore_docString__1();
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
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColEq___regBuiltin_Lean_Parser_checkColEq_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGe___regBuiltin_Lean_Parser_checkColGe_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkColGt___regBuiltin_Lean_Parser_checkColGt_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkLineEq___regBuiltin_Lean_Parser_checkLineEq_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withPosition___regBuiltin_Lean_Parser_withPosition_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withoutPosition___regBuiltin_Lean_Parser_withoutPosition_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withForbidden___regBuiltin_Lean_Parser_withForbidden_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withForbiddens___regBuiltin_Lean_Parser_withForbiddens_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withoutForbidden___regBuiltin_Lean_Parser_withoutForbidden_docString__1();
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
res = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_367397207____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_categoryParserFnRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_categoryParserFnRef);
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_initFn_00___x40_Lean_Parser_Basic_281847278____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_Parser_categoryParserFnExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Parser_categoryParserFnExtension);
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_checkNoImmediateColon___regBuiltin_Lean_Parser_checkNoImmediateColon_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Parser_antiquotNestedExpr = _init_l_Lean_Parser_antiquotNestedExpr();
lean_mark_persistent(l_Lean_Parser_antiquotNestedExpr);
l_Lean_Parser_antiquotExpr = _init_l_Lean_Parser_antiquotExpr();
lean_mark_persistent(l_Lean_Parser_antiquotExpr);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquot___regBuiltin_Lean_Parser_mkAntiquot_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquot___regBuiltin_Lean_Parser_withAntiquot_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotAcceptLhs___regBuiltin_Lean_Parser_withAntiquotAcceptLhs_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_mkAntiquotSplice___regBuiltin_Lean_Parser_mkAntiquotSplice_docString__1();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Parser_Basic_0__Lean_Parser_withAntiquotSuffixSplice___regBuiltin_Lean_Parser_withAntiquotSuffixSplice_docString__1();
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
